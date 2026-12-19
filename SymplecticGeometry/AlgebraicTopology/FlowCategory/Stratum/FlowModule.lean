/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Order

/-!
# Flow modules along a stratum

For a flow module `W` in a monoidal category and a stratum `s` of a triple `t`
[Pardon2016, §7.1], the object of `W` along `s` is the monoidal product, in order, of the
objects of the factors of `s`. Each one-step operation that generates the order on strata
(`Stratum.Step`) gives a map between these objects, which applies a product map or a face map
of `W` to one or two factors and the identity to the others [Pardon2016, Definition 7.1.4].
These are the maps that the coherence of a flow module composes.

## Main definitions and results

* `FlowModule.listObj W l`: the product `W.obj t₁ ⊗ (W.obj t₂ ⊗ ⋯ ⊗ (W.obj tₘ ⊗ 𝟙_ C))` of the
  objects of a list of triples, and `FlowModule.listWhiskerLeft W pre f`, a map between two
  such products whiskered by a common prefix `pre`.
* `FlowModule.listProdMap` and `FlowModule.listFaceMap`: the product map on two adjacent
  entries of a list, and the face map on one entry, with the identity on the others.
* `FlowModule.totalObj W s`: the product of the objects of the factors of `s`, with
  `FlowModule.totalObjTopIso`, its identification with `W.obj t` for the top stratum.
* `FlowModule.mergeMap W s i h₀ h₁ : totalObj W s ⟶ totalObj W (s.merge i h₀ h₁)`, the product
  map on the factors `i - 1` and `i`, and
  `FlowModule.addVertexMap W s hv : totalObj W s ⟶ totalObj W (s.addVertex hv)`, the face map
  on the factor that receives the added vertex.
* `Stratum.Chain s s'`: a chain of merges and added vertices from `s` to `s'`, as data, with
  `Stratum.Chain.append` and `Stratum.nonempty_chain_iff_le`: there is a chain from `s` to
  `s'` exactly when `s ≤ s'`. `FlowModule.chainMap W c` is the composite of the one-step
  maps along a chain `c`, and `FlowModule.chainMap_append` says that it turns concatenation
  into composition.

## Implementation notes

The products are right folds that end in the unit `𝟙_ C`, so that the product of `t :: l` is
`W.obj t ⊗ listObj W l` by definition and a map on a suffix of a list is whiskered by the
prefix one entry at a time. The factors of the strata of a step are equal to the lists that
`listProdMap` and `listFaceMap` take only as propositions (`Stratum.factors_merge`,
`Stratum.factors_addVertex`), so the one-step maps of strata are those of lists between
`eqToHom`s.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C]

namespace FlowModule

variable (W : FlowModule P C)

/-! ### Products along a list of triples -/

/-- The monoidal product, in order, of the objects of a list of triples:
`W.obj t₁ ⊗ (W.obj t₂ ⊗ ⋯ ⊗ (W.obj tₘ ⊗ 𝟙_ C))`. -/
@[expose] def listObj : List (Triple P) → C
  | [] => 𝟙_ C
  | t :: l => W.obj t ⊗ listObj l

@[simp]
lemma listObj_nil : W.listObj [] = 𝟙_ C := (rfl)

@[simp]
lemma listObj_cons (t : Triple P) (l : List (Triple P)) :
    W.listObj (t :: l) = W.obj t ⊗ W.listObj l := (rfl)

/-- A map between the products of two lists, whiskered on the left by the objects of a common
prefix `pre`. -/
def listWhiskerLeft : (pre : List (Triple P)) → {l l' : List (Triple P)} →
    (W.listObj l ⟶ W.listObj l') → (W.listObj (pre ++ l) ⟶ W.listObj (pre ++ l'))
  | [], _, _, f => f
  | t :: pre, _, _, f => W.obj t ◁ listWhiskerLeft pre f

@[simp]
lemma listWhiskerLeft_nil {l l' : List (Triple P)} (f : W.listObj l ⟶ W.listObj l') :
    W.listWhiskerLeft [] f = f := (rfl)

@[simp]
lemma listWhiskerLeft_cons (t : Triple P) (pre : List (Triple P)) {l l' : List (Triple P)}
    (f : W.listObj l ⟶ W.listObj l') :
    W.listWhiskerLeft (t :: pre) f = W.obj t ◁ W.listWhiskerLeft pre f := (rfl)

@[simp]
lemma listWhiskerLeft_id (pre l : List (Triple P)) :
    W.listWhiskerLeft pre (𝟙 (W.listObj l)) = 𝟙 _ := by
  induction pre with
  | nil => rfl
  | cons t pre ih => rw [listWhiskerLeft_cons, ih]; exact MonoidalCategory.whiskerLeft_id _ _

@[simp, reassoc]
lemma listWhiskerLeft_comp (pre : List (Triple P)) {l l' l'' : List (Triple P)}
    (f : W.listObj l ⟶ W.listObj l') (g : W.listObj l' ⟶ W.listObj l'') :
    W.listWhiskerLeft pre (f ≫ g) = W.listWhiskerLeft pre f ≫ W.listWhiskerLeft pre g := by
  induction pre with
  | nil => rfl
  | cons t pre ih => rw [listWhiskerLeft_cons, ih, whiskerLeft_comp]; rfl

/-- The product map `W.prod h` on two adjacent entries `t₁, t₂` of a list, which it replaces by
`t`, with the identity on the other entries. -/
def listProdMap (pre post : List (Triple P)) {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    W.listObj (pre ++ t₁ :: t₂ :: post) ⟶ W.listObj (pre ++ t :: post) :=
  W.listWhiskerLeft pre ((α_ _ _ _).inv ≫ (W.prod h ▷ W.listObj post))

lemma listProdMap_def (pre post : List (Triple P)) {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    W.listProdMap pre post h =
      W.listWhiskerLeft pre ((α_ _ _ _).inv ≫ (W.prod h ▷ W.listObj post)) := (rfl)

/-- The face map `W.face h` on one entry `t'` of a list, which it replaces by `t`, with the
identity on the other entries. -/
def listFaceMap (pre post : List (Triple P)) {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    W.listObj (pre ++ t' :: post) ⟶ W.listObj (pre ++ t :: post) :=
  W.listWhiskerLeft pre (l := t' :: post) (l' := t :: post)
    (W.face h ▷ W.listObj post)

lemma listFaceMap_def (pre post : List (Triple P)) {t t' : Triple P} {k : ℕ}
    (h : t.IsFace k t') :
    W.listFaceMap pre post h =
      W.listWhiskerLeft pre (l := t' :: post) (l' := t :: post) (W.face h ▷ W.listObj post) := (rfl)

/-! ### Products along a stratum -/

/-- The object of a flow module along a stratum `s`: the monoidal product, in order, of the
objects of the factors of `s`. -/
def totalObj {t : Triple P} (s : Stratum t) : C := W.listObj s.factors

lemma totalObj_def {t : Triple P} (s : Stratum t) : W.totalObj s = W.listObj s.factors := (rfl)

/-- The object of a flow module along the top stratum of `t` is `W.obj t`, up to the right
unitor: the top stratum has the single factor `t`. -/
def totalObjTopIso (t : Triple P) : W.totalObj (Stratum.top t) ≅ W.obj t :=
  eqToIso ((W.totalObj_def _).trans (congrArg W.listObj Stratum.factors_top)) ≪≫ ρ_ _

lemma totalObjTopIso_def (t : Triple P) :
    W.totalObjTopIso t =
      eqToIso ((W.totalObj_def _).trans (congrArg W.listObj Stratum.factors_top)) ≪≫ ρ_ _ :=
  (rfl)

variable {t : Triple P}

/-- The map along the merge of the factors `i - 1` and `i` of a stratum `s`: the product map
of `W` from these two factors to the merged factor (`Stratum.isProd_factor_merge`), with the
identity on the other factors. -/
def mergeMap (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    W.totalObj s ⟶ W.totalObj (s.merge i h₀ h₁) :=
  eqToHom ((W.totalObj_def s).trans
      (congrArg W.listObj (s.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm)) ≫
    W.listProdMap _ _ (s.isProd_factor_merge i h₀ h₁) ≫
    eqToHom ((congrArg W.listObj (s.factors_merge i h₀ h₁).symm).trans
      (W.totalObj_def _).symm)

lemma mergeMap_def (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    W.mergeMap s i h₀ h₁ =
      eqToHom ((W.totalObj_def s).trans
      (congrArg W.listObj (s.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm)) ≫
        W.listProdMap _ _ (s.isProd_factor_merge i h₀ h₁) ≫
        eqToHom ((congrArg W.listObj (s.factors_merge i h₀ h₁).symm).trans
      (W.totalObj_def _).symm) :=
  (rfl)

/-- The map along the addition of a vertex `v` to a stratum `s`: the face map of `W` from the
factor of `s` that receives `v` to the corresponding factor of `s.addVertex hv`
(`Stratum.isFace_factor_addVertex`), with the identity on the other factors. -/
def addVertexMap (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    W.totalObj s ⟶ W.totalObj (s.addVertex hv) :=
  eqToHom ((W.totalObj_def s).trans
      (congrArg W.listObj (s.take_append_factor_cons_drop (s.addVertexIndex hv)).symm)) ≫
    W.listFaceMap _ _ (s.isFace_factor_addVertex hv) ≫
    eqToHom ((congrArg W.listObj (s.factors_addVertex hv).symm).trans
      (W.totalObj_def _).symm)

lemma addVertexMap_def (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    W.addVertexMap s hv =
      eqToHom ((W.totalObj_def s).trans
      (congrArg W.listObj (s.take_append_factor_cons_drop (s.addVertexIndex hv)).symm)) ≫
        W.listFaceMap _ _ (s.isFace_factor_addVertex hv) ≫
        eqToHom ((congrArg W.listObj (s.factors_addVertex hv).symm).trans
      (W.totalObj_def _).symm) :=
  (rfl)

end FlowModule

/-! ### Chains of steps -/

namespace Stratum

variable {t : Triple P}

/-- A chain of one-step operations from a stratum `s` to a stratum `s'`: a list of merges of
adjacent factors and additions of vertices that leads from `s` to `s'`. Unlike `Stratum.Step`
and the order, a chain is data, so that maps can be defined along it. -/
inductive Chain : Stratum t → Stratum t → Type (max u v)
  /-- The empty chain from a stratum to itself. -/
  | nil (s : Stratum t) : Chain s s
  /-- Merge the factors `i - 1` and `i` of `s`, then follow a chain. -/
  | merge {s s' : Stratum t} (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m)
      (c : Chain (s.merge i h₀ h₁) s') : Chain s s'
  /-- Add a vertex `v` to `s`, then follow a chain. -/
  | addVertex {s s' : Stratum t} {v : Fin (t.n + 1)} (hv : v ∉ s.vertices)
      (c : Chain (s.addVertex hv) s') : Chain s s'

namespace Chain

/-- The concatenation of a chain from `s` to `s'` and a chain from `s'` to `s''`. -/
def append {s s' s'' : Stratum t} : Chain s s' → Chain s' s'' → Chain s s''
  | nil _, c' => c'
  | merge i h₀ h₁ c, c' => merge i h₀ h₁ (c.append c')
  | addVertex hv c, c' => addVertex hv (c.append c')

@[simp]
lemma nil_append {s s' : Stratum t} (c : Chain s s') : (nil s).append c = c := (rfl)

@[simp]
lemma merge_append {s s' s'' : Stratum t} (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m)
    (c : Chain (s.merge i h₀ h₁) s') (c' : Chain s' s'') :
    (merge i h₀ h₁ c).append c' = merge i h₀ h₁ (c.append c') := (rfl)

@[simp]
lemma addVertex_append {s s' s'' : Stratum t} {v : Fin (t.n + 1)} (hv : v ∉ s.vertices)
    (c : Chain (s.addVertex hv) s') (c' : Chain s' s'') :
    (addVertex hv c).append c' = addVertex hv (c.append c') := (rfl)

@[simp]
lemma append_nil {s s' : Stratum t} (c : Chain s s') : c.append (nil s') = c := by
  induction c with
  | nil => rfl
  | merge i h₀ h₁ c ih => rw [merge_append, ih]
  | addVertex hv c ih => rw [addVertex_append, ih]

lemma append_assoc {s₁ s₂ s₃ s₄ : Stratum t} (c₁ : Chain s₁ s₂) (c₂ : Chain s₂ s₃)
    (c₃ : Chain s₃ s₄) : (c₁.append c₂).append c₃ = c₁.append (c₂.append c₃) := by
  induction c₁ with
  | nil => rfl
  | merge i h₀ h₁ c ih => simp only [merge_append, ih]
  | addVertex hv c ih => simp only [addVertex_append, ih]

/-- A chain goes up in the order on strata. -/
lemma le {s s' : Stratum t} (c : Chain s s') : s ≤ s' := by
  induction c with
  | nil => exact le_rfl
  | merge i h₀ h₁ _ ih => exact (le_merge _ i h₀ h₁).trans ih
  | addVertex hv _ ih => exact (le_addVertex _ hv).trans ih

end Chain

/-- There is a chain of merges and added vertices from `s` to `s'` exactly when `s ≤ s'`. -/
theorem nonempty_chain_iff_le {s s' : Stratum t} : Nonempty (Chain s s') ↔ s ≤ s' := by
  refine ⟨fun ⟨c⟩ ↦ c.le, fun h ↦ ?_⟩
  rw [le_def] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil _⟩
  | head hstep _ ih =>
    obtain ⟨c⟩ := ih
    cases hstep with
    | merge i h₀ h₁ => exact ⟨.merge i h₀ h₁ c⟩
    | addVertex hv => exact ⟨.addVertex hv c⟩

end Stratum

namespace FlowModule

variable (W : FlowModule P C) {t : Triple P}

open Stratum

/-- The composite of the one-step maps `mergeMap` and `addVertexMap` along a chain of strata. -/
def chainMap : {s s' : Stratum t} → Chain s s' → (W.totalObj s ⟶ W.totalObj s')
  | _, _, .nil _ => 𝟙 _
  | s, _, .merge i h₀ h₁ c => W.mergeMap s i h₀ h₁ ≫ chainMap c
  | s, _, .addVertex hv c => W.addVertexMap s hv ≫ chainMap c

@[simp]
lemma chainMap_nil (s : Stratum t) : W.chainMap (.nil s) = 𝟙 _ := (rfl)

@[simp]
lemma chainMap_merge {s s' : Stratum t} (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m)
    (c : Chain (s.merge i h₀ h₁) s') :
    W.chainMap (.merge i h₀ h₁ c) = W.mergeMap s i h₀ h₁ ≫ W.chainMap c := (rfl)

@[simp]
lemma chainMap_addVertex {s s' : Stratum t} {v : Fin (t.n + 1)} (hv : v ∉ s.vertices)
    (c : Chain (s.addVertex hv) s') :
    W.chainMap (.addVertex hv c) = W.addVertexMap s hv ≫ W.chainMap c := (rfl)

/-- The map along a concatenation of chains is the composite of the maps along them. -/
@[simp, reassoc]
lemma chainMap_append {s s' s'' : Stratum t} (c : Chain s s') (c' : Chain s' s'') :
    W.chainMap (c.append c') = W.chainMap c ≫ W.chainMap c' := by
  induction c with
  | nil => simp
  | merge i h₀ h₁ c ih => simp [ih]
  | addVertex hv c ih => simp [ih]

end FlowModule

end SymplecticGeometry

end
