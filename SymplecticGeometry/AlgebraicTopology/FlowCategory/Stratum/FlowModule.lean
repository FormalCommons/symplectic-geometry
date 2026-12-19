/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Order
public import TauCeti.CategoryTheory.Monoidal.ListTensor

/-!
# Flow modules along a stratum

For a flow module `W` in a monoidal category and a stratum `s` of a triple `t`
[Pardon2016, §7.1], the object of `W` along `s` is the monoidal product, in order, of the
objects of the factors of `s`. Each one-step operation that generates the order on strata
(`Stratum.Step`) gives a map between these objects, which applies a product map or a face map
of `W` to one or two factors and the identity to the others [Pardon2016, Definition 7.1.4].
These are the maps that the coherence of a flow module composes.

## Main definitions and results

* `FlowModule.listProdMap` and `FlowModule.listFaceMap`: on the product
  `listTensor W.obj l = W.obj t₁ ⊗ (W.obj t₂ ⊗ ⋯ ⊗ (W.obj tₘ ⊗ 𝟙_ C))` of the objects of a list
  of triples, the product map on two adjacent entries and the face map on one entry, with the
  identity on the others. The `_nil` and `_cons` lemmas compute them by recursion on the prefix.
* `FlowModule.listProdMap_comp_listProdMap`, `FlowModule.listFaceMap_comp_listFaceMap`,
  `FlowModule.listProdMap_comp_listFaceMap` and `FlowModule.listFaceMap_comp_listProdMap`: two
  of these maps commute when they act on disjoint entries of a list.
* `FlowModule.listProdMap_face_left` and `FlowModule.listProdMap_face_right`: the identities
  `FlowModule.prod_face_left` and `FlowModule.prod_face_right` of a flow module, on two adjacent
  entries of a list of triples.
* `FlowModule.totalObj W s`: the product of the objects of the factors of `s`, with
  `FlowModule.totalObjTopIso`, its identification with `W.obj t` for the top stratum.
* `FlowModule.mergeMap W s i h₀ h₁ : totalObj W s ⟶ totalObj W (s.merge i h₀ h₁)`, the product
  map on the factors `i - 1` and `i`, and
  `FlowModule.addVertexMap W s hv : totalObj W s ⟶ totalObj W (s.addVertex hv)`, the face map
  on the factor that receives the added vertex. `FlowModule.mergeMap_eq_listProdMap` and
  `FlowModule.addVertexMap_eq_listFaceMap` give them through any split of the factors.
* `FlowModule.chainMap W c`: the composite of the one-step maps along a chain `c` of strata
  (`Stratum.Chain`, in `SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Order`), and
  `FlowModule.chainMap_append`: it turns concatenation into composition.

## Implementation notes

The products are Tau Ceti's `TauCeti.listTensor`, right folds that end in the unit `𝟙_ C`;
a map on the entries after a prefix is whiskered by the product of the prefix, through Tau
Ceti's `TauCeti.listTensorAppendIso`. The factors of the strata of a step are equal to the lists
that `listProdMap` and `listFaceMap` take only as propositions (`Stratum.factors_merge`,
`Stratum.factors_addVertex`), so the one-step maps of strata are those of lists between
`eqToHom`s.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C]

namespace FlowModule

variable (W : FlowModule P C)

/-! ### One-step maps on products along a list of triples -/

/-- The product map `W.prod h` on two adjacent entries `t₁, t₂` of a list of triples, which it
replaces by `t`, with the identity on the other entries: the products along the lists are
Tau Ceti's `listTensor W.obj`, split after the prefix `pre` by `listTensorAppendIso`. -/
def listProdMap (pre post : List (Triple P)) {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    listTensor W.obj (pre ++ t₁ :: t₂ :: post) ⟶ listTensor W.obj (pre ++ t :: post) :=
  (listTensorAppendIso W.obj pre (t₁ :: t₂ :: post)).hom ≫
    (listTensor W.obj pre ◁ ((α_ _ _ _).inv ≫ (W.prod h ▷ listTensor W.obj post))) ≫
    (listTensorAppendIso W.obj pre (t :: post)).inv

lemma listProdMap_def (pre post : List (Triple P)) {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    W.listProdMap pre post h =
      (listTensorAppendIso W.obj pre (t₁ :: t₂ :: post)).hom ≫
        (listTensor W.obj pre ◁ ((α_ _ _ _).inv ≫ (W.prod h ▷ listTensor W.obj post))) ≫
        (listTensorAppendIso W.obj pre (t :: post)).inv :=
  (rfl)

@[simp]
lemma listProdMap_nil (post : List (Triple P)) {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    W.listProdMap [] post h = (α_ _ _ _).inv ≫ (W.prod h ▷ listTensor W.obj post) := by
  simp [listProdMap_def]

@[simp]
lemma listProdMap_cons (a : Triple P) (pre post : List (Triple P)) {t t₁ t₂ : Triple P}
    (h : t.IsProd t₁ t₂) :
    W.listProdMap (a :: pre) post h = W.obj a ◁ W.listProdMap pre post h := by
  simp [listProdMap_def]

/-- The face map `W.face h` on one entry `t'` of a list of triples, which it replaces by `t`,
with the identity on the other entries. -/
def listFaceMap (pre post : List (Triple P)) {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    listTensor W.obj (pre ++ t' :: post) ⟶ listTensor W.obj (pre ++ t :: post) :=
  (listTensorAppendIso W.obj pre (t' :: post)).hom ≫
    (listTensor W.obj pre ◁ (W.face h ▷ listTensor W.obj post)) ≫
    (listTensorAppendIso W.obj pre (t :: post)).inv

lemma listFaceMap_def (pre post : List (Triple P)) {t t' : Triple P} {k : ℕ}
    (h : t.IsFace k t') :
    W.listFaceMap pre post h =
      (listTensorAppendIso W.obj pre (t' :: post)).hom ≫
        (listTensor W.obj pre ◁ (W.face h ▷ listTensor W.obj post)) ≫
        (listTensorAppendIso W.obj pre (t :: post)).inv :=
  (rfl)

@[simp]
lemma listFaceMap_nil (post : List (Triple P)) {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    W.listFaceMap [] post h = W.face h ▷ listTensor W.obj post := by
  simp [listFaceMap_def]

@[simp]
lemma listFaceMap_cons (a : Triple P) (pre post : List (Triple P)) {t t' : Triple P} {k : ℕ}
    (h : t.IsFace k t') :
    W.listFaceMap (a :: pre) post h = W.obj a ◁ W.listFaceMap pre post h := by
  simp [listFaceMap_def]

/-! ### One-step maps on disjoint entries commute

On a list `pre ++ x ++ mid ++ y ++ post`, where `x` and `y` are each two adjacent entries (for a
product map) or one entry (for a face map), the map on `x` followed by the map on `y` is the map
on `y` followed by the map on `x`. The two composites go between the same products only up to
`List.append_assoc`, so they are compared through `eqToHom`s. By `listProdMap_cons` and
`listFaceMap_cons` the proofs reduce to an empty prefix, where this is the interchange law
`whisker_exchange`. -/

/-- Product maps on disjoint pairs of adjacent entries of a list of triples commute. -/
lemma listProdMap_comp_listProdMap (pre mid post : List (Triple P))
    {t t₁ t₂ u u₁ u₂ : Triple P} (h : t.IsProd t₁ t₂) (h' : u.IsProd u₁ u₂) :
    W.listProdMap pre (mid ++ u₁ :: u₂ :: post) h ≫ eqToHom (by simp) ≫
        W.listProdMap (pre ++ t :: mid) post h' ≫ eqToHom (by simp) =
      eqToHom (by simp) ≫ W.listProdMap (pre ++ t₁ :: t₂ :: mid) post h' ≫ eqToHom (by simp) ≫
        W.listProdMap pre (mid ++ u :: post) h := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listProdMap_nil, List.cons_append, listProdMap_cons,
      eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]
  | cons a pre ih =>
    simp only [List.cons_append, listProdMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih

/-- Face maps on disjoint entries of a list of triples commute. -/
lemma listFaceMap_comp_listFaceMap (pre mid post : List (Triple P))
    {t t' u u' : Triple P} {k k' : ℕ} (h : t.IsFace k t') (h' : u.IsFace k' u') :
    W.listFaceMap pre (mid ++ u' :: post) h ≫ eqToHom (by simp) ≫
        W.listFaceMap (pre ++ t :: mid) post h' ≫ eqToHom (by simp) =
      eqToHom (by simp) ≫ W.listFaceMap (pre ++ t' :: mid) post h' ≫ eqToHom (by simp) ≫
        W.listFaceMap pre (mid ++ u :: post) h := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listFaceMap_nil, List.cons_append, listFaceMap_cons,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← whisker_exchange]
  | cons a pre ih =>
    simp only [List.cons_append, listFaceMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih

/-- A product map on two adjacent entries of a list of triples commutes with a face map on a
later entry. -/
lemma listProdMap_comp_listFaceMap (pre mid post : List (Triple P))
    {t t₁ t₂ u u' : Triple P} {k : ℕ} (h : t.IsProd t₁ t₂) (h' : u.IsFace k u') :
    W.listProdMap pre (mid ++ u' :: post) h ≫ eqToHom (by simp) ≫
        W.listFaceMap (pre ++ t :: mid) post h' ≫ eqToHom (by simp) =
      eqToHom (by simp) ≫ W.listFaceMap (pre ++ t₁ :: t₂ :: mid) post h' ≫ eqToHom (by simp) ≫
        W.listProdMap pre (mid ++ u :: post) h := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listProdMap_nil, List.cons_append, listFaceMap_cons,
      eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]
  | cons a pre ih =>
    simp only [List.cons_append, listProdMap_cons, listFaceMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih

/-- A face map on one entry of a list of triples commutes with a product map on two adjacent
later entries. -/
lemma listFaceMap_comp_listProdMap (pre mid post : List (Triple P))
    {t t' u u₁ u₂ : Triple P} {k : ℕ} (h : t.IsFace k t') (h' : u.IsProd u₁ u₂) :
    W.listFaceMap pre (mid ++ u₁ :: u₂ :: post) h ≫ eqToHom (by simp) ≫
        W.listProdMap (pre ++ t :: mid) post h' ≫ eqToHom (by simp) =
      eqToHom (by simp) ≫ W.listProdMap (pre ++ t' :: mid) post h' ≫ eqToHom (by simp) ≫
        W.listFaceMap pre (mid ++ u :: post) h := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listFaceMap_nil, List.cons_append, listProdMap_cons,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← whisker_exchange]
  | cons a pre ih =>
    simp only [List.cons_append, listProdMap_cons, listFaceMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih
/-! ### A face map on a factor of a product map -/

/-- `FlowModule.prod_face_left` on two adjacent entries of a list of triples: the face map on
the first of them followed by the product map is the product map followed by the face map. -/
@[reassoc]
lemma listProdMap_face_left (pre post : List (Triple P)) {t t₁ t₂ t' t₁' : Triple P} {j : ℕ}
    (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') :
    W.listFaceMap pre (t₂ :: post) h₁ ≫ W.listProdMap pre post h =
      W.listProdMap pre post h' ≫ W.listFaceMap pre post hf := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listFaceMap_nil, listProdMap_nil, listTensor_cons, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, W.prod_face_left h₁ h h' hf,
      comp_whiskerRight]
  | cons a pre ih =>
    simp only [List.cons_append, listFaceMap_cons, listProdMap_cons, ← whiskerLeft_comp, ih]

/-- `FlowModule.prod_face_right` on two adjacent entries of a list of triples: the face map on
the second of them followed by the product map is the product map followed by the face map, at
the position shifted by the dimension of the first entry. -/
@[reassoc]
lemma listProdMap_face_right (pre post : List (Triple P)) {t t₁ t₂ t' t₂' : Triple P} {j : ℕ}
    (h₂ : t₂.IsFace j t₂') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂')
    (hf : t.IsFace (t₁.n + j) t') :
    W.listFaceMap (pre ++ [t₁]) post h₂ ≫ eqToHom (by simp) ≫ W.listProdMap pre post h =
      eqToHom (by simp) ≫ W.listProdMap pre post h' ≫ W.listFaceMap pre post hf := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.cons_append, listFaceMap_cons, listFaceMap_nil,
      listProdMap_nil, eqToHom_refl, Category.id_comp, listTensor_cons, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      W.prod_face_right h₂ h h' hf, comp_whiskerRight]
  | cons a pre ih =>
    simp only [List.cons_append, listFaceMap_cons, listProdMap_cons]
    simpa [whiskerLeft_eqToHom] using congrArg (W.obj a ◁ ·) ih

/-! ### Products along a stratum -/

/-- The object of a flow module along a stratum `s`: the monoidal product, in order, of the
objects of the factors of `s`. -/
def totalObj {t : Triple P} (s : Stratum t) : C := listTensor W.obj s.factors

lemma totalObj_def {t : Triple P} (s : Stratum t) :
    W.totalObj s = listTensor W.obj s.factors := (rfl)

/-- The object of a flow module along the top stratum of `t` is `W.obj t`, up to the right
unitor: the top stratum has the single factor `t`. -/
def totalObjTopIso (t : Triple P) : W.totalObj (Stratum.top t) ≅ W.obj t :=
  eqToIso ((W.totalObj_def _).trans (congrArg (listTensor W.obj) Stratum.factors_top)) ≪≫ ρ_ _

lemma totalObjTopIso_def (t : Triple P) :
    W.totalObjTopIso t =
      eqToIso ((W.totalObj_def _).trans (congrArg (listTensor W.obj) Stratum.factors_top)) ≪≫
        ρ_ _ :=
  (rfl)

variable {t : Triple P}

/-- The map along the merge of the factors `i - 1` and `i` of a stratum `s`: the product map
of `W` from these two factors to the merged factor (`Stratum.isProd_factor_merge`), with the
identity on the other factors. -/
def mergeMap (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    W.totalObj s ⟶ W.totalObj (s.merge i h₀ h₁) :=
  eqToHom ((W.totalObj_def s).trans
      (congrArg (listTensor W.obj) (s.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm)) ≫
    W.listProdMap _ _ (s.isProd_factor_merge i h₀ h₁) ≫
    eqToHom ((congrArg (listTensor W.obj) (s.factors_merge i h₀ h₁).symm).trans
      (W.totalObj_def _).symm)

lemma mergeMap_def (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    W.mergeMap s i h₀ h₁ =
      eqToHom ((W.totalObj_def s).trans
      (congrArg (listTensor W.obj) (s.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm)) ≫
        W.listProdMap _ _ (s.isProd_factor_merge i h₀ h₁) ≫
        eqToHom ((congrArg (listTensor W.obj) (s.factors_merge i h₀ h₁).symm).trans
      (W.totalObj_def _).symm) :=
  (rfl)

/-- The map along the addition of a vertex `v` to a stratum `s`: the face map of `W` from the
factor of `s` that receives `v` to the corresponding factor of `s.addVertex hv`
(`Stratum.isFace_factor_addVertex`), with the identity on the other factors. -/
def addVertexMap (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    W.totalObj s ⟶ W.totalObj (s.addVertex hv) :=
  eqToHom ((W.totalObj_def s).trans
      (congrArg (listTensor W.obj) (s.take_append_factor_cons_drop (s.addVertexIndex hv)).symm)) ≫
    W.listFaceMap _ _ (s.isFace_factor_addVertex hv) ≫
    eqToHom ((congrArg (listTensor W.obj) (s.factors_addVertex hv).symm).trans
      (W.totalObj_def _).symm)

lemma addVertexMap_def (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    W.addVertexMap s hv =
      eqToHom ((W.totalObj_def s).trans
      (congrArg (listTensor W.obj) (s.take_append_factor_cons_drop (s.addVertexIndex hv)).symm)) ≫
        W.listFaceMap _ _ (s.isFace_factor_addVertex hv) ≫
        eqToHom ((congrArg (listTensor W.obj) (s.factors_addVertex hv).symm).trans
      (W.totalObj_def _).symm) :=
  (rfl)

/-- The map along the merge of the factors `i - 1` and `i` of `s` is the product map of lists
`listProdMap pre post h` through any split `pre ++ u₁ :: u₂ :: post` of the factors of `s` with
`i - 1` entries before the two merged ones, where the merged stratum has the factors
`pre ++ u :: post`. -/
lemma mergeMap_eq_listProdMap (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m)
    {pre post : List (Triple P)} {u u₁ u₂ : Triple P} (h : u.IsProd u₁ u₂)
    (hpre : pre.length = i - 1) (hs : s.factors = pre ++ u₁ :: u₂ :: post)
    (hs' : (s.merge i h₀ h₁).factors = pre ++ u :: post) :
    W.mergeMap s i h₀ h₁ =
      eqToHom ((W.totalObj_def s).trans (congrArg (listTensor W.obj) hs)) ≫
        W.listProdMap pre post h ≫
        eqToHom ((congrArg (listTensor W.obj) hs'.symm).trans (W.totalObj_def _).symm) := by
  have hlen : (s.factors.take (i - 1)).length = pre.length := by simp [hpre]; omega
  obtain ⟨rfl, h₂⟩ := List.append_inj
    ((s.take_append_factor_cons_factor_cons_drop i h₀ h₁).trans hs) hlen
  simp only [List.cons.injEq] at h₂
  obtain ⟨rfl, rfl, rfl⟩ := h₂
  obtain ⟨-, h₃⟩ := List.append_inj ((s.factors_merge i h₀ h₁).symm.trans hs') rfl
  obtain ⟨rfl, -⟩ := List.cons.inj h₃
  rw [mergeMap_def]

/-- The map along the addition of a vertex `v` to `s` is the face map of lists
`listFaceMap pre post h` through any split `pre ++ u' :: post` of the factors of `s` with
`s.addVertexIndex hv` entries before the factor that receives `v`, where `s.addVertex hv` has
the factors `pre ++ u :: post` and `k` is the position of `v` in that factor. -/
lemma addVertexMap_eq_listFaceMap (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices)
    {pre post : List (Triple P)} {u u' : Triple P} {k : ℕ} (h : u.IsFace k u')
    (hpre : pre.length = s.addVertexIndex hv)
    (hk : k = s.indexAbove hv - s.a (s.addVertexIndex hv).castSucc)
    (hs : s.factors = pre ++ u' :: post) (hs' : (s.addVertex hv).factors = pre ++ u :: post) :
    W.addVertexMap s hv =
      eqToHom ((W.totalObj_def s).trans (congrArg (listTensor W.obj) hs)) ≫
        W.listFaceMap pre post h ≫
        eqToHom ((congrArg (listTensor W.obj) hs'.symm).trans (W.totalObj_def _).symm) := by
  subst hk
  have hlen : (s.factors.take (s.addVertexIndex hv)).length = pre.length := by simp [hpre]
  obtain ⟨rfl, h₂⟩ := List.append_inj
    ((s.take_append_factor_cons_drop (s.addVertexIndex hv)).trans hs) hlen
  obtain ⟨rfl, rfl⟩ := List.cons.inj h₂
  obtain ⟨-, h₃⟩ := List.append_inj ((s.factors_addVertex hv).symm.trans hs') rfl
  obtain ⟨rfl, -⟩ := List.cons.inj h₃
  rw [addVertexMap_def]

/-! ### Maps along chains of steps -/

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
