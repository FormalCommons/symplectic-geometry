/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalMap
import SymplecticGeometry.CategoryTheory.Monoidal.ListTensor

/-!
# Maps of flow modules along strata

A map of flow modules `f : W ⟶ W'` [Pardon2016, §7.1] gives, for every stratum `s` of a triple
`t`, a map `W.totalObj s ⟶ W'.totalObj s` between the products of the objects of the factors of
`s`: the product of the maps `f.app` of the factors. Since `f` commutes with the product and the
face maps, these maps commute with the maps of `W` and `W'` between strata and with their total
maps, so that they form a natural transformation between the functors on strata.

## Main definitions and results

* `FlowModule.IsHomOn φ S`: a family of maps `φ t : W.obj t ⟶ W'.obj t` that commutes with
  the product and face maps whose triples lie in a set `S`, as the components of a map of
  partial flow modules on `S` do; the maps of a map of flow modules do so on every set
  (`FlowModule.Hom.isHomOn`), and a family that does so on all triples is a map of flow modules
  (`FlowModule.IsHomOn.hom`). The naturality on lists holds for any family in the forms
  `FlowModule.listProdMap_naturality_of_comm` and `FlowModule.listFaceMap_naturality_of_comm`.
* `FlowModule.totalObjFamilyMap φ s`: the product of the maps `φ` of the factors of `s`.
  `FlowModule.totalObjFamilyMap_mergeMap`, `FlowModule.totalObjFamilyMap_addVertexMap`,
  `FlowModule.totalObjFamilyMap_chainMap` and `FlowModule.totalObjFamilyMap_stratumMap` say
  that it commutes with the maps between strata `s ≤ s'` when every stratum between them has
  its factors in `S`, and `FlowModule.totalObjFamilyMap_totalObjTopIso_hom` that it is `φ t` on
  the top stratum. `FlowModule.totalObjFamilyMap_face` and
  `FlowModule.totalObjFamilyMap_prod_top` give it on the face of a stratum and on the product of
  two top strata. `FlowModule.totalObjFamilyMap_comp_totalObjFamilyMap_eq_id`: families inverse
  to each other on the factors of `s` give maps along `s` inverse to each other.
* `FlowModule.totalObjMap f s : W.totalObj s ⟶ W'.totalObj s`: the map `totalObjFamilyMap` of
  the family `f.app`, with `FlowModule.totalObjMap_id` and `FlowModule.totalObjMap_comp`.
* `FlowModule.totalObjMap_mergeMap`, `FlowModule.totalObjMap_addVertexMap`,
  `FlowModule.totalObjMap_chainMap` and `FlowModule.totalObjMap_stratumMap`: `totalObjMap`
  commutes with the maps of flow modules between strata; these are the lemmas on
  `totalObjFamilyMap` for `S = Set.univ`.
* `FlowModule.totalObjMap_totalObjTopIso_hom` and `FlowModule.totalObjMap_totalMap`: on the top
  stratum `totalObjMap f` is `f.app t`, and
  `totalObjMap f s ≫ W'.totalMap s = W.totalMap s ≫ f.app t`.
* `FlowModule.totalObjFunctorMap f t : W.totalObjFunctor t ⟶ W'.totalObjFunctor t`: the
  natural transformation with the components `totalObjMap f s`.
* `FlowModule.listProdMap_naturality`, `FlowModule.listFaceMap_naturality`: the product of the
  maps `f.app` along a list of triples (Tau Ceti's `TauCeti.listTensorMap`) commutes with the
  product map on two adjacent entries and with the face map on one entry.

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

variable {W W' W'' : FlowModule P C} (f : W ⟶ W')

/-! ### Naturality of the one-step maps on lists -/

section Family

variable (φ : ∀ t, W.obj t ⟶ W'.obj t)

/-- A family of maps `φ t : W.obj t ⟶ W'.obj t` between the objects of two flow modules commutes,
on a set `S` of triples, with the product and face maps of `W` and `W'` whose triples all lie
in `S`. A map of flow modules does so on every set (`FlowModule.Hom.isHomOn`). -/
structure IsHomOn (S : Set (Triple P)) : Prop where
  /-- The maps commute with the product maps whose triples lie in `S`. -/
  prod ⦃t t₁ t₂ : Triple P⦄ (h : t.IsProd t₁ t₂) : t ∈ S → t₁ ∈ S → t₂ ∈ S →
    (φ t₁ ⊗ₘ φ t₂) ≫ W'.prod h = W.prod h ≫ φ t
  /-- The maps commute with the face maps whose triples lie in `S`. -/
  face ⦃t t' : Triple P⦄ ⦃k : ℕ⦄ (h : t.IsFace k t') : t ∈ S → t' ∈ S →
    φ t' ≫ W'.face h = W.face h ≫ φ t

/-- The maps of a map of flow modules commute with the product and face maps on every set of
triples. -/
lemma Hom.isHomOn (S : Set (Triple P)) : IsHomOn f.app S :=
  ⟨fun _ _ _ h _ _ _ ↦ f.prod h, fun _ _ _ h _ _ ↦ f.face h⟩

variable {φ} in
/-- A family of maps `ψ` inverse on `S` to a family `φ` that commutes with the product and face
maps on `S` commutes with them on `S` too. -/
lemma IsHomOn.of_comp_eq_id {ψ : ∀ t, W'.obj t ⟶ W.obj t} {S : Set (Triple P)}
    (hφ : IsHomOn φ S) (hφψ : ∀ u ∈ S, φ u ≫ ψ u = 𝟙 _) (hψφ : ∀ u ∈ S, ψ u ≫ φ u = 𝟙 _) :
    IsHomOn ψ S where
  prod t t₁ t₂ h ht h₁ h₂ :=
    calc (ψ t₁ ⊗ₘ ψ t₂) ≫ W.prod h = (ψ t₁ ⊗ₘ ψ t₂) ≫ W.prod h ≫ φ t ≫ ψ t := by
          rw [hφψ t ht, Category.comp_id]
      _ = (ψ t₁ ⊗ₘ ψ t₂) ≫ (φ t₁ ⊗ₘ φ t₂) ≫ W'.prod h ≫ ψ t := by
          rw [reassoc_of% (hφ.prod h ht h₁ h₂)]
      _ = W'.prod h ≫ ψ t := by
          rw [tensorHom_comp_tensorHom_assoc, hψφ t₁ h₁, hψφ t₂ h₂, id_tensorHom_id,
            Category.id_comp]
  face t t' k h ht ht' :=
    calc ψ t' ≫ W.face h = ψ t' ≫ W.face h ≫ φ t ≫ ψ t := by
          rw [hφψ t ht, Category.comp_id]
      _ = ψ t' ≫ φ t' ≫ W'.face h ≫ ψ t := by
          rw [reassoc_of% (hφ.face h ht ht')]
      _ = W'.face h ≫ ψ t := by
          rw [← Category.assoc, hψφ t' ht', Category.id_comp]

variable {φ} in
/-- A family of maps that commutes with all the product and face maps is a map of flow modules,
with components `φ` (`FlowModule.IsHomOn.hom_app`). -/
def IsHomOn.hom (hφ : IsHomOn φ Set.univ) : W ⟶ W' where
  app := φ
  prod h := hφ.prod h (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
  face h := hφ.face h (Set.mem_univ _) (Set.mem_univ _)

variable {φ} in
@[simp]
lemma IsHomOn.hom_app (hφ : IsHomOn φ Set.univ) (t : Triple P) : Hom.app hφ.hom t = φ t :=
  (rfl)

/-- The product of the maps `φ` along a list of triples commutes with the product map on two
adjacent entries `t₁`, `t₂`, when `φ` commutes with the product map of `t₁` and `t₂`. -/
@[reassoc]
lemma listProdMap_naturality_of_comm (pre post : List (Triple P)) {t t₁ t₂ : Triple P}
    (h : t.IsProd t₁ t₂) (hφ : (φ t₁ ⊗ₘ φ t₂) ≫ W'.prod h = W.prod h ≫ φ t) :
    listTensorMap φ (pre ++ t₁ :: t₂ :: post) ≫ W'.listProdMap pre post h =
      W.listProdMap pre post h ≫ listTensorMap φ (pre ++ t :: post) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listTensorMap_cons, listProdMap_nil, ← tensorHom_id,
      Category.assoc, associator_inv_naturality_assoc, tensorHom_comp_tensorHom, hφ,
      Category.comp_id, Category.id_comp]
  | cons a pre ih =>
    simp only [List.cons_append, listTensorMap_cons, listProdMap_cons, ← id_tensorHom,
      tensorHom_comp_tensorHom, ih, Category.comp_id, Category.id_comp]

/-- The product of the maps `φ` along a list of triples commutes with the face map on one entry,
when `φ` commutes with that face map. -/
@[reassoc]
lemma listFaceMap_naturality_of_comm (pre post : List (Triple P)) {t t' : Triple P} {k : ℕ}
    (h : t.IsFace k t') (hφ : φ t' ≫ W'.face h = W.face h ≫ φ t) :
    listTensorMap φ (pre ++ t' :: post) ≫ W'.listFaceMap pre post h =
      W.listFaceMap pre post h ≫ listTensorMap φ (pre ++ t :: post) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, listTensorMap_cons, listFaceMap_nil, ← tensorHom_id,
      tensorHom_comp_tensorHom, hφ, Category.comp_id, Category.id_comp]
  | cons a pre ih =>
    simp only [List.cons_append, listTensorMap_cons, listFaceMap_cons, ← id_tensorHom,
      tensorHom_comp_tensorHom, ih, Category.comp_id, Category.id_comp]

end Family

/-- The product of the maps `f.app` along a list of triples commutes with the product map on
two adjacent entries. -/
@[reassoc]
lemma listProdMap_naturality (pre post : List (Triple P)) {t t₁ t₂ : Triple P}
    (h : t.IsProd t₁ t₂) :
    listTensorMap f.app (pre ++ t₁ :: t₂ :: post) ≫ W'.listProdMap pre post h =
      W.listProdMap pre post h ≫ listTensorMap f.app (pre ++ t :: post) :=
  listProdMap_naturality_of_comm f.app pre post h (f.prod h)

/-- The product of the maps `f.app` along a list of triples commutes with the face map on one
entry. -/
@[reassoc]
lemma listFaceMap_naturality (pre post : List (Triple P)) {t t' : Triple P} {k : ℕ}
    (h : t.IsFace k t') :
    listTensorMap f.app (pre ++ t' :: post) ≫ W'.listFaceMap pre post h =
      W.listFaceMap pre post h ≫ listTensorMap f.app (pre ++ t :: post) :=
  listFaceMap_naturality_of_comm f.app pre post h (f.face h)

/-! ### The maps along strata of a family of maps -/

section Family

variable {t : Triple P}

variable (φ : ∀ t, W.obj t ⟶ W'.obj t) {S : Set (Triple P)}

/-- The map along a stratum `s` of a family of maps `φ t : W.obj t ⟶ W'.obj t` between the
objects of two flow modules: the product, in order, of the maps `φ` of the factors of `s`. For
a map of flow modules this is `FlowModule.totalObjMap`. -/
def totalObjFamilyMap (s : Stratum t) : W.totalObj s ⟶ W'.totalObj s :=
  eqToHom (W.totalObj_def s) ≫ listTensorMap φ s.factors ≫ eqToHom (W'.totalObj_def s).symm

lemma totalObjFamilyMap_def (s : Stratum t) :
    totalObjFamilyMap φ s =
      eqToHom (W.totalObj_def s) ≫ listTensorMap φ s.factors ≫
        eqToHom (W'.totalObj_def s).symm :=
  (rfl)


/-- The map along a stratum `s` is the product of the maps `φ` along any list equal to the
factors of `s`. -/
lemma totalObjFamilyMap_eq_listTensorMap (s : Stratum t) {l : List (Triple P)}
    (hs : s.factors = l) :
    totalObjFamilyMap φ s =
      eqToHom ((W.totalObj_def s).trans (congrArg (listTensor W.obj) hs)) ≫
        listTensorMap φ l ≫
        eqToHom ((congrArg (listTensor W'.obj) hs.symm).trans (W'.totalObj_def s).symm) := by
  subst hs
  rfl

/-- For families `φ` and `ψ` of maps in opposite directions with `φ x ≫ ψ x = 𝟙` at each factor
`x` of a stratum `s`, the map along `s` of `φ` followed by that of `ψ` is the identity. -/
@[reassoc]
lemma totalObjFamilyMap_comp_totalObjFamilyMap_eq_id (ψ : ∀ t, W'.obj t ⟶ W.obj t)
    (s : Stratum t) (h : ∀ x ∈ s.factors, φ x ≫ ψ x = 𝟙 _) :
    totalObjFamilyMap φ s ≫ totalObjFamilyMap ψ s = 𝟙 _ := by
  simp only [totalObjFamilyMap_def, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, listTensorMap_comp_assoc, listTensorMap_congr h, listTensorMap_id,
    eqToHom_trans]

variable {φ}

/-- When `φ` commutes with the product and face maps on `S`, its maps along strata commute with
the product maps that merge two factors, for strata whose factors lie in `S`. -/
@[reassoc]
lemma totalObjFamilyMap_mergeMap (hφ : IsHomOn φ S) (s : Stratum t) (i : ℕ) (h₀ : 0 < i)
    (h₁ : i < s.m) (hs : ∀ x ∈ s.factors, x ∈ S)
    (hs' : ∀ x ∈ (s.merge i h₀ h₁).factors, x ∈ S) :
    totalObjFamilyMap φ s ≫ W'.mergeMap s i h₀ h₁ =
      W.mergeMap s i h₀ h₁ ≫ totalObjFamilyMap φ (s.merge i h₀ h₁) := by
  have hm : (s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁) ∈ S :=
    hs' _ ((s.merge i h₀ h₁).mem_factors.2 ⟨_, rfl⟩)
  rw [totalObjFamilyMap_eq_listTensorMap φ s
      (s.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm,
    totalObjFamilyMap_eq_listTensorMap φ _ (s.factors_merge i h₀ h₁), mergeMap_def,
    mergeMap_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    listProdMap_naturality_of_comm_assoc φ _ _ _ (hφ.prod _ hm
      (hs _ (s.mem_factors.2 ⟨_, rfl⟩)) (hs _ (s.mem_factors.2 ⟨_, rfl⟩)))]

/-- When `φ` commutes with the product and face maps on `S`, its maps along strata commute with
the face maps that add a vertex, for strata whose factors lie in `S`. -/
@[reassoc]
lemma totalObjFamilyMap_addVertexMap (hφ : IsHomOn φ S) (s : Stratum t) {v : Fin (t.n + 1)}
    (hv : v ∉ s.vertices) (hs : ∀ x ∈ s.factors, x ∈ S)
    (hs' : ∀ x ∈ (s.addVertex hv).factors, x ∈ S) :
    totalObjFamilyMap φ s ≫ W'.addVertexMap s hv =
      W.addVertexMap s hv ≫ totalObjFamilyMap φ (s.addVertex hv) := by
  have hm : (s.addVertex hv).factor (s.addVertexIndex hv) ∈ S :=
    hs' _ ((s.addVertex hv).mem_factors.2 ⟨_, rfl⟩)
  rw [totalObjFamilyMap_eq_listTensorMap φ s
      (s.take_append_factor_cons_drop (s.addVertexIndex hv)).symm,
    totalObjFamilyMap_eq_listTensorMap φ _ (s.factors_addVertex hv), addVertexMap_def,
    addVertexMap_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    listFaceMap_naturality_of_comm_assoc φ _ _ _
      (hφ.face _ hm (hs _ (s.mem_factors.2 ⟨_, rfl⟩)))]

/-- When `φ` commutes with the product and face maps on `S`, its maps along strata commute with
the maps of flow modules along a chain from `s` to `s'`, if every stratum between `s` and `s'`
has its factors in `S`. -/
@[reassoc]
lemma totalObjFamilyMap_chainMap (hφ : IsHomOn φ S) {s s' : Stratum t} (c : Stratum.Chain s s')
    (hS : ∀ r, s ≤ r → r ≤ s' → ∀ x ∈ r.factors, x ∈ S) :
    totalObjFamilyMap φ s ≫ W'.chainMap c = W.chainMap c ≫ totalObjFamilyMap φ s' := by
  induction c with
  | nil => simp
  | merge i h₀ h₁ c ih =>
    have hle := Stratum.le_merge _ i h₀ h₁
    rw [chainMap_merge, chainMap_merge, Category.assoc,
      totalObjFamilyMap_mergeMap_assoc hφ _ i h₀ h₁ (hS _ le_rfl (hle.trans c.le))
        (hS _ hle c.le),
      ih fun r h h' ↦ hS r (hle.trans h) h']
  | addVertex hv c ih =>
    have hle := Stratum.le_addVertex _ hv
    rw [chainMap_addVertex, chainMap_addVertex, Category.assoc,
      totalObjFamilyMap_addVertexMap_assoc hφ _ hv (hS _ le_rfl (hle.trans c.le))
        (hS _ hle c.le),
      ih fun r h h' ↦ hS r (hle.trans h) h']

/-- When `φ` commutes with the product and face maps on `S`, its maps along strata commute with
the maps of flow modules from `s` to `s'`, if every stratum between `s` and `s'` has its factors
in `S`. -/
@[reassoc]
lemma totalObjFamilyMap_stratumMap (hφ : IsHomOn φ S) {s s' : Stratum t} (h : s ≤ s')
    (hS : ∀ r, s ≤ r → r ≤ s' → ∀ x ∈ r.factors, x ∈ S) :
    totalObjFamilyMap φ s ≫ W'.stratumMap h = W.stratumMap h ≫ totalObjFamilyMap φ s' := by
  obtain ⟨c⟩ := Stratum.nonempty_chain_iff_le.2 h
  rw [← W.chainMap_eq_stratumMap c, ← W'.chainMap_eq_stratumMap c,
    totalObjFamilyMap_chainMap hφ c hS]


variable (φ) in
/-- On the top stratum of `t`, the map along the stratum is `φ t`, up to the identifications
`FlowModule.totalObjTopIso`. -/
@[reassoc]
lemma totalObjFamilyMap_totalObjTopIso_hom (t : Triple P) :
    totalObjFamilyMap φ (Stratum.top t) ≫ (W'.totalObjTopIso t).hom =
      (W.totalObjTopIso t).hom ≫ φ t := by
  rw [totalObjFamilyMap_eq_listTensorMap φ _ Stratum.factors_top, totalObjTopIso_def,
    totalObjTopIso_def]
  simp

variable (φ) in
/-- On the face `s.face h` of a stratum `s`, the map along the stratum is the map along `s`, up to
the identifications `FlowModule.totalObj_face`: the two strata have the same factors. -/
lemma totalObjFamilyMap_face {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (s : Stratum t') :
    totalObjFamilyMap φ (s.face h) =
      eqToHom (W.totalObj_face h s) ≫ totalObjFamilyMap φ s ≫
        eqToHom (W'.totalObj_face h s).symm := by
  rw [totalObjFamilyMap_eq_listTensorMap φ _ (Stratum.factors_face h s), totalObjFamilyMap_def]
  simp

variable (φ) in
/-- On the stratum `Stratum.prod h (top t₁) (top t₂)` of a product map `h : t.IsProd t₁ t₂`, the
map along the stratum is `φ t₁ ⊗ (φ t₂ ⊗ 𝟙)`, up to the identifications
`FlowModule.totalObj_prod_top`. -/
@[reassoc]
lemma totalObjFamilyMap_prod_top {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    totalObjFamilyMap φ (Stratum.prod h (Stratum.top t₁) (Stratum.top t₂)) ≫
        eqToHom (W'.totalObj_prod_top h) =
      eqToHom (W.totalObj_prod_top h) ≫ (φ t₁ ⊗ₘ (φ t₂ ⊗ₘ 𝟙 (𝟙_ C))) := by
  rw [totalObjFamilyMap_eq_listTensorMap φ _
    (by simp [Stratum.factors_prod, Stratum.factors_top] : _ = [t₁, t₂])]
  simp [listTensorMap_cons, listTensorMap_nil]

end Family

/-! ### The maps along strata -/

variable {t : Triple P}

/-- The map of a map of flow modules `f : W ⟶ W'` along a stratum `s`: the product, in order, of
the maps `f.app` of the factors of `s`. -/
def totalObjMap (s : Stratum t) : W.totalObj s ⟶ W'.totalObj s :=
  totalObjFamilyMap f.app s

/-- The map of a map of flow modules along a stratum is the map along it of its family of
maps. -/
lemma totalObjMap_eq (s : Stratum t) : totalObjMap f s = totalObjFamilyMap f.app s := (rfl)

/-- The identity of a flow module is the identity along every stratum. -/
@[simp]
lemma totalObjMap_id (s : Stratum t) : totalObjMap (𝟙 W) s = 𝟙 _ := by
  rw [totalObjMap_eq, totalObjFamilyMap_def,
    show Hom.app (𝟙 W) = fun t ↦ 𝟙 (W.obj t) from funext (id_app W)]
  simp

/-- The map along a stratum of a composite of maps of flow modules is the composite of their
maps along the stratum. -/
@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
lemma totalObjMap_comp (g : W' ⟶ W'') (s : Stratum t) :
    totalObjMap (f ≫ g) s = totalObjMap f s ≫ totalObjMap g s := by
  rw [totalObjMap_eq, totalObjFamilyMap_def,
    show Hom.app (f ≫ g) = fun t ↦ f.app t ≫ g.app t from funext (comp_app f g)]
  simp [totalObjMap_eq, totalObjFamilyMap_def]

/-- The maps along strata commute with the product maps that merge two factors. -/
@[reassoc (attr := simp)]
lemma totalObjMap_mergeMap (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    totalObjMap f s ≫ W'.mergeMap s i h₀ h₁ =
      W.mergeMap s i h₀ h₁ ≫ totalObjMap f (s.merge i h₀ h₁) := by
  rw [totalObjMap_eq, totalObjMap_eq]
  exact totalObjFamilyMap_mergeMap (f.isHomOn Set.univ) s i h₀ h₁ (by simp) (by simp)

/-- The maps along strata commute with the face maps that add a vertex. -/
@[reassoc (attr := simp)]
lemma totalObjMap_addVertexMap (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    totalObjMap f s ≫ W'.addVertexMap s hv =
      W.addVertexMap s hv ≫ totalObjMap f (s.addVertex hv) := by
  rw [totalObjMap_eq, totalObjMap_eq]
  exact totalObjFamilyMap_addVertexMap (f.isHomOn Set.univ) s hv (by simp) (by simp)

/-- The maps along strata commute with the maps of flow modules along a chain of strata. -/
@[reassoc]
lemma totalObjMap_chainMap {s s' : Stratum t} (c : Stratum.Chain s s') :
    totalObjMap f s ≫ W'.chainMap c = W.chainMap c ≫ totalObjMap f s' := by
  rw [totalObjMap_eq, totalObjMap_eq]
  exact totalObjFamilyMap_chainMap (f.isHomOn Set.univ) c (by simp)

/-- The maps along strata commute with the maps of flow modules between strata. -/
@[reassoc (attr := simp)]
lemma totalObjMap_stratumMap {s s' : Stratum t} (h : s ≤ s') :
    totalObjMap f s ≫ W'.stratumMap h = W.stratumMap h ≫ totalObjMap f s' := by
  rw [totalObjMap_eq, totalObjMap_eq]
  exact totalObjFamilyMap_stratumMap (f.isHomOn Set.univ) h (by simp)

/-- On the top stratum of `t`, the map along the stratum is `f.app t`, up to the identifications
`FlowModule.totalObjTopIso`. -/
@[reassoc (attr := simp)]
lemma totalObjMap_totalObjTopIso_hom (t : Triple P) :
    totalObjMap f (Stratum.top t) ≫ (W'.totalObjTopIso t).hom =
      (W.totalObjTopIso t).hom ≫ f.app t := by
  rw [totalObjMap_eq, totalObjFamilyMap_totalObjTopIso_hom]

/-- The maps along strata commute with the total maps:
`totalObjMap f s ≫ W'.totalMap s = W.totalMap s ≫ f.app t`. -/
@[reassoc (attr := simp)]
lemma totalObjMap_totalMap (s : Stratum t) :
    totalObjMap f s ≫ W'.totalMap s = W.totalMap s ≫ f.app t := by
  rw [← W.stratumMap_comp_totalObjTopIso_hom s.le_top,
    ← W'.stratumMap_comp_totalObjTopIso_hom s.le_top, totalObjMap_stratumMap_assoc,
    Category.assoc, totalObjMap_totalObjTopIso_hom]

variable (t) in
/-- The natural transformation between the functors on the strata of `t` of two flow modules
that a map of flow modules `f` gives: its component at a stratum `s` is `totalObjMap f s`. -/
@[expose, simps]
noncomputable def totalObjFunctorMap : W.totalObjFunctor t ⟶ W'.totalObjFunctor t where
  app s := totalObjMap f s
  naturality _ _ g := (totalObjMap_stratumMap f (leOfHom g)).symm

/-- The identity of a flow module gives the identity natural transformation. -/
@[simp]
lemma totalObjFunctorMap_id : totalObjFunctorMap (𝟙 W) t = 𝟙 _ := by
  ext s
  exact totalObjMap_id s

/-- A composite of maps of flow modules gives the composite natural transformation. -/
@[simp]
lemma totalObjFunctorMap_comp (g : W' ⟶ W'') :
    totalObjFunctorMap (f ≫ g) t = totalObjFunctorMap f t ≫ totalObjFunctorMap g t := by
  ext s
  exact totalObjMap_comp f g s

end FlowModule

end SymplecticGeometry

end
