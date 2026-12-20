/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalMap
import SymplecticGeometry.CategoryTheory.Monoidal.ListTensor

/-!
# The object of a flow module along a product of strata

For a flow module `W` in a monoidal category, a product map `h : t.IsProd t₁ t₂` and strata `s₁`
of `t₁` and `s₂` of `t₂`, the factors of the stratum `Stratum.prod h s₁ s₂` of `t` are those of
`s₁` followed by those of `s₂` [Pardon2016, §7.1], so the object of `W` along it is the tensor
product of the objects along `s₁` and `s₂`. This file shows that this identification is natural
in `s₁` and `s₂` for the maps of `W` between strata (`FlowModule.stratumMap`), which are the
maps of `FlowModule.totalObjFunctor` on the strata below a product stratum (`Stratum.Iic_prod`).

## Main definitions and results

* `FlowModule.totalObjProdIso W h s₁ s₂ : W.totalObj (Stratum.prod h s₁ s₂) ≅
  W.totalObj s₁ ⊗ W.totalObj s₂`: the identification, by Tau Ceti's
  `TauCeti.listTensorAppendIso` and `Stratum.factors_prod`.
* `FlowModule.mergeMap_prod_left`, `FlowModule.mergeMap_prod_right`,
  `FlowModule.addVertexMap_prod_left`, `FlowModule.addVertexMap_prod_right`: a merge or an added
  vertex in one of the two strata of a product is that step of the product, tensored with the
  identity of the other stratum, through `FlowModule.totalObjProdIso`.
* `FlowModule.stratumMap_prod_left`, `FlowModule.stratumMap_prod_right` and
  `FlowModule.stratumMap_prod_le_prod`: for `s₁ ≤ s₁'` and `s₂ ≤ s₂'`, the map of `W` from
  `Stratum.prod h s₁ s₂` to `Stratum.prod h s₁' s₂'` is the tensor product of the maps from `s₁`
  to `s₁'` and from `s₂` to `s₂'`, through `FlowModule.totalObjProdIso`.
* `FlowModule.totalObjProdIso_hom_tensorHom_totalObjTopIso`: on the top strata,
  `FlowModule.totalObjProdIso` followed by `FlowModule.totalObjTopIso` on each side is the
  identification `FlowModule.totalObj_prod_top` followed by a right unitor, so that
  `FlowModule.totalObjProdIso_hom_comp_prod` writes `FlowModule.totalMap_prod_top` through it.
* `FlowModule.totalMap_prod`: the total map along `Stratum.prod h s₁ s₂` is the tensor product
  of the total maps along `s₁` and `s₂`, through `FlowModule.totalObjProdIso`, followed by the
  product map `W.prod h`. This is the main result about `FlowModule.totalMap`; it is proved from
  the top case `FlowModule.totalObjProdIso_hom_comp_prod` and `FlowModule.stratumMap_prod_le_prod`.

## Implementation notes

The maps between strata are composites along chains of merges and added vertices
(`FlowModule.chainMap_eq_stratumMap`), and a merge or an added vertex in `s₁` or `s₂` is one of
the product (`Stratum.merge_prod_left`, `Stratum.addVertex_prod_left` and their `right`
versions), so the naturality is proved by induction on a chain, from the one-step case. There the
maps of `W` are those of lists (`FlowModule.mergeMap_eq_listProdMap`,
`FlowModule.addVertexMap_eq_listFaceMap`), which commute with `TauCeti.listTensorAppendIso` by
`FlowModule.listTensorAppendIso_hom_listProdMap_whiskerRight` and its relatives.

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

variable {t t₁ t₂ : Triple P}

open Stratum

/-- The object of a flow module `W` along the product `Stratum.prod h s₁ s₂` of strata, for a
product map `h : t.IsProd t₁ t₂`, is the tensor product of the objects along `s₁` and `s₂`: the
factors of the product are those of `s₁` followed by those of `s₂` (`Stratum.factors_prod`), and
Tau Ceti's `listTensorAppendIso` splits the product along such a concatenation. -/
def totalObjProdIso (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    W.totalObj (Stratum.prod h s₁ s₂) ≅ W.totalObj s₁ ⊗ W.totalObj s₂ :=
  eqToIso ((W.totalObj_def _).trans (congrArg (listTensor W.obj) (factors_prod h s₁ s₂))) ≪≫
    listTensorAppendIso W.obj s₁.factors s₂.factors ≪≫
    eqToIso (by rw [totalObj_def, totalObj_def])

lemma totalObjProdIso_def (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    W.totalObjProdIso h s₁ s₂ =
      eqToIso ((W.totalObj_def _).trans (congrArg (listTensor W.obj) (factors_prod h s₁ s₂))) ≪≫
        listTensorAppendIso W.obj s₁.factors s₂.factors ≪≫
        eqToIso (by rw [totalObj_def, totalObj_def]) :=
  (rfl)

/-- Merging the factors `i - 1` and `i` of the first stratum of a product of strata, for
`0 < i < s₁.m`, is the merge of those factors of `s₁`, tensored with the identity of the object
along `s₂`, through `FlowModule.totalObjProdIso`. -/
@[reassoc]
theorem mergeMap_prod_left (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) (i : ℕ)
    (h₀ : 0 < i) (h₁ : i < s₁.m) :
    W.mergeMap (Stratum.prod h s₁ s₂) i h₀ (by rw [m_prod]; omega) ≫
        eqToHom (congrArg W.totalObj (merge_prod_left h s₁ s₂ i h₀ h₁)) ≫
        (W.totalObjProdIso h _ s₂).hom =
      (W.totalObjProdIso h s₁ s₂).hom ≫ (W.mergeMap s₁ i h₀ h₁ ▷ W.totalObj s₂) := by
  have hs := (s₁.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm
  have := listTensorAppendIso_hom_whiskerRight_of_eq W.obj (L₂ := s₂.factors)
    (W.listProdMap (s₁.factors.take (i - 1)) (s₁.factors.drop (i + 1))
      (s₁.isProd_factor_merge i h₀ h₁))
    (eqToHom (by simp) ≫ W.listProdMap (s₁.factors.take (i - 1))
      (s₁.factors.drop (i + 1) ++ s₂.factors) (s₁.isProd_factor_merge i h₀ h₁) ≫
        eqToHom (by simp))
    (by rw [W.listTensorAppendIso_hom_listProdMap_whiskerRight]; simp only [Category.assoc])
    hs (s₁.factors_merge i h₀ h₁)
    ((W.totalObj_def _).trans (congrArg (listTensor W.obj) (factors_prod h s₁ s₂)))
    (Y' := W.totalObj (s₁.merge i h₀ h₁) ⊗ W.totalObj s₂)
    (by rw [totalObj_def, totalObj_def]) (W.totalObj_def s₂)
  rw [W.mergeMap_eq_listProdMap _ i h₀ _ (s₁.isProd_factor_merge i h₀ h₁)
      (pre := s₁.factors.take (i - 1)) (post := s₁.factors.drop (i + 1) ++ s₂.factors)
      (by simp only [List.length_take, length_factors]; omega)
      (by rw [factors_prod]; exact (congrArg (· ++ s₂.factors) hs).trans (by simp))
      (by rw [merge_prod_left h s₁ s₂ i h₀ h₁, factors_prod, factors_merge]; simp),
    mergeMap_def, totalObjProdIso_def, totalObjProdIso_def]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, comp_whiskerRight, eqToHom_whiskerRight,
    eqToHom_trans_assoc] at this ⊢
  exact this


/-- Merging the factors `s₁.m + i - 1` and `s₁.m + i` of a product of strata, for
`0 < i < s₂.m`, is the merge of the factors `i - 1` and `i` of `s₂`, tensored on the left with
the identity of the object along `s₁`, through `FlowModule.totalObjProdIso`. -/
@[reassoc]
theorem mergeMap_prod_right (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) (i : ℕ)
    (h₀ : 0 < i) (h₁ : i < s₂.m) :
    W.mergeMap (Stratum.prod h s₁ s₂) (s₁.m + i) (by omega) (by rw [m_prod]; omega) ≫
        eqToHom (congrArg W.totalObj (merge_prod_right h s₁ s₂ i h₀ h₁)) ≫
        (W.totalObjProdIso h s₁ _).hom =
      (W.totalObjProdIso h s₁ s₂).hom ≫ (W.totalObj s₁ ◁ W.mergeMap s₂ i h₀ h₁) := by
  have hs := (s₂.take_append_factor_cons_factor_cons_drop i h₀ h₁).symm
  have := listTensorAppendIso_hom_whiskerLeft_of_eq W.obj (L₁ := s₁.factors)
    (W.listProdMap (s₂.factors.take (i - 1)) (s₂.factors.drop (i + 1))
      (s₂.isProd_factor_merge i h₀ h₁))
    (eqToHom (by simp) ≫ W.listProdMap (s₁.factors ++ s₂.factors.take (i - 1))
      (s₂.factors.drop (i + 1)) (s₂.isProd_factor_merge i h₀ h₁) ≫ eqToHom (by simp))
    (by rw [W.listTensorAppendIso_hom_whiskerLeft_listProdMap]; simp only [Category.assoc])
    hs (s₂.factors_merge i h₀ h₁)
    ((W.totalObj_def _).trans (congrArg (listTensor W.obj) (factors_prod h s₁ s₂)))
    (Y' := W.totalObj s₁ ⊗ W.totalObj (s₂.merge i h₀ h₁))
    (by rw [totalObj_def, totalObj_def]) (W.totalObj_def s₁)
  rw [W.mergeMap_eq_listProdMap _ (s₁.m + i) _ _ (s₂.isProd_factor_merge i h₀ h₁)
      (pre := s₁.factors ++ s₂.factors.take (i - 1)) (post := s₂.factors.drop (i + 1))
      (by simp only [List.length_append, List.length_take, length_factors]; omega)
      (by rw [factors_prod]; exact (congrArg (s₁.factors ++ ·) hs).trans (by simp))
      (by rw [merge_prod_right h s₁ s₂ i h₀ h₁, factors_prod, factors_merge]; simp),
    mergeMap_def, totalObjProdIso_def, totalObjProdIso_def]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, whiskerLeft_comp, whiskerLeft_eqToHom,
    eqToHom_trans_assoc] at this ⊢
  exact this

/-- Adding to a product of strata the image `h.embLeft v` of a vertex `v` that `s₁` misses is
adding `v` to `s₁`, tensored with the identity of the object along `s₂`, through
`FlowModule.totalObjProdIso`. -/
@[reassoc]
theorem addVertexMap_prod_left (h : t.IsProd t₁ t₂) {s₁ : Stratum t₁} (s₂ : Stratum t₂)
    {v : Fin (t₁.n + 1)} (hv : v ∉ s₁.vertices) :
    W.addVertexMap (Stratum.prod h s₁ s₂) (embLeft_notMem_vertices_prod h s₂ hv) ≫
        eqToHom (congrArg W.totalObj (addVertex_prod_left h s₂ hv)) ≫
        (W.totalObjProdIso h _ s₂).hom =
      (W.totalObjProdIso h s₁ s₂).hom ≫ (W.addVertexMap s₁ hv ▷ W.totalObj s₂) := by
  have hs := (s₁.take_append_factor_cons_drop (s₁.addVertexIndex hv)).symm
  have := listTensorAppendIso_hom_whiskerRight_of_eq W.obj (L₂ := s₂.factors)
    (W.listFaceMap (s₁.factors.take (s₁.addVertexIndex hv))
      (s₁.factors.drop (s₁.addVertexIndex hv + 1)) (s₁.isFace_factor_addVertex hv))
    (eqToHom (by simp) ≫ W.listFaceMap (s₁.factors.take (s₁.addVertexIndex hv))
      (s₁.factors.drop (s₁.addVertexIndex hv + 1) ++ s₂.factors)
        (s₁.isFace_factor_addVertex hv) ≫ eqToHom (by simp))
    (by rw [W.listTensorAppendIso_hom_listFaceMap_whiskerRight]; simp only [Category.assoc])
    hs (s₁.factors_addVertex hv)
    ((W.totalObj_def _).trans (congrArg (listTensor W.obj) (factors_prod h s₁ s₂)))
    (Y' := W.totalObj (s₁.addVertex hv) ⊗ W.totalObj s₂)
    (by rw [totalObj_def, totalObj_def]) (W.totalObj_def s₂)
  have hc := (s₁.addVertexIndex hv).isLt
  have hC := val_addVertexIndex_prod_left h s₂ hv
  have hA : ((Stratum.prod h s₁ s₂).a ((Stratum.prod h s₁ s₂).addVertexIndex
      (embLeft_notMem_vertices_prod h s₂ hv)).castSucc : ℕ) =
      s₁.a (s₁.addVertexIndex hv).castSucc := by
    rw [val_a_prod_of_le h _ _ (by simp only [Fin.val_castSucc]; omega)]
    congr 2
    exact Fin.ext (by simp only [Fin.val_castSucc]; exact hC)
  rw [W.addVertexMap_eq_listFaceMap _ _ (s₁.isFace_factor_addVertex hv)
      (pre := s₁.factors.take (s₁.addVertexIndex hv))
      (post := s₁.factors.drop (s₁.addVertexIndex hv + 1) ++ s₂.factors)
      (by rw [hC]; simp only [List.length_take, length_factors]; omega)
      (by rw [val_indexAbove_prod_left h s₂ hv, hA])
      (by rw [factors_prod]; exact (congrArg (· ++ s₂.factors) hs).trans (by simp))
      (by rw [addVertex_prod_left h s₂ hv, factors_prod, factors_addVertex]; simp),
    addVertexMap_def, totalObjProdIso_def, totalObjProdIso_def]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, comp_whiskerRight, eqToHom_whiskerRight,
    eqToHom_trans_assoc] at this ⊢
  exact this

/-- Adding to a product of strata the image `h.embRight v` of a vertex `v` that `s₂` misses is
adding `v` to `s₂`, tensored on the left with the identity of the object along `s₁`, through
`FlowModule.totalObjProdIso`. -/
@[reassoc]
theorem addVertexMap_prod_right (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) {s₂ : Stratum t₂}
    {v : Fin (t₂.n + 1)} (hv : v ∉ s₂.vertices) :
    W.addVertexMap (Stratum.prod h s₁ s₂) (embRight_notMem_vertices_prod h s₁ hv) ≫
        eqToHom (congrArg W.totalObj (addVertex_prod_right h s₁ hv)) ≫
        (W.totalObjProdIso h s₁ _).hom =
      (W.totalObjProdIso h s₁ s₂).hom ≫ (W.totalObj s₁ ◁ W.addVertexMap s₂ hv) := by
  have hs := (s₂.take_append_factor_cons_drop (s₂.addVertexIndex hv)).symm
  have := listTensorAppendIso_hom_whiskerLeft_of_eq W.obj (L₁ := s₁.factors)
    (W.listFaceMap (s₂.factors.take (s₂.addVertexIndex hv))
      (s₂.factors.drop (s₂.addVertexIndex hv + 1)) (s₂.isFace_factor_addVertex hv))
    (eqToHom (by simp) ≫ W.listFaceMap (s₁.factors ++ s₂.factors.take (s₂.addVertexIndex hv))
      (s₂.factors.drop (s₂.addVertexIndex hv + 1)) (s₂.isFace_factor_addVertex hv) ≫
        eqToHom (by simp))
    (by rw [W.listTensorAppendIso_hom_whiskerLeft_listFaceMap]; simp only [Category.assoc])
    hs (s₂.factors_addVertex hv)
    ((W.totalObj_def _).trans (congrArg (listTensor W.obj) (factors_prod h s₁ s₂)))
    (Y' := W.totalObj s₁ ⊗ W.totalObj (s₂.addVertex hv))
    (by rw [totalObj_def, totalObj_def]) (W.totalObj_def s₁)
  have hc := (s₂.addVertexIndex hv).isLt
  have hC := val_addVertexIndex_prod_right h s₁ hv
  have hA : ((Stratum.prod h s₁ s₂).a ((Stratum.prod h s₁ s₂).addVertexIndex
      (embRight_notMem_vertices_prod h s₁ hv)).castSucc : ℕ) =
      s₁.ℓ + s₂.a (s₂.addVertexIndex hv).castSucc := by
    rw [val_a_prod_of_ge h _ _ (by simp only [Fin.val_castSucc]; omega)]
    congr 3
    exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
  rw [W.addVertexMap_eq_listFaceMap _ _ (s₂.isFace_factor_addVertex hv)
      (pre := s₁.factors ++ s₂.factors.take (s₂.addVertexIndex hv))
      (post := s₂.factors.drop (s₂.addVertexIndex hv + 1))
      (by rw [hC]; simp only [List.length_append, List.length_take, length_factors]; omega)
      (by rw [val_indexAbove_prod_right h s₁ hv, hA]; omega)
      (by rw [factors_prod]; exact (congrArg (s₁.factors ++ ·) hs).trans (by simp))
      (by rw [addVertex_prod_right h s₁ hv, factors_prod, factors_addVertex]; simp),
    addVertexMap_def, totalObjProdIso_def, totalObjProdIso_def]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, whiskerLeft_comp, whiskerLeft_eqToHom,
    eqToHom_trans_assoc] at this ⊢
  exact this


/-- For `s₁ ≤ s₁'`, the map of `W` from `Stratum.prod h s₁ s₂` to `Stratum.prod h s₁' s₂` is the
map from `s₁` to `s₁'`, tensored with the identity of the object along `s₂`, through
`FlowModule.totalObjProdIso`. -/
@[reassoc]
theorem stratumMap_prod_left (h : t.IsProd t₁ t₂) {s₁ s₁' : Stratum t₁} (s₂ : Stratum t₂)
    (h₁ : s₁ ≤ s₁') :
    W.stratumMap (prod_le_prod h h₁ (le_refl s₂)) ≫ (W.totalObjProdIso h s₁' s₂).hom =
      (W.totalObjProdIso h s₁ s₂).hom ≫ (W.stratumMap h₁ ▷ W.totalObj s₂) := by
  obtain ⟨c⟩ := nonempty_chain_iff_le.2 h₁
  induction c with
  | nil s => simp
  | @merge s s' i h₀ hi c ih =>
    rw [← W.stratumMap_trans (prod_le_prod h (s.le_merge i h₀ hi) (le_refl s₂))
        (prod_le_prod h c.le (le_refl s₂)),
      W.stratumMap_eq_comp_eqToHom ((Stratum.prod h s s₂).le_merge i h₀ (by rw [m_prod]; omega))
        (merge_prod_left h s s₂ i h₀ hi),
      stratumMap_merge, Category.assoc, Category.assoc, ih c.le, W.mergeMap_prod_left_assoc,
      ← stratumMap_merge, ← comp_whiskerRight, stratumMap_trans]
  | @addVertex s s' v hv c ih =>
    rw [← W.stratumMap_trans (prod_le_prod h (s.le_addVertex hv) (le_refl s₂))
        (prod_le_prod h c.le (le_refl s₂)),
      W.stratumMap_eq_comp_eqToHom
        ((Stratum.prod h s s₂).le_addVertex (embLeft_notMem_vertices_prod h s₂ hv))
        (addVertex_prod_left h s₂ hv),
      stratumMap_addVertex, Category.assoc, Category.assoc, ih c.le,
      W.addVertexMap_prod_left_assoc, ← stratumMap_addVertex, ← comp_whiskerRight,
      stratumMap_trans]

/-- For `s₂ ≤ s₂'`, the map of `W` from `Stratum.prod h s₁ s₂` to `Stratum.prod h s₁ s₂'` is the
map from `s₂` to `s₂'`, tensored on the left with the identity of the object along `s₁`, through
`FlowModule.totalObjProdIso`. -/
@[reassoc]
theorem stratumMap_prod_right (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) {s₂ s₂' : Stratum t₂}
    (h₂ : s₂ ≤ s₂') :
    W.stratumMap (prod_le_prod h (le_refl s₁) h₂) ≫ (W.totalObjProdIso h s₁ s₂').hom =
      (W.totalObjProdIso h s₁ s₂).hom ≫ (W.totalObj s₁ ◁ W.stratumMap h₂) := by
  obtain ⟨c⟩ := nonempty_chain_iff_le.2 h₂
  induction c with
  | nil s => simp
  | @merge s s' i h₀ hi c ih =>
    rw [← W.stratumMap_trans (prod_le_prod h (le_refl s₁) (s.le_merge i h₀ hi))
        (prod_le_prod h (le_refl s₁) c.le),
      W.stratumMap_eq_comp_eqToHom
        ((Stratum.prod h s₁ s).le_merge (s₁.m + i) (by omega) (by rw [m_prod]; omega))
        (merge_prod_right h s₁ s i h₀ hi),
      stratumMap_merge, Category.assoc, Category.assoc, ih c.le, W.mergeMap_prod_right_assoc,
      ← stratumMap_merge, ← whiskerLeft_comp, stratumMap_trans]
  | @addVertex s s' v hv c ih =>
    rw [← W.stratumMap_trans (prod_le_prod h (le_refl s₁) (s.le_addVertex hv))
        (prod_le_prod h (le_refl s₁) c.le),
      W.stratumMap_eq_comp_eqToHom
        ((Stratum.prod h s₁ s).le_addVertex (embRight_notMem_vertices_prod h s₁ hv))
        (addVertex_prod_right h s₁ hv),
      stratumMap_addVertex, Category.assoc, Category.assoc, ih c.le,
      W.addVertexMap_prod_right_assoc, ← stratumMap_addVertex, ← whiskerLeft_comp,
      stratumMap_trans]

/-- For `s₁ ≤ s₁'` and `s₂ ≤ s₂'`, the map of `W` from `Stratum.prod h s₁ s₂` to
`Stratum.prod h s₁' s₂'` is the tensor product of the maps from `s₁` to `s₁'` and from `s₂` to
`s₂'`, through `FlowModule.totalObjProdIso`: the identification is natural in both strata. -/
@[reassoc]
theorem stratumMap_prod_le_prod (h : t.IsProd t₁ t₂) {s₁ s₁' : Stratum t₁} {s₂ s₂' : Stratum t₂}
    (h₁ : s₁ ≤ s₁') (h₂ : s₂ ≤ s₂') :
    W.stratumMap (prod_le_prod h h₁ h₂) ≫ (W.totalObjProdIso h s₁' s₂').hom =
      (W.totalObjProdIso h s₁ s₂).hom ≫ (W.stratumMap h₁ ⊗ₘ W.stratumMap h₂) := by
  rw [← W.stratumMap_trans (prod_le_prod h h₁ (le_refl s₂)) (prod_le_prod h (le_refl s₁') h₂),
    Category.assoc, stratumMap_prod_right, stratumMap_prod_left_assoc, tensorHom_def]

/-- The step of `FlowModule.totalObjProdIso_hom_tensorHom_totalObjTopIso` on lists of one entry,
with the lists and objects as variables so that they can be substituted. -/
private lemma top_aux {L₁ L₂ : List (Triple P)} (e₁ : L₁ = [t₁]) (e₂ : L₂ = [t₂]) {X A B : C}
    (eX : X = listTensor W.obj (L₁ ++ L₂)) (eA : A = listTensor W.obj L₁)
    (eB : B = listTensor W.obj L₂) :
    eqToHom eX ≫ (listTensorAppendIso W.obj L₁ L₂).hom ≫
        eqToHom (by rw [eA, eB] : listTensor W.obj L₁ ⊗ listTensor W.obj L₂ = A ⊗ B) ≫
        ((eqToHom (by rw [eA, e₁]; rfl : A = W.obj t₁ ⊗ 𝟙_ C) ≫ (ρ_ (W.obj t₁)).hom) ⊗ₘ
          (eqToHom (by rw [eB, e₂]; rfl : B = W.obj t₂ ⊗ 𝟙_ C) ≫ (ρ_ (W.obj t₂)).hom)) =
      eqToHom (by rw [eX, e₁, e₂]; rfl) ≫ (W.obj t₁ ◁ (ρ_ (W.obj t₂)).hom) := by
  subst e₁ e₂ eX eA eB
  simp [tensorHom_def]

/-- On the product of the top strata of `t₁` and `t₂`, `FlowModule.totalObjProdIso` followed by
the identifications `FlowModule.totalObjTopIso` of the objects along the top strata with `W.obj t₁`
and `W.obj t₂` is the identification `FlowModule.totalObj_prod_top` of the object along that
stratum with `W.obj t₁ ⊗ (W.obj t₂ ⊗ 𝟙_ C)`, followed by the right unitor of `W.obj t₂`. -/
theorem totalObjProdIso_hom_tensorHom_totalObjTopIso (h : t.IsProd t₁ t₂) :
    (W.totalObjProdIso h (top t₁) (top t₂)).hom ≫
        ((W.totalObjTopIso t₁).hom ⊗ₘ (W.totalObjTopIso t₂).hom) =
      eqToHom (W.totalObj_prod_top h) ≫ (W.obj t₁ ◁ (ρ_ (W.obj t₂)).hom) := by
  simp only [totalObjProdIso_def, totalObjTopIso_def, Iso.trans_hom, eqToIso.hom, Category.assoc]
  exact W.top_aux factors_top factors_top
    ((W.totalObj_def _).trans (congrArg (listTensor W.obj) (factors_prod h (top t₁) (top t₂))))
    (W.totalObj_def _) (W.totalObj_def _)

/-- The total map along the product of the top strata of `t₁` and `t₂` is the product map
`W.prod h`, after `FlowModule.totalObjProdIso` and the identifications
`FlowModule.totalObjTopIso`: `FlowModule.totalMap_prod_top` through `FlowModule.totalObjProdIso`.
-/
theorem totalObjProdIso_hom_comp_prod (h : t.IsProd t₁ t₂) :
    (W.totalObjProdIso h (top t₁) (top t₂)).hom ≫
        ((W.totalObjTopIso t₁).hom ⊗ₘ (W.totalObjTopIso t₂).hom) ≫ W.prod h =
      W.totalMap (Stratum.prod h (top t₁) (top t₂)) := by
  rw [reassoc_of% W.totalObjProdIso_hom_tensorHom_totalObjTopIso h, totalMap_prod_top]

/-- The total map of `W` along the product `Stratum.prod h s₁ s₂` of strata `s₁` of `t₁` and `s₂`
of `t₂` is the tensor product of the total maps along `s₁` and `s₂`, after
`FlowModule.totalObjProdIso`, followed by the product map `W.prod h`. -/
theorem totalMap_prod (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    W.totalMap (Stratum.prod h s₁ s₂) =
      (W.totalObjProdIso h s₁ s₂).hom ≫ (W.totalMap s₁ ⊗ₘ W.totalMap s₂) ≫ W.prod h := by
  rw [← W.stratumMap_comp_totalMap (prod_le_prod h s₁.le_top s₂.le_top),
    ← totalObjProdIso_hom_comp_prod,
    reassoc_of% W.stratumMap_prod_le_prod h s₁.le_top s₂.le_top,
    tensorHom_comp_tensorHom_assoc]
  simp

end FlowModule

end SymplecticGeometry

end
