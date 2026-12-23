/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# Normal coordinates under a change of charts with the same manifold interior

This file compares the isomorphisms that a normal coordinate gives when the charts change but the
manifold interior does not. Two kinds of change are treated:

* a change of the model of the slice `C`, where the slice isomorphisms of the two models agree
  through the equality of the two orientation sheaves of `C`;
* a change of the charted structure of the ambient space, where the product chart isomorphisms of
  two normal slice charts agree after excision and a change of degree, and the stalk and slice
  isomorphisms agree through the equalities of the orientation sheaves of the ambient space and of
  the slice.

## Two models of the slice

Let `ν : T → F` be a normal coordinate of a slice `C ⊆ T` for two models with corners of the
slice: `I₁` on `E₁` and `I₂` on `E₂`, which may be different vector spaces. So `C` is charted in
two ways, on `H₁` and on `H₂`. Where the two charted structures have the same manifold interior,
they give the same orientation sheaf of `C`, since `dim E₁ = dim E₂`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`). The slice isomorphisms
that the two models give agree through that equality:

* on stalks, for normal slice charts `e` of `(ν, C)` for `I₁` and `e₂` for `I₂`: the stalk
  isomorphism of `e₂` is that of `e` followed, on the second factor, by the identification of the
  stalks of the two orientation sheaves of `C`
  (`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv_apply_eq_of_interior_eq`), and
  the same for the normal coordinates
  (`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_apply_eq_of_interior_eq`);
* on sheaves, for the charts `SymplecticGeometry.IsNormalCoordinate.chartedSpace` of the two
  normal coordinates, which have the same manifold interior: the slice isomorphism
  `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` for `I₂`, followed by the
  identification of the two orientation sheaves of `C`, is that for `I₁`
  (`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_eqToHom`). Here
  `dim E₁ = dim E₂` is a hypothesis, so that the statement holds for an empty slice too.

For the stalk statement, the cross product with the orientation line of `F` is injective, so it
suffices to compare the two sides after it. There three changes of degree compare them: that of
the stalks of the two orientation sheaves of `C` with local homology
(`SymplecticGeometry.eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq`), its
commuting with the cross product (`SymplecticGeometry.orientationLineCross_lTensor_eqToHom`),
and the independence of the product chart isomorphism of the model of the slice
(`IsNormalSliceChart.eqToHom_comp_localHomologyProductChartIso_hom`). The statement for sheaves
follows the proof of `IsNormalCoordinate.sliceOrientationSheafIso_continuousLinearEquiv_comp_hom`:
`SymplecticGeometry.orientationSheaf_hom_ext` reduces it to the stalks at interior points, where
`IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom` reads both slice isomorphisms
through the stalk isomorphisms, which the stalk statement compares.

## Two charted structures on the ambient space

Let `T'` be charted in two ways, for models `J₁` on `E₀₁` and `J₂` on `E₀₂`, with the same
manifold interior and `dim E₀₁ = dim E₀₂`, and let `e₁` and `e₂` be normal slice charts of one pair
`(ν', C')` for the first and for the second. Their product chart isomorphisms land in local
homology of the manifold interior of `T'` in the two degrees `dim E₀₁` and `dim E₀₂`; after
excision into `T'` and the change of degree, they agree
(`IsNormalSliceChart.localHomologyProductChartIso_hom_comp_eqToHom_of_interior_eq`).

Read for the first charted structure (`SymplecticGeometry.IsNormalSliceChart.of_interior_eq`),
`e₂` is compared with `e₁` by `IsNormalSliceChart.eqToHom_comp_localHomologyProductChartIso_hom`;
what is left is the one chart `e₂` read for the two charted structures, where on the source of the
product chart for the first, which lies in that for the second, both sides are the map of local
homology of the same map into `T'`, in the two degrees.

With `C'` charted twice with the same manifold interior, and the two orientation sheaves of `T'`
and of `C'` identified as above, the stalk isomorphisms of `e₁` and `e₂` agree
(`IsNormalSliceChart.orientationSheafStalkEquiv_eqToHom_apply_of_interior_eq`), and so do those
of a normal coordinate `ν'` of `C'` for both charted structures
(`IsNormalCoordinate.orientationSheafStalkEquiv_eqToHom_apply_of_interior_eq`). The proof is that
of the stalk statement for two models of the slice, with the stalks of the orientation sheaf of
`T'` read in local homology of `T'` itself, where the two charted structures can be compared
(`SymplecticGeometry.eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq`), and
with the comparison of product chart isomorphisms above. On sheaves, for the charts
`IsNormalCoordinate.chartedSpace` of `C'` that `ν'` gives for the two charted structures, the
slice isomorphisms agree through the two equalities of orientation sheaves
(`IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_eqToHom_of_interior_eq`), by the proof of
`IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_eqToHom`. The dimension equations are
hypotheses there, so that the statement holds for an empty slice too.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the slices) and Definition A.6.2 (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Set Topology Manifold TopologicalSpace Module TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} (k : Type w) [CommRing k]

namespace IsNormalSliceChart

/-- **The stalk isomorphisms of normal slice charts for two models of the slice.** Let `e` and
`e₂` be normal slice charts of `(ν, C)` for models `I₁` on `E₁` and `I₂` on `E₂` of the slice, and
let `C` be charted on `H₁` and on `H₂` with the same manifold interior. At a point `x` of `C` in
both sources, in the manifold interior of `T` and in that of `C`, the stalk isomorphism of `e₂`
sends `s` to the image of that of `e` under the identification, on the second factor, of the
stalks of the two orientation sheaves of `C`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`, with `dim E₁ = dim E₂`
from `IsNormalSliceChart.finrank_eq_add`). -/
theorem orientationSheafStalkEquiv_apply_eq_of_interior_eq
    {e : OpenPartialHomeomorph T (F × H₁)} (he : IsNormalSliceChart I I₁ ν C e)
    {e₂ : OpenPartialHomeomorph T (F × H₂)} (he₂ : IsNormalSliceChart I I₂ ν C e₂)
    [c₁ : ChartedSpace H₁ C] [c₂ : ChartedSpace H₂ C] (h : I₁.interior C = I₂.interior C)
    (x : C) (hx : (x : T) ∈ e.source) (hx₂ : (x : T) ∈ e₂.source)
    (hxT : (x : T) ∈ I.interior T) (hx₁C : x ∈ I₁.interior C) (hx₂C : x ∈ I₂.interior C)
    (s : (orientationSheaf k T I).presheaf.stalk (x : T)) :
    he₂.orientationSheafStalkEquiv k x hx₂ hxT hx₂C s =
      (eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of C) ↦
        G.presheaf.stalk x) (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂
          (Nat.add_left_cancel ((he.finrank_eq_add hx).symm.trans (he₂.finrank_eq_add hx₂)))
          h))).hom.lTensor _
        (he.orientationSheafStalkEquiv k x hx hxT hx₁C s) := by
  have hq := (he.finrank_eq_add hx).symm.trans (he₂.finrank_eq_add hx₂)
  have hE := Nat.add_left_cancel hq
  have hinj := (orientationLineCrossStalkEquiv k F I₂ ⟨x, hx₂C⟩).injective
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_orientationLineCrossStalkEquiv] at hinj
  refine hinj ?_
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (LinearMap.lTensor _ _), ← LinearMap.lTensor_comp,
    ← ModuleCat.hom_comp,
    eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE h (x : C)
      hx₁C hx₂C, ModuleCat.hom_comp, LinearMap.lTensor_comp, LinearMap.comp_apply,
    orientationLineCross_lTensor_eqToHom k F (x : C) hE,
    he.orientationLineCross_map_orientationSheafStalkEquiv k x hx hxT hx₁C s,
    he₂.orientationLineCross_map_orientationSheafStalkEquiv k x hx₂ hxT hx₂C s]
  -- the product chart isomorphisms of `e` and `e₂` differ by the change of degree
  have hI : eqToIso (congrArg
        (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C))) hq) ≪≫
      he₂.localHomologyProductChartIso k x hx₂ hxT =
      he.localHomologyProductChartIso k x hx hxT :=
    Iso.ext (he.eqToHom_comp_localHomologyProductChartIso_hom k he₂ x hx hx₂ hxT)
  have hinv : (he₂.localHomologyProductChartIso k x hx₂ hxT).inv =
      (he.localHomologyProductChartIso k x hx hxT).inv ≫ eqToHom (congrArg
        (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C))) hq) := by
    simp [← hI]
  rw [hinv, ConcreteCategory.comp_apply]

end IsNormalSliceChart

namespace IsNormalCoordinate

/-- **The stalk isomorphisms of a normal coordinate for two models of the slice.** Let `ν` be a
normal coordinate of `C` for models `I₁` on `E₁` and `I₂` on `E₂` of the slice, and let `C` be
charted on `H₁` and on `H₂` with the same manifold interior. At a point `x` of `C` in the
manifold interior of `T` and in that of `C`, the stalk isomorphism of `ν` for `I₂` sends `s` to
the image of that for `I₁` under the identification, on the second factor, of the stalks of the
two orientation sheaves of `C`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`, with `dim E₁ = dim E₂`
from `IsNormalSliceChart.finrank_eq_add`). -/
theorem orientationSheafStalkEquiv_apply_eq_of_interior_eq (h₁ : IsNormalCoordinate I I₁ ν C)
    (h₂ : IsNormalCoordinate I I₂ ν C) [c₁ : ChartedSpace H₁ C] [c₂ : ChartedSpace H₂ C]
    (h : I₁.interior C = I₂.interior C) (x : C) (hxT : (x : T) ∈ I.interior T)
    (hx₁C : x ∈ I₁.interior C) (hx₂C : x ∈ I₂.interior C)
    (s : (orientationSheaf k T I).presheaf.stalk (x : T)) :
    h₂.orientationSheafStalkEquiv k x hxT hx₂C s =
      (eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of C) ↦
        G.presheaf.stalk x) (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂
          (Nat.add_left_cancel
            (((h₁.isNormalSliceChart_chart x).finrank_eq_add (h₁.mem_chart_source x)).symm.trans
              ((h₂.isNormalSliceChart_chart x).finrank_eq_add (h₂.mem_chart_source x))))
          h))).hom.lTensor _
        (h₁.orientationSheafStalkEquiv k x hxT hx₁C s) := by
  rw [h₂.orientationSheafStalkEquiv_eq k (h₂.isNormalSliceChart_chart x) x (h₂.mem_chart_source x)
      hxT hx₂C,
    h₁.orientationSheafStalkEquiv_eq k (h₁.isNormalSliceChart_chart x) x (h₁.mem_chart_source x)
      hxT hx₁C]
  exact (h₁.isNormalSliceChart_chart x).orientationSheafStalkEquiv_apply_eq_of_interior_eq k
    (h₂.isNormalSliceChart_chart x) h x (h₁.mem_chart_source x) (h₂.mem_chart_source x) hxT hx₁C
    hx₂C s

/-- **The slice isomorphisms of sheaves of a normal coordinate for two models of the slice.** Let
`ν` be a normal coordinate of `C` for models `I₁` on `E₁` and `I₂` on `E₂` of the slice, with
`dim E₁ = dim E₂`, and write `Λ = k ⊗ o_F` and `i : C → T` for the inclusion. The charts
`IsNormalCoordinate.chartedSpace` of `C` that `ν` gives for `I₁` and for `I₂` have the same
manifold interior, so they give the same orientation sheaf of `C`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`). Through this equality,
the slice isomorphism `Hom(Λ, i^* (orientationSheaf k T I)) ≅ orientationSheaf k C I₂` for `I₂`
is that for `I₁`. -/
theorem sliceOrientationSheafIso_hom_comp_eqToHom (h₁ : IsNormalCoordinate I I₁ ν C)
    (h₂ : IsNormalCoordinate I I₂ ν C) (hE : finrank ℝ E₁ = finrank ℝ E₂) :
    (letI := h₂.chartedSpace; (h₂.sliceOrientationSheafIso k).hom) ≫
        eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₂ I₁
          (c₁ := h₂.chartedSpace) (c₂ := h₁.chartedSpace) hE.symm
          (h₂.interior_eq.trans h₁.interior_eq.symm)) =
      (letI := h₁.chartedSpace; (h₁.sliceOrientationSheafIso k).hom) := by
  let c₁ := h₁.chartedSpace
  let c₂ := h₂.chartedSpace
  refine orientationSheaf_hom_ext k C I₁ fun y ↦ ?_
  have hyT : (y : T) ∈ I.interior T := (h₁.mem_interior_iff _).1 y.property
  have hy₂ : (y : C) ∈ I₂.interior C := (h₂.mem_interior_iff _).2 hyT
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [stalkFunctor_map_sliceOrientationSheafIso_hom h₁ k y,
    stalkFunctor_map_sliceOrientationSheafIso_hom h₂ k ⟨(y : C), hy₂⟩,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom]
  exact (Module.Invertible.linearMapEquivOfEquivTensor_comp _ _ LinearMap.id _
    (fun t ↦ h₂.orientationSheafStalkEquiv_apply_eq_of_interior_eq k h₁
      (h₂.interior_eq.trans h₁.interior_eq.symm) y hyT hy₂ y.property t) _).symm

end IsNormalCoordinate

section AmbientInteriorEq

variable {E₀₁ : Type w} [NormedAddCommGroup E₀₁] [NormedSpace ℝ E₀₁] [FiniteDimensional ℝ E₀₁]
  {H₀₁ : Type*} [TopologicalSpace H₀₁] {J₁ : ModelWithCorners ℝ E₀₁ H₀₁}
  {E₀₂ : Type w} [NormedAddCommGroup E₀₂] [NormedSpace ℝ E₀₂] [FiniteDimensional ℝ E₀₂]
  {H₀₂ : Type*} [TopologicalSpace H₀₂] {J₂ : ModelWithCorners ℝ E₀₂ H₀₂}
  {T' : Type w} [TopologicalSpace T'] [T1Space T'] {ν' : T' → F} {C' : Set T'}

namespace IsNormalSliceChart

/-- One normal slice chart `e` of `(ν', C')`, for a charted structure `c₂` on `T'`, read also for
a charted structure `c₁` with the same manifold interior (`IsNormalSliceChart.of_interior_eq`):
the two product chart isomorphisms, followed by excision into `T'` and, for `c₁`, by the change of
degree `dim E₀₁ = dim E₀₂`, agree. -/
private theorem localHomologyProductChartIso_hom_comp_of_interior_eq_self
    [c₁ : ChartedSpace H₀₁ T'] [c₂ : ChartedSpace H₀₂ T']
    {e : OpenPartialHomeomorph T' (F × H₂)} (he : IsNormalSliceChart J₂ I₂ ν' C' e)
    (h : J₂.interior T' = J₁.interior T') (hE : finrank ℝ E₀₁ = finrank ℝ E₀₂) (x : C')
    (hx : (x : T') ∈ e.source) (hxT : (x : T') ∈ J₂.interior T') :
    ((he.of_interior_eq h).localHomologyProductChartIso k x hx (h ▸ hxT)).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (J₁.isOpenEmbedding_subtypeVal_interior T') ⟨x, h ▸ hxT⟩ (finrank ℝ E₀₁)).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({(x : T')} : Set T')) hE) =
      (he.localHomologyProductChartIso k x hx hxT).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (J₂.isOpenEmbedding_subtypeVal_interior T') ⟨x, hxT⟩ (finrank ℝ E₀₂)).hom := by
  have : Nonempty C' := ⟨x⟩
  have he' := he.of_interior_eq h
  have hxT' : (x : T') ∈ J₁.interior T' := h ▸ hxT
  -- the source `U` of the product chart for `c₁` lies in that for `c₂`
  have hUs : he'.productChart.source ⊆ he.productChart.source := fun p hp ↦ by
    rw [mem_productChart_source_iff] at hp ⊢
    rwa [h]
  have hxU := he'.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT'⟩
  rw [← cancel_epi ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), hxU⟩
      (finrank ℝ E₀₁)).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C')))
        (he'.finrank_eq_add hx))),
    Category.assoc, reassoc_of%
      (he'.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom k x hx
        hxT'),
    Category.assoc,
    ← eqToHom_trans (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C')))
      hE) (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C')))
      (he.finrank_eq_add hx)), Category.assoc,
    eqToHom_naturality_assoc (fun d ↦ (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), hxU⟩ d).hom) hE,
    reassoc_of%
      (he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom_of_le k x hx
        hxT he'.productChart.open_source hxU hUs),
    localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal,
    localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal, localHomologyMap_comp,
    localHomologyMap_comp_assoc]
  -- both sides are the map of local homology of the product chart `U → T'`
  have hg : (ContinuousMap.subtypeVal (J₁.interior T')).comp he'.productChartInterior =
      (ContinuousMap.subtypeVal (J₂.interior T')).comp
        (he.productChartInterior.comp (ContinuousMap.inclusion hUs)) := by
    ext p
    simp
  rw [localHomologyMap_congr _ hg]
  exact eqToHom_naturality (fun d ↦ localHomologyMap (ModuleCat.of k k) _ _ d) hE

/-- **The product chart isomorphism for two charted structures on the ambient space.** Let `T'`
be charted in two ways, `c₁` on `H₀₁` for a model `J₁` on `E₀₁` and `c₂` on `H₀₂` for a model `J₂`
on `E₀₂`, with the same manifold interior and `dim E₀₁ = dim E₀₂`. Let `e₁` be a normal slice
chart of `(ν', C')` for `J₁` and a model `I₁` on `E₁` of the slice, and `e₂` one for `J₂` and a
model `I₂` on `E₂`. At a point `x` of `C'` in both sources and in the manifold interior of `T'`,
the product chart isomorphism of `e₁` followed by excision into `T'` and the change of degree
`dim E₀₁ = dim E₀₂` is the change of degree `dim F + dim E₁ = dim F + dim E₂` followed by the
product chart isomorphism of `e₂` and excision into `T'`. -/
theorem localHomologyProductChartIso_hom_comp_eqToHom_of_interior_eq
    [c₁ : ChartedSpace H₀₁ T'] [c₂ : ChartedSpace H₀₂ T']
    {e₁ : OpenPartialHomeomorph T' (F × H₁)} (he₁ : IsNormalSliceChart J₁ I₁ ν' C' e₁)
    {e₂ : OpenPartialHomeomorph T' (F × H₂)} (he₂ : IsNormalSliceChart J₂ I₂ ν' C' e₂)
    (h : J₁.interior T' = J₂.interior T') (hE : finrank ℝ E₀₁ = finrank ℝ E₀₂) (x : C')
    (hx₁ : (x : T') ∈ e₁.source) (hx₂ : (x : T') ∈ e₂.source)
    (hxT : (x : T') ∈ J₁.interior T') :
    (he₁.localHomologyProductChartIso k x hx₁ hxT).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (J₁.isOpenEmbedding_subtypeVal_interior T') ⟨x, hxT⟩ (finrank ℝ E₀₁)).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({(x : T')} : Set T')) hE) =
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C')))
          (((he₁.finrank_eq_add hx₁).symm.trans hE).trans (he₂.finrank_eq_add hx₂))) ≫
        (he₂.localHomologyProductChartIso k x hx₂ (h ▸ hxT)).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (J₂.isOpenEmbedding_subtypeVal_interior T') ⟨x, h ▸ hxT⟩ (finrank ℝ E₀₂)).hom := by
  rw [← he₁.eqToHom_comp_localHomologyProductChartIso_hom k (he₂.of_interior_eq h.symm) x hx₁
      hx₂ hxT, Category.assoc,
    he₂.localHomologyProductChartIso_hom_comp_of_interior_eq_self k h.symm hE x hx₂ (h ▸ hxT)]

/-- **The stalk isomorphisms of normal slice charts for two charted structures on the ambient
space.** Let `T'` be charted in two ways, `c₁` for a model `J₁` on `E₀₁` and `c₂` for a model `J₂`
on `E₀₂`, with the same manifold interior and `dim E₀₁ = dim E₀₂`, and let `C'` be charted on `H₁`
and on `H₂` with the same manifold interior. Let `e₁` be a normal slice chart of `(ν', C')` for
`J₁` and a model `I₁` on `E₁` of the slice, and `e₂` one for `J₂` and a model `I₂` on `E₂`. At a
point `x` of `C'` in both sources, in the manifold interior of `T'` and in that of `C'` for both
charted structures, the stalk isomorphism of `e₂`, applied to the image of `s` under the
identification of the stalks of the two orientation sheaves of `T'`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`), is the image of that of
`e₁` under the identification, on the second factor, of the stalks of the two orientation sheaves
of `C'` (with `dim E₁ = dim E₂` from `IsNormalSliceChart.finrank_eq_add`). -/
theorem orientationSheafStalkEquiv_eqToHom_apply_of_interior_eq [T2Space T']
    [c₁ : ChartedSpace H₀₁ T'] [c₂ : ChartedSpace H₀₂ T']
    {e₁ : OpenPartialHomeomorph T' (F × H₁)} (he₁ : IsNormalSliceChart J₁ I₁ ν' C' e₁)
    {e₂ : OpenPartialHomeomorph T' (F × H₂)} (he₂ : IsNormalSliceChart J₂ I₂ ν' C' e₂)
    [d₁ : ChartedSpace H₁ C'] [d₂ : ChartedSpace H₂ C']
    (h : J₁.interior T' = J₂.interior T') (hE : finrank ℝ E₀₁ = finrank ℝ E₀₂)
    (hC : I₁.interior C' = I₂.interior C') (x : C')
    (hx₁ : (x : T') ∈ e₁.source) (hx₂ : (x : T') ∈ e₂.source) (hxT : (x : T') ∈ J₁.interior T')
    (hx₁C : x ∈ I₁.interior C') (hx₂C : x ∈ I₂.interior C')
    (s : (orientationSheaf k T' J₁).presheaf.stalk (x : T')) :
    he₂.orientationSheafStalkEquiv k x hx₂ (h ▸ hxT) hx₂C
        ((eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of T') ↦
          G.presheaf.stalk (x : T'))
            (orientationSheaf_eq_of_finrank_eq_of_interior_eq k J₁ J₂ hE h))).hom s) =
      (eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of C') ↦
        G.presheaf.stalk x) (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂
          (Nat.add_left_cancel
            (((he₁.finrank_eq_add hx₁).symm.trans hE).trans (he₂.finrank_eq_add hx₂)))
          hC))).hom.lTensor _
        (he₁.orientationSheafStalkEquiv k x hx₁ hxT hx₁C s) := by
  have hq := ((he₁.finrank_eq_add hx₁).symm.trans hE).trans (he₂.finrank_eq_add hx₂)
  have hE' := Nat.add_left_cancel hq
  have hxT₂ : (x : T') ∈ J₂.interior T' := h ▸ hxT
  have hinj := (orientationLineCrossStalkEquiv k F I₂ ⟨x, hx₂C⟩).injective
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_orientationLineCrossStalkEquiv] at hinj
  refine hinj ?_
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (LinearMap.lTensor _ _), ← LinearMap.lTensor_comp,
    ← ModuleCat.hom_comp,
    eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE' hC (x : C')
      hx₁C hx₂C, ModuleCat.hom_comp, LinearMap.lTensor_comp, LinearMap.comp_apply,
    orientationLineCross_lTensor_eqToHom k F (x : C') hE',
    he₁.orientationLineCross_map_orientationSheafStalkEquiv k x hx₁ hxT hx₁C s,
    he₂.orientationLineCross_map_orientationSheafStalkEquiv k x hx₂ hxT₂ hx₂C]
  -- after excision into `T'`, both sides are the stalk read in local homology of `T'`
  have key : eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of T') ↦
          G.presheaf.stalk (x : T'))
            (orientationSheaf_eq_of_finrank_eq_of_interior_eq k J₁ J₂ hE h)) ≫
        (orientationSheafInteriorStalkIso k T' J₂ ⟨x, hxT₂⟩).hom ≫
        (he₂.localHomologyProductChartIso k x hx₂ hxT₂).inv =
      (orientationSheafInteriorStalkIso k T' J₁ ⟨x, hxT⟩).hom ≫
        (he₁.localHomologyProductChartIso k x hx₁ hxT).inv ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C')))
          hq) := by
    rw [← cancel_mono ((he₂.localHomologyProductChartIso k x hx₂ hxT₂).hom ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        (J₂.isOpenEmbedding_subtypeVal_interior T') ⟨x, hxT₂⟩ (finrank ℝ E₀₂)).hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← he₁.localHomologyProductChartIso_hom_comp_eqToHom_of_interior_eq k he₂ h hE x hx₁ hx₂
      hxT, Iso.inv_hom_id_assoc, localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal,
      localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal]
    have h1 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k J₁ J₂ hE h
      (x : T') hxT hxT₂
    rw [orientationSheafStalkIsoOfMemInterior_hom, orientationSheafStalkIsoOfMemInterior_hom]
      at h1
    simpa only [Category.assoc] using h1
  exact (ConcreteCategory.congr_hom key s).trans (by simp only [ConcreteCategory.comp_apply])

end IsNormalSliceChart

namespace IsNormalCoordinate

/-- **The stalk isomorphisms of a normal coordinate for two charted structures on the ambient
space.** Let `T'` be charted in two ways, `c₁` for a model `J₁` on `E₀₁` and `c₂` for a model `J₂`
on `E₀₂`, with the same manifold interior and `dim E₀₁ = dim E₀₂`, let `C'` be charted on `H₁` and
on `H₂` with the same manifold interior, and let `ν'` be a normal coordinate of `C'` for `J₁` and
a model `I₁` on `E₁` of the slice, and also for `J₂` and a model `I₂` on `E₂`. At a point `x` of
`C'` in the manifold interior of `T'` and in that of `C'` for both charted structures, the stalk
isomorphism of `ν'` for `(J₂, I₂)`, applied to the image of `s` under the identification of the
stalks of the two orientation sheaves of `T'`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`), is the image of that for
`(J₁, I₁)` under the identification, on the second factor, of the stalks of the two orientation
sheaves of `C'` (with `dim E₁ = dim E₂` from `IsNormalSliceChart.finrank_eq_add`). -/
theorem orientationSheafStalkEquiv_eqToHom_apply_of_interior_eq [T2Space T']
    [c₁ : ChartedSpace H₀₁ T'] [c₂ : ChartedSpace H₀₂ T'] (h₁ : IsNormalCoordinate J₁ I₁ ν' C')
    (h₂ : IsNormalCoordinate J₂ I₂ ν' C') [d₁ : ChartedSpace H₁ C'] [d₂ : ChartedSpace H₂ C']
    (h : J₁.interior T' = J₂.interior T') (hE : finrank ℝ E₀₁ = finrank ℝ E₀₂)
    (hC : I₁.interior C' = I₂.interior C') (x : C') (hxT : (x : T') ∈ J₁.interior T')
    (hx₁C : x ∈ I₁.interior C') (hx₂C : x ∈ I₂.interior C')
    (s : (orientationSheaf k T' J₁).presheaf.stalk (x : T')) :
    h₂.orientationSheafStalkEquiv k x (h ▸ hxT) hx₂C
        ((eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of T') ↦
          G.presheaf.stalk (x : T'))
            (orientationSheaf_eq_of_finrank_eq_of_interior_eq k J₁ J₂ hE h))).hom s) =
      (eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of C') ↦
        G.presheaf.stalk x) (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂
          (Nat.add_left_cancel
            ((((h₁.isNormalSliceChart_chart x).finrank_eq_add (h₁.mem_chart_source x)).symm.trans
              hE).trans
              ((h₂.isNormalSliceChart_chart x).finrank_eq_add (h₂.mem_chart_source x))))
          hC))).hom.lTensor _
        (h₁.orientationSheafStalkEquiv k x hxT hx₁C s) := by
  rw [h₂.orientationSheafStalkEquiv_eq k (h₂.isNormalSliceChart_chart x) x (h₂.mem_chart_source x)
      (h ▸ hxT) hx₂C,
    h₁.orientationSheafStalkEquiv_eq k (h₁.isNormalSliceChart_chart x) x (h₁.mem_chart_source x)
      hxT hx₁C]
  exact (h₁.isNormalSliceChart_chart x).orientationSheafStalkEquiv_eqToHom_apply_of_interior_eq k
    (h₂.isNormalSliceChart_chart x) h hE hC x (h₁.mem_chart_source x) (h₂.mem_chart_source x) hxT
    hx₁C hx₂C s

/-- **The slice isomorphisms of sheaves of a normal coordinate for two charted structures on the
ambient space.** Let `T'` be charted in two ways, `c₁` for a model `J₁` on `E₀₁` and `c₂` for a
model `J₂` on `E₀₂`, with the same manifold interior and `dim E₀₁ = dim E₀₂`, and let `ν'` be a
normal coordinate of `C'` for `J₁` and a model `I₁` on `E₁` of the slice, and also for `J₂` and a
model `I₂` on `E₂`, with `dim E₁ = dim E₂`. Write `Λ = k ⊗ o_F` and `i : C' → T'` for the
inclusion. The two orientation sheaves of `T'` are equal, and so are those of `C'` for the charts
`IsNormalCoordinate.chartedSpace` that `ν'` gives for `(J₁, I₁)` and for `(J₂, I₂)`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`). Through these
equalities, the slice isomorphism
`Hom(Λ, i^* (orientationSheaf k T' J₂)) ≅ orientationSheaf k C' I₂` for `(J₂, I₂)`, preceded by
the twist by `Λ` of the pullback of the first equality and followed by the second, is that for
`(J₁, I₁)`. -/
theorem sliceOrientationSheafIso_hom_comp_eqToHom_of_interior_eq [T2Space T']
    [c₁ : ChartedSpace H₀₁ T'] [c₂ : ChartedSpace H₀₂ T'] (h₁ : IsNormalCoordinate J₁ I₁ ν' C')
    (h₂ : IsNormalCoordinate J₂ I₂ ν' C') (h : J₁.interior T' = J₂.interior T')
    (hE₀ : finrank ℝ E₀₁ = finrank ℝ E₀₂) (hE : finrank ℝ E₁ = finrank ℝ E₂) :
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).map
          (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k J₁ J₂ hE₀ h))) ≫
      (letI := h₂.chartedSpace; (h₂.sliceOrientationSheafIso k).hom) ≫
        eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₂ I₁
          (c₁ := h₂.chartedSpace) (c₂ := h₁.chartedSpace) hE.symm
          (h₂.interior_eq.trans ((congrArg (Subtype.val ⁻¹' ·) h).symm.trans
            h₁.interior_eq.symm))) =
      (letI := h₁.chartedSpace; (h₁.sliceOrientationSheafIso k).hom) := by
  let d₁ := h₁.chartedSpace
  let d₂ := h₂.chartedSpace
  have hC : I₁.interior C' = I₂.interior C' :=
    h₁.interior_eq.trans ((congrArg (Subtype.val ⁻¹' ·) h).trans h₂.interior_eq.symm)
  -- on stalks, the twist of the pullback of an equality of sheaves on `T'` is the identification
  -- of the stalks at the image point
  have hpull : ∀ {G₁ G₂ : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of T')} (hG : G₁ = G₂) (y : C')
      (s : ↑(TopCat.Presheaf.stalk (X := TopCat.of C')
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj G₁)).obj y)),
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          (X := TopCat.of C') y
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj G₂).presheaf).hom
          ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C') y).map
            ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal C'))).map (eqToHom hG))).hom s) ≫
          (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C')) G₂ y).inv =
        ((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          (X := TopCat.of C') y
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj G₁).presheaf).hom s ≫
          (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C')) G₁ y).inv) ≫
          eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of T') ↦
            G.presheaf.stalk (y : T')) hG) := by
    rintro G₁ _ rfl y s
    simp only [eqToHom_refl, ObjectProperty.FullSubcategory.id_hom,
      CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply]
    exact (Category.comp_id _).symm
  refine orientationSheaf_hom_ext k C' I₁ fun y ↦ ?_
  have hyT : (y : T') ∈ J₁.interior T' := (h₁.mem_interior_iff _).1 y.property
  have hy₂ : (y : C') ∈ I₂.interior C' := (h₂.mem_interior_iff _).2 (h ▸ hyT)
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [stalkFunctor_map_sliceOrientationSheafIso_hom h₁ k y,
    stalkFunctor_map_sliceOrientationSheafIso_hom h₂ k ⟨(y : C'), hy₂⟩,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, hpull]
  refine (congrArg _ (Module.Invertible.linearMapEquivOfEquivTensor_comp _ _ _ _
    (h₁.orientationSheafStalkEquiv_eqToHom_apply_of_interior_eq k h₂ h hE₀ hC y hyT y.property
      hy₂) _)).trans ?_
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans, eqToHom_refl, ModuleCat.hom_id,
    LinearMap.id_apply]
  -- the map `f` that `linearMapEquivOfEquivTensor_comp` took is written with the field `hom'`
  -- of `ModuleCat.Hom`, which `ModuleCat.Hom.hom` projects to
  rfl

end IsNormalCoordinate

end AmbientInteriorEq

end SymplecticGeometry

end
