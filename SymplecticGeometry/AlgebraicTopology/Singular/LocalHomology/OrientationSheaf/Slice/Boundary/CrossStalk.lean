/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Cross

/-!
# The boundary companion of the carried cross product on stalks

Let `T` and the slice `C ⊆ T` cut out by a normal coordinate `ν : T → F` be charted on
half-spaces, let `e` be a normal slice chart of `C`, and let `hb` say that the restriction of `ν`
to `∂T` is a normal coordinate of the boundary slice `S = {x : ∂T | ↑x ∈ C}`, which
`φ = SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph` identifies with `∂C`.

`Slice/Boundary/Cross.lean` reads the boundary companion
`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCrossBoundary` of the carried cross
product in the local homology of `∂T` at a point `x` of `S`, through the isomorphism
`localHomologyProductChartIso` of the restricted chart
`SymplecticGeometry.IsNormalSliceChart.boundaryChart`. This file puts that reading in terms of
stalks of orientation sheaves. Take `u ∈ k ⊗ o_F`, a class `γ` of `H_a(∂C, ∂C ∖ K; k)` whose
restriction to `φ x` is the image under `φ` of the class of a germ `t` of the orientation sheaf of
`S` at `x`, and a germ `s` of the orientation sheaf of `∂T` at `x` whose class is the image of
`u ⊗ γ` (with `u` read as a class at the origin of `F`) under the companion followed by the
restriction to `x`. Then the normal factor of the boundary slice on stalks,
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` of `hb`, sends `s` to `u ⊗ t`
(`IsNormalSliceChart.orientationSheafStalkEquiv_eq_tmul_of_productChartWithBoundaryCrossBoundary`).
This is the form in which
`IsNormalCoordinate.orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap`
(`Slice/Boundary/LocalHomology.lean`) takes its input.

The proof replaces the normal factor of `hb` by the stalk isomorphism of the restricted chart
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_eq`), applies the cross product
with the orientation line, which is injective
(`SymplecticGeometry.bijective_orientationLineCross`), and compares both sides there through
`SymplecticGeometry.IsNormalSliceChart.orientationLineCross_map_orientationSheafStalkEquiv` and
`productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id_eq_localHomologyProductChartIso`; the
map `id × φ⁻¹` is moved across the cross product by
`SymplecticGeometry.localHomologyMap_comp_orientationLineCross`, where it cancels `φ`.

## Main results

* `orientationSheafStalkEquiv_eq_tmul_of_productChartWithBoundaryCrossBoundary` (in the namespace
  `SymplecticGeometry.IsNormalSliceChart`): the stalk form of the reading of the boundary
  companion at a point of the boundary slice.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  and Section 4.1, Remark 4.4.1 (the normal factor written first).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B: the cross product.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology Metric TauCeti Module Manifold
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalSliceChart

variable (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} {hf : f ≠ 0}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {f' : StrongDual ℝ E'} {hf' : f' ≠ 0}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × {x : E' | 0 ≤ f' x})}
  (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf') ν C)
  (he : IsNormalSliceChart (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf') ν
    C e) [Nonempty C]

/-- **The boundary companion of the carried cross product on stalks.** Let `T` and the slice `C`
be charted on half-spaces, let `hb` say that the restriction of `ν` to `∂T` is a normal coordinate
of the boundary slice `S = {x : ∂T | ↑x ∈ C}`, and let
`φ = IsNormalCoordinate.boundarySliceHomeomorph`. In the setting of
`productChartWithBoundaryCrossBoundary`, in the degrees `b = dim F`,
`a = dim (ker f')` and `dim (ker f) = b + a`, let `x` be a point of `S` in the source of `e` with
`φ x ∈ K`. Let `u ∈ k ⊗ o_F`, let `γ ∈ H_a(∂C, ∂C ∖ K; k)` restrict at `φ x` to the image under
`φ` of the class in `H_a(S, S ∖ {x}; k)` of a germ `t` of the orientation sheaf of `S` at `x`,
and let `s` be a germ of the orientation sheaf of `∂T` at `x` whose class in
`H_n(∂T, ∂T ∖ {x}; k)`, `n = dim (ker f)`, is the image of `u ⊗ γ`, with `u` read as a
class at the origin of `F` (`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`), under
`productChartWithBoundaryCrossBoundary` followed by the restriction to `x`. Then the normal factor
`IsNormalCoordinate.orientationSheafStalkEquiv` of `hb` at `x` sends `s` to `u ⊗ t`. -/
theorem orientationSheafStalkEquiv_eq_tmul_of_productChartWithBoundaryCrossBoundary
    (hb : IsNormalCoordinate 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    {r : ℝ} (hr : 0 ≤ r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hxK : letI := h.chartedSpace; (h.boundarySliceHomeomorph x : C) ∈ K)
    (hx : ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ e.source)
    (u : k ⊗[ℤ] orientationModule F)
    (γ : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of ((f'.halfSpaceModelWithCorners hf').boundary C))
        ((((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅)).singularHomology
          (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)))))
    (t : letI := hb.chartedSpace
      (orientationSheaf k {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).presheaf.stalk x)
    (hγ : letI := h.chartedSpace
      letI := hb.chartedSpace
      TopPair.singularHomologyMap (TopPair.ofSubsetMap
          (𝟙 (TopCat.of ((f'.halfSpaceModelWithCorners hf').boundary C)))
          (subset_compl_singleton_iff.2
            (show h.boundarySliceHomeomorph x ∉
                (((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅ from
              fun hx' ↦ hx'.elim (· hxK) id)))
          (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) γ =
        localHomologyMap (ModuleCat.of k k) h.boundarySliceHomeomorph.toContinuousMap
          (S := {x}) (T := {h.boundarySliceHomeomorph x})
          (fun _ hy ↦ h.boundarySliceHomeomorph.injective hy)
          (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)))
          ((orientationSheafStalkLocalHomologyIso k
            {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}
            (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) x).hom t))
    (s : (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
      𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.stalk
        (x : (f.halfSpaceModelWithCorners hf).boundary T))
    (hs : letI := h.chartedSpace
      haveI : Nonempty ((f.halfSpaceModelWithCorners hf).boundary T) := ⟨x⟩
      (orientationSheafStalkLocalHomologyIso k ((f.halfSpaceModelWithCorners hf).boundary T)
          (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ)) x).hom s =
        (productChartWithBoundaryCrossBoundary k h he hr hK hDK (finrank ℝ F)
            (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)))
            (finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))
            (he.isNormalSliceChart_boundaryChart.finrank_eq_add
              (x := (x : (f.halfSpaceModelWithCorners hf).boundary T))
              (by rwa [boundaryChart_source])).symm ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap
            (𝟙 (TopCat.of ((f.halfSpaceModelWithCorners hf).boundary T)))
            (subset_compl_singleton_iff.2
              (he.coe_notMem_compl_preimage_image_productChartWithBoundary_union_empty h
                (mem_closedBall_self hr) x hxK hx)))
            (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ))))
          (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ γ)) :
    letI := hb.chartedSpace
    hb.orientationSheafStalkEquiv k x (by simp [ModelWithCorners.interior_eq_univ])
        (by simp [ModelWithCorners.interior_eq_univ]) s = u ⊗ₜ t := by
  let := h.chartedSpace
  let := hb.chartedSpace
  have : Nonempty ((f.halfSpaceModelWithCorners hf).boundary T) := ⟨x⟩
  have : Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C} := ⟨x⟩
  have hxs : (x : (f.halfSpaceModelWithCorners hf).boundary T) ∈ he.boundaryChart.source := by
    rwa [boundaryChart_source]
  have hxT : (x : (f.halfSpaceModelWithCorners hf).boundary T) ∈
      (modelWithCornersSelf ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ))).interior
        ((f.halfSpaceModelWithCorners hf).boundary T) := by
    simp [ModelWithCorners.interior_eq_univ]
  have hxC : x ∈ (modelWithCornersSelf ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).interior
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C} := by
    simp [ModelWithCorners.interior_eq_univ]
  rw [hb.orientationSheafStalkEquiv_eq k he.isNormalSliceChart_boundaryChart x hxs hxT hxC]
  have hinj : Function.Injective fun z ↦ orientationLineCross k F x _
      ((orientationSheafStalkIsoOfMemInterior k _
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) ⟨x, hxC⟩).hom.hom.lTensor
          (k ⊗[ℤ] orientationModule F) z) :=
    -- `LinearEquiv.lTensor` of `Iso.toLinearEquiv` is `LinearMap.lTensor` of the forward map.
    (bijective_orientationLineCross k F x _).injective.comp
      (LinearEquiv.lTensor (k ⊗[ℤ] orientationModule F)
        (orientationSheafStalkIsoOfMemInterior k _ _ ⟨x, hxC⟩).toLinearEquiv).injective
  -- Compare both sides after the cross product with the orientation line.
  refine hinj ?_
  dsimp only
  rw [he.isNormalSliceChart_boundaryChart.orientationLineCross_map_orientationSheafStalkEquiv k x
    hxs hxT hxC s, LinearMap.lTensor_tmul, orientationLineCross_tmul]
  rw [orientationSheafStalkIsoOfMemInterior_modelWithCornersSelf k ⟨x, hxC⟩]
  have hint : (orientationSheafInteriorStalkIso k ((f.halfSpaceModelWithCorners hf).boundary T)
      𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      ⟨(x : (f.halfSpaceModelWithCorners hf).boundary T), hxT⟩).hom s =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        (ModelWithCorners.isOpenEmbedding_subtypeVal_interior
          (I := modelWithCornersSelf ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))
          ((f.halfSpaceModelWithCorners hf).boundary T))
        ⟨(x : (f.halfSpaceModelWithCorners hf).boundary T), hxT⟩
        (finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))).inv
        ((orientationSheafStalkLocalHomologyIso k ((f.halfSpaceModelWithCorners hf).boundary T)
          (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          (x : (f.halfSpaceModelWithCorners hf).boundary T)).hom s) := by
    rw [← orientationSheafStalkIsoOfMemInterior_modelWithCornersSelf k
        ⟨(x : (f.halfSpaceModelWithCorners hf).boundary T), hxT⟩,
      orientationSheafStalkIsoOfMemInterior_hom,
      ← localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal _
        (ModelWithCorners.isOpenEmbedding_subtypeVal_interior _ _),
      ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  rw [hint, hs, ConcreteCategory.congr_hom
    (productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id_eq_localHomologyProductChartIso k
      h he hr hK hDK x hxK hx)]
  simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply]
  rw [hγ]
  -- Move `id × φ⁻¹` across the cross product, where it meets `φ` on the second factor.
  have hj : h.boundarySliceHomeomorph.symm.toContinuousMap ⁻¹' {x} ⊆
      {h.boundarySliceHomeomorph x} := fun _ hy ↦ h.boundarySliceHomeomorph.symm_apply_eq.1 hy
  rw [← localHomologyLinearCross_def, ← orientationLineCross_tmul, ← orientationLineCross_tmul,
    ← LinearMap.comp_apply, localHomologyMap_comp_orientationLineCross k F _ hj,
    LinearMap.comp_apply, LinearMap.lTensor_tmul, ← ConcreteCategory.comp_apply]
  exact congrArg (fun c ↦ orientationLineCross k F x _ (u ⊗ₜ c)) (ConcreteCategory.congr_hom
    (localHomologyMap_comp_localHomologyMap_symm _ h.boundarySliceHomeomorph _ hj _) _ |>.trans
      (ModuleCat.id_apply _ _))

end IsNormalSliceChart

end SymplecticGeometry

end
