/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Cross.Basic
public import SymplecticGeometry.LinearAlgebra.TensorProduct.Invertible

/-!
# The carried cross product and its boundary companion on stalks

Let `e` be a normal slice chart of the slice `C ⊆ T` cut out by a normal coordinate `ν : T → F`, and
let `y ∈ K` be a point of the manifold interior of `C`; it lies in the source of `e`, since
`(0, y) ∈ closedBall 0 r ×ˢ K`. Take a germ `s` of the
orientation sheaf of `T` at `y` that the normal factor
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` sends to `u ⊗ N`, with
`u ∈ k ⊗ o_F` and `N` a germ of the orientation sheaf of `C` at `y`. If a class `α` of
`H_q(C, (C ∖ K) ∪ ∂C; k)` restricts at `y` to the class of `N`, then the class of `s` is the
restriction to `y` of the carried cross product
`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross` of `u` and `α`
(`IsNormalSliceChart.orientationSheafStalkIsoOfMemInterior_eq_productChartWithBoundaryCross`).
The proof reads both sides through `localHomologyProductChartIso`: the left one by
`SymplecticGeometry.IsNormalSliceChart.orientationLineCross_map_orientationSheafStalkEquiv`, after
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_eq` has replaced the normal factor
by the stalk isomorphism of `e`, and the right one by
`productChartWithBoundaryCross_comp_ofSubsetMap_id_eq_localHomologyProductChartIso`.

The section form follows: with `Λ = k ⊗ o_F`, a linear map `t : Λ → (orientationSheaf k T I)(U)`
has, at such a point `y` in `U`, a slice image, the germ of the orientation sheaf of `C` at `y`
that `Module.Invertible.linearMapEquivOfEquivTensor` attaches to `t` followed by the germ at `y`,
through the normal factor. If `α` restricts at `y` to the class of the slice image, then for
`u ∈ Λ` the class of the germ of `t u` at `y` is the restriction to `y` of the carried cross
product of `u` and `α`
(`IsNormalSliceChart.orientationSheafStalkIsoOfMemInterior_germ_eq_productChartWithBoundaryCross`).

For the boundary companion, let `T` and the slice `C` be charted on
half-spaces, let `e` be a normal slice chart of `C`, and let `hb` say that the restriction of `ν`
to `∂T` is a normal coordinate of the boundary slice `S = {x : ∂T | ↑x ∈ C}`, which
`φ = SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph` identifies with `∂C`.

`Slice/Boundary/Cross/Basic.lean` reads the boundary companion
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
with the orientation line on stalks, which is injective
(`SymplecticGeometry.orientationLineCrossStalkEquiv`), and compares both sides there through
`SymplecticGeometry.IsNormalSliceChart.orientationLineCross_map_orientationSheafStalkEquiv` and
`productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id_eq_localHomologyProductChartIso`; the
map `id × φ⁻¹` is moved across the cross product by
`SymplecticGeometry.localHomologyMap_comp_orientationLineCross`, where it cancels `φ`.

## Main results

* `orientationSheafStalkIsoOfMemInterior_eq_productChartWithBoundaryCross` (in the namespace
  `SymplecticGeometry.IsNormalSliceChart`): at a point of the slice in the manifold interior, a
  germ whose normal factor is `u ⊗ N` is the carried cross product of `u` and a class restricting
  to `N`.
* `orientationSheafStalkIsoOfMemInterior_germ_eq_productChartWithBoundaryCross` (in the namespace
  `SymplecticGeometry.IsNormalSliceChart`): the section form, in which the germ of a section is the
  carried cross product of its slice image.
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

section Centre

variable (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace H T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (h : IsNormalCoordinate I I' ν C) (he : IsNormalSliceChart I I' ν C e) [Nonempty C]

/-- **A germ is the carried cross product of its slice factor, at a point of the slice.** In the
setting of `productChartWithBoundaryCross`, in the degrees `dim F`, `dim E'` and `dim E`, let
`y ∈ K` be a point of the manifold interior of the slice; it lies in the source of `e`, since
`(0, y) ∈ closedBall 0 r ×ˢ K`. Let `s` be a germ
of the orientation sheaf of `T` at `y` and `N` a germ of the orientation sheaf of `C` at `y`
such that the normal factor `IsNormalCoordinate.orientationSheafStalkEquiv` at `y` sends `s` to
`u ⊗ N`, for some `u ∈ k ⊗ o_F`. If the class `α ∈ H_(dim E')(C, (C ∖ K) ∪ ∂C; k)` restricts at
`y` to the class of `N`, then the class of `s` in `H_(dim E)(T, T ∖ {y}; k)`, given by
`orientationSheafStalkIsoOfMemInterior` (the point `y` is `Ψ (0, y)` in the product chart, by
`productChartWithBoundary_apply_zero`), is the restriction to `y` of the image of `u ⊗ α` under
`productChartWithBoundaryCross`, with `u` read as a class at the origin of `F`
(`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`). -/
theorem orientationSheafStalkIsoOfMemInterior_eq_productChartWithBoundaryCross
    {r : ℝ} (hr : 0 ≤ r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    (u : k ⊗[ℤ] orientationModule F)
    (α : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of C) (Kᶜ ∪ I'.boundary C)).singularHomology
        (ModuleCat.of k k) (finrank ℝ E')))
    {y : C} (hyK : y ∈ K)
    (hyC : letI := h.chartedSpace; y ∈ I'.interior C)
    (s : (orientationSheaf k T I).presheaf.stalk (y : T))
    (N : letI := h.chartedSpace; (orientationSheaf k C I').presheaf.stalk y)
    (hs : letI := h.chartedSpace
      h.orientationSheafStalkEquiv k y ((h.mem_interior_iff y).1 hyC) hyC s = u ⊗ₜ N)
    (hα : letI := h.chartedSpace
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of C))
          (subset_compl_singleton_iff.2
            (show y ∉ Kᶜ ∪ I'.boundary C from fun hy' ↦ ((mem_union _ _ _).1 hy').elim (· hyK)
              (disjoint_left.1 I'.disjoint_interior_boundary hyC))))
          (ModuleCat.of k k) (finrank ℝ E') α =
        (orientationSheafStalkIsoOfMemInterior k C I' ⟨y, hyC⟩).hom N) :
    letI := h.chartedSpace
    (orientationSheafStalkIsoOfMemInterior k T I ⟨y, (h.mem_interior_iff y).1 hyC⟩).hom s =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of T))
          (subset_compl_singleton_iff.2
            (coe_notMem_compl_image_productChartWithBoundary_union_boundary h he hDK
              (mem_closedBall_self hr) hyK ((h.mem_interior_iff y).1 hyC))))
          (ModuleCat.of k k) (finrank ℝ E)
        (productChartWithBoundaryCross k h he hr hK hDK (finrank ℝ F) (finrank ℝ E')
          (finrank ℝ E)
          (he.finrank_eq_add
            (he.coe_mem_source_of_prod_subset hDK (mem_closedBall_self hr) hyK)).symm
          (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ α)) := by
  let := h.chartedSpace
  have hy := he.coe_mem_source_of_prod_subset hDK (mem_closedBall_self hr) hyK
  have hyT : (y : T) ∈ I.interior T := (h.mem_interior_iff y).1 hyC
  rw [h.orientationSheafStalkEquiv_eq k he y hy hyT hyC] at hs
  -- `s`, read through the product chart, is the cross product of `u` with `N`.
  have hcross := he.orientationLineCross_map_orientationSheafStalkEquiv k y hy hyT hyC s
  rw [hs, LinearMap.lTensor_tmul, orientationLineCross_tmul] at hcross
  refine Eq.trans ?_ ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
    (productChartWithBoundaryCross_comp_ofSubsetMap_id_eq_localHomologyProductChartIso k h he hr
      hK hDK hyK hyT) _).symm)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply]
  rw [← localHomologyLinearCross_def, hα, hcross, Iso.inv_hom_id_apply,
    orientationSheafStalkIsoOfMemInterior_hom, localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal,
    ConcreteCategory.comp_apply]

/-- **A section is the carried cross product of its slice image, at a point of the slice.** The
section form of `orientationSheafStalkIsoOfMemInterior_eq_productChartWithBoundaryCross`. Let
`Λ = k ⊗ o_F`, let `t : Λ → (orientationSheaf k T I)(U)` be a linear map, for an open `U` of `T`,
and let `u ∈ Λ`. Let `y ∈ K` be a point of the manifold interior of the slice that lies in `U`
(it lies in the source of `e`, since `(0, y) ∈ closedBall 0 r ×ˢ K`); the slice image of `t`
at `y` is the germ of the orientation sheaf of `C` that
`Module.Invertible.linearMapEquivOfEquivTensor`, through the normal factor
`IsNormalCoordinate.orientationSheafStalkEquiv` at `y`, attaches to `t` followed by the germ at
`y`. If the class `α ∈ H_(dim E')(C, (C ∖ K) ∪ ∂C; k)` restricts at `y` to the class of that germ,
then the germ of `t u` at `y`, read in `H_(dim E)(T, T ∖ {y}; k)` through
`orientationSheafStalkIsoOfMemInterior`, is the restriction to `y` of the image of `u ⊗ α` under
`productChartWithBoundaryCross`. -/
theorem orientationSheafStalkIsoOfMemInterior_germ_eq_productChartWithBoundaryCross
    {r : ℝ} (hr : 0 ≤ r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    {U : TopologicalSpace.Opens T}
    (t : ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⟶
      (orientationSheaf k T I).presheaf.obj (Opposite.op U))
    (u : k ⊗[ℤ] orientationModule F)
    (α : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of C) (Kᶜ ∪ I'.boundary C)).singularHomology
        (ModuleCat.of k k) (finrank ℝ E')))
    {y : C} (hyK : y ∈ K)
    (hyC : letI := h.chartedSpace; y ∈ I'.interior C) (hyU : (y : T) ∈ U)
    (hα : letI := h.chartedSpace
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of C))
          (subset_compl_singleton_iff.2
            (show y ∉ Kᶜ ∪ I'.boundary C from fun hy' ↦ ((mem_union _ _ _).1 hy').elim (· hyK)
              (disjoint_left.1 I'.disjoint_interior_boundary hyC))))
          (ModuleCat.of k k) (finrank ℝ E') α =
        (orientationSheafStalkIsoOfMemInterior k C I' ⟨y, hyC⟩).hom
          (Module.Invertible.linearMapEquivOfEquivTensor
            (h.orientationSheafStalkEquiv k y ((h.mem_interior_iff y).1 hyC) hyC)
            (t ≫ (orientationSheaf k T I).presheaf.germ U (y : T) hyU).hom)) :
    letI := h.chartedSpace
    (orientationSheafStalkIsoOfMemInterior k T I ⟨y, (h.mem_interior_iff y).1 hyC⟩).hom
        ((orientationSheaf k T I).presheaf.germ U (y : T) hyU (t u)) =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of T))
          (subset_compl_singleton_iff.2
            (coe_notMem_compl_image_productChartWithBoundary_union_boundary h he hDK
              (mem_closedBall_self hr) hyK ((h.mem_interior_iff y).1 hyC))))
          (ModuleCat.of k k) (finrank ℝ E)
        (productChartWithBoundaryCross k h he hr hK hDK (finrank ℝ F) (finrank ℝ E')
          (finrank ℝ E)
          (he.finrank_eq_add
            (he.coe_mem_source_of_prod_subset hDK (mem_closedBall_self hr) hyK)).symm
          (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ α)) := by
  let := h.chartedSpace
  have key := Module.Invertible.apply_linearMapEquivOfEquivTensor
    (h.orientationSheafStalkEquiv k y ((h.mem_interior_iff y).1 hyC) hyC)
    (t ≫ (orientationSheaf k T I).presheaf.germ U (y : T) hyU).hom u
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at key
  exact orientationSheafStalkIsoOfMemInterior_eq_productChartWithBoundaryCross k h he hr hK hDK u
    α hyK hyC _ _ key hα

end Centre

section HalfSpace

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
`a = dim (ker f')` and `dim (ker f) = b + a`, let `x` be a point of `S` with `φ x ∈ K`.
Let `u ∈ k ⊗ o_F`, let `γ ∈ H_a(∂C, ∂C ∖ K; k)` restrict at `φ x` to the image under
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
              (he.mem_boundaryChart_source_of_prod_subset h hDK (mem_closedBall_self hr) x
                hxK)).symm ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap
            (𝟙 (TopCat.of ((f.halfSpaceModelWithCorners hf).boundary T)))
            (subset_compl_singleton_iff.2
              (he.coe_notMem_compl_preimage_image_productChartWithBoundary_union_empty h
                (mem_closedBall_self hr) x hxK
                (he.coe_coe_mem_source_of_prod_subset h hDK (mem_closedBall_self hr) x hxK))))
            (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ))))
          (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ γ)) :
    letI := hb.chartedSpace
    hb.orientationSheafStalkEquiv k x (by simp [ModelWithCorners.interior_eq_univ])
        (by simp [ModelWithCorners.interior_eq_univ]) s = u ⊗ₜ t := by
  let := h.chartedSpace
  let := hb.chartedSpace
  have : Nonempty ((f.halfSpaceModelWithCorners hf).boundary T) := ⟨x⟩
  have : Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C} := ⟨x⟩
  have hxs : (x : (f.halfSpaceModelWithCorners hf).boundary T) ∈ he.boundaryChart.source :=
    he.mem_boundaryChart_source_of_prod_subset h hDK (mem_closedBall_self hr) x hxK
  have hxT : (x : (f.halfSpaceModelWithCorners hf).boundary T) ∈
      (modelWithCornersSelf ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ))).interior
        ((f.halfSpaceModelWithCorners hf).boundary T) := by
    simp [ModelWithCorners.interior_eq_univ]
  have hxC : x ∈ (modelWithCornersSelf ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).interior
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C} := by
    simp [ModelWithCorners.interior_eq_univ]
  rw [hb.orientationSheafStalkEquiv_eq k he.isNormalSliceChart_boundaryChart x hxs hxT hxC]
  -- Compare both sides after the cross product with the orientation line.
  refine (orientationLineCrossStalkEquiv k F _ ⟨x, hxC⟩).injective ?_
  rw [orientationLineCrossStalkEquiv_apply, orientationLineCrossStalkEquiv_apply,
    he.isNormalSliceChart_boundaryChart.orientationLineCross_map_orientationSheafStalkEquiv k x
    hxs hxT hxC s, LinearMap.lTensor_tmul, orientationLineCross_tmul,
    orientationSheafStalkIsoOfMemInterior_modelWithCornersSelf k ⟨x, hxC⟩,
    orientationSheafInteriorStalkIso_hom_modelWithCornersSelf k
    ⟨(x : (f.halfSpaceModelWithCorners hf).boundary T), hxT⟩, ConcreteCategory.comp_apply, hs,
    ConcreteCategory.congr_hom
    (productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id_eq_localHomologyProductChartIso k
      h he hr hK hDK x hxK)]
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

end HalfSpace

end IsNormalSliceChart

end SymplecticGeometry

end
