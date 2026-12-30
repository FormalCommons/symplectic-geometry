/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.TameBoundarySubset
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Boundary

/-!
# The cross product with the orientation line on `𝓗⁰` of relative cones as an isomorphism

Let `k` be a commutative ring, `F` a finite-dimensional real normed space with orientation line
`L = k ⊗ o_F`, and `z : M → F × M` the zero section. Let `M` be a Hausdorff space charted on the
half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a real normed space `E` of dimension
`q + 1`, and `N = ∂M` its boundary for the half-space model `f.halfSpaceModelWithCorners hf`.

The cohomology in degree `0` of the relative cone of `N ⊆ M` in degree `q + 1` is a K-sheaf on
`M` (`SymplecticGeometry.relativeConeHomologyZeroKSheaf`). The product `F × M` is charted on the
half-space of `f ∘L snd` (`ContinuousLinearMap.prodHalfSpaceChartedSpace`), with boundary
`univ ×ˢ N` (`ContinuousLinearMap.boundary_prodHalfSpaceChartedSpace`), so the cohomology in
degree `0` of the relative cone of `univ ×ˢ N ⊆ F × M` in degree `dim F + q + 1` is a K-sheaf on
`F × M` too (`SymplecticGeometry.prodBoundaryRelativeConeHomologyZeroKSheaf`).

The cross product with the orientation line `SymplecticGeometry.relativeConeOrientationLineCross`
goes from the first to the pullback along `z` of the second, composed with `ihom L`. Both are
K-sheaves, so it is an isomorphism as soon as it is one at every point
(`TopCat.KPresheaf.IsKSheaf.isIso_of_forall_isIso_app_singleton`): at points off `N` by
`SymplecticGeometry.isIso_relativeConeOrientationLineCross_app_singleton_of_notMem`, and at points
of `N` by `SymplecticGeometry.isIso_relativeConeOrientationLineCross_app_singleton_of_mem_boundary`.
This is the argument of `SymplecticGeometry.isIso_orientationLineCrossKPresheafHom_halfSpace` and
`SymplecticGeometry.orientationLineCrossRelBoundaryKSheafIso` for local homology, with relative
cones in its place.

A nonzero functional exists only on a space of positive dimension, so the hypothesis
`finrank ℝ E = q + 1` leaves out no case.

## Main definitions

* `SymplecticGeometry.prodBoundaryRelativeConeHomologyZeroKSheaf`: the K-sheaf of the cohomology
  in degree `0` of the relative cone of `univ ×ˢ ∂M ⊆ F × M`.
* `SymplecticGeometry.relativeConeOrientationLineCrossBoundaryKSheafIso`: the cross product with
  the orientation line on `𝓗⁰` of the relative cones of `∂M ⊆ M` as an isomorphism of K-sheaves
  on `M`.

## Main results

* `SymplecticGeometry.isIso_relativeConeOrientationLineCross_boundary`: the cross product with
  the orientation line on `𝓗⁰` of the relative cones of `∂M ⊆ M` is an isomorphism of
  K-presheaves.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the relative cross
  product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix A.1 (K-sheaves),
  Lemma A.5.3 and Lemma A.6.4, for the relative cone.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Set Module TopologicalSpace
open scoped TensorProduct Manifold

universe w

namespace SymplecticGeometry

open TauCeti
open TopCat (zeroSectionProd injective_zeroSectionProd)

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M] (hf : f ≠ 0) {q : ℕ}
  (hE : finrank ℝ E = q + 1)

/-- The K-sheaf on `F × M` of the cohomology in degree `0` of the relative cone of
`univ ×ˢ ∂M ⊆ F × M` in degree `dim F + q + 1`, for a Hausdorff space `M` charted on the
half-space `{x | 0 ≤ f x}`, `f ≠ 0`, of a space of dimension `q + 1`. It is a K-sheaf because this
is the presheaf of `SymplecticGeometry.relativeConeHomologyZeroKSheaf` for `F × M`, charted on
the half-space of `f ∘L snd` (`ContinuousLinearMap.prodHalfSpaceChartedSpace`), whose boundary
`univ ×ˢ ∂M` is a tame boundary subset. -/
@[expose] def prodBoundaryRelativeConeHomologyZeroKSheaf :
    TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of (F × M)) :=
  ⟨relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ (f.halfSpaceModelWithCorners hf).boundary M)
      (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + ((q + 1 : ℕ) : ℤ)) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0, by
    have hf' : f ∘L ContinuousLinearMap.snd ℝ F E ≠ 0 :=
      (ContinuousLinearMap.comp_snd_eq_zero_iff (M₁ := F)).not.2 hf
    have hFE : finrank ℝ (F × E) = (finrank ℝ F + q) + 1 := by
      rw [Module.finrank_prod, hE, add_assoc]
    let := ContinuousLinearMap.prodHalfSpaceChartedSpace F f M
    let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf' hFE (F × M)
    have hN := ContinuousLinearMap.boundary_prodHalfSpaceChartedSpace F M hf ▸
      isTameBoundarySubset_boundary_halfSpaceModelWithCorners (F × M) hf' hFE
    exact relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k) hN ▸
      (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).property⟩

@[simp]
theorem prodBoundaryRelativeConeHomologyZeroKSheaf_obj :
    (prodBoundaryRelativeConeHomologyZeroKSheaf k F M hf hE).obj =
      relativeConeKPresheafOf (ModuleCat.of k k)
          (univ ×ˢ (f.halfSpaceModelWithCorners hf).boundary M)
          (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + ((q + 1 : ℕ) : ℤ)) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 :=
  (rfl)

include hE in
/-- **The cross product with the orientation line on `𝓗⁰` of the relative cones of `∂M ⊆ M` is
an isomorphism of K-presheaves.** For a Hausdorff space `M` charted on the half-space
`{x | 0 ≤ f x}`, `f ≠ 0`, of a space of dimension `q + 1`, and `N` its boundary for the half-space
model `f.halfSpaceModelWithCorners hf`, the morphism
`SymplecticGeometry.relativeConeOrientationLineCross k F N (q + 1)` from `K ↦ H⁰` of the relative
cone of `N ⊆ M` to `K ↦ Hom_k(k ⊗ o_F, H⁰)` of the relative cone of `univ ×ˢ N ⊆ F × M` at `z(K)`
is an isomorphism. -/
theorem isIso_relativeConeOrientationLineCross_boundary :
    IsIso (relativeConeOrientationLineCross k F ((f.halfSpaceModelWithCorners hf).boundary M)
      (q + 1)) := by
  have := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hE M
  have hN := isTameBoundarySubset_boundary_halfSpaceModelWithCorners M hf hE
  refine TopCat.KPresheaf.IsKSheaf.isIso_of_forall_isIso_app_singleton
    (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k) hN ▸
      (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).property)
    (((prodBoundaryRelativeConeHomologyZeroKSheaf k F M hf hE).property.pullback
      (injective_zeroSectionProd F M)).comp _) _ fun x ↦ ?_
  by_cases hx : x ∈ (f.halfSpaceModelWithCorners hf).boundary M
  · exact isIso_relativeConeOrientationLineCross_app_singleton_of_mem_boundary k F hf hE hx
  · exact isIso_relativeConeOrientationLineCross_app_singleton_of_notMem k F _ _ hx

/-- `SymplecticGeometry.relativeConeOrientationLineCross` for `N = ∂M`, as an isomorphism of
K-sheaves on `M`: from the K-sheaf of `H⁰` of the relative cone of `∂M ⊆ M`
(`SymplecticGeometry.relativeConeHomologyZeroKSheaf`, for the charts of `M` read in
`EuclideanHalfSpace (q + 1)`) to the pullback along the zero section of the K-sheaf of `H⁰` of the
relative cone of `univ ×ˢ ∂M ⊆ F × M`
(`SymplecticGeometry.prodBoundaryRelativeConeHomologyZeroKSheaf`), composed with the internal hom
out of `L = k ⊗ o_F`. -/
def relativeConeOrientationLineCrossBoundaryKSheafIso :
    haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hE M
    relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
        (isTameBoundarySubset_boundary_halfSpaceModelWithCorners M hf hE) ≅
      (TopCat.KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
        ((TopCat.KSheaf.pullback (zeroSectionProd F M) (injective_zeroSectionProd F M)).obj
          (prodBoundaryRelativeConeHomologyZeroKSheaf k F M hf hE)) :=
  letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hE M
  ObjectProperty.isoMk _ (eqToIso (relativeConeHomologyZeroKSheaf_obj _ _) ≪≫
    @asIso _ _ _ _ (relativeConeOrientationLineCross k F _ (q + 1))
      (isIso_relativeConeOrientationLineCross_boundary k F M hf hE))

/-- The morphism of K-presheaves underlying
`relativeConeOrientationLineCrossBoundaryKSheafIso` is `relativeConeOrientationLineCross`, after
the identification of the source with `H⁰` of the cone. -/
theorem relativeConeOrientationLineCrossBoundaryKSheafIso_hom_hom :
    haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hE M
    (relativeConeOrientationLineCrossBoundaryKSheafIso k F M hf hE).hom.hom =
      eqToHom (relativeConeHomologyZeroKSheaf_obj _
          (isTameBoundarySubset_boundary_halfSpaceModelWithCorners M hf hE)) ≫
        relativeConeOrientationLineCross k F ((f.halfSpaceModelWithCorners hf).boundary M)
          (q + 1) :=
  (rfl)

end SymplecticGeometry
