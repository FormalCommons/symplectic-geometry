/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.KSheaf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
import SymplecticGeometry.CategoryTheory.Preadditive.ZSMul

/-!
# The cross product with the orientation line on `𝓗⁰` of relative cones at boundary points

Let `M` be a Hausdorff space charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f`
on a real normed space `E` of dimension `q + 1`, and `N = ∂M` its boundary for the half-space model
`f.halfSpaceModelWithCorners hf`. Let `F` be a finite-dimensional real normed space with
orientation line `L = k ⊗ o_F`. This file proves that at each point `x ∈ N` the component at `{x}`
of the cross product with the orientation line on `𝓗⁰` of relative cones,
`SymplecticGeometry.relativeConeOrientationLineCross k F N (q + 1)`, is an isomorphism.

The proof reads the square of
`SymplecticGeometry.relativeConeOrientationLineCross_comp_relativeConeHomologyZeroδ_app` at `{x}`.
Every map in it other than the one in question is an isomorphism:

* the connecting morphisms of the cones of `N ⊆ M` at `{x}` and of `univ ×ˢ N ⊆ F × M` at
  `{(0, x)}`, by `SymplecticGeometry.isIso_relativeConeHomologyZeroδ_app_singleton`: the local
  homology of a manifold with boundary at a boundary point vanishes. The charts of `M` and the
  product charts of `F × M` (`ContinuousLinearMap.prodHalfSpaceChartedSpace`) are read in
  Euclidean half-spaces through `ContinuousLinearMap.euclideanHalfSpaceChartedSpace`, which keeps
  the boundaries (`ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace`,
  `ContinuousLinearMap.boundary_prodHalfSpaceChartedSpace`);
* the cross product with the orientation line on local homology along `K ↦ N ∩ K`, whose support
  at `{x}` is a point
  (`SymplecticGeometry.isIso_orientationLineCrossKPresheafHomOf_app_of_eq_singleton`);
* the map that the homeomorphism `F × N → univ ×ˢ N` induces on local homology
  (`SymplecticGeometry.isIso_localHomologyMap_prodSubtypeToSubtypeProd`, after
  `SymplecticGeometry.relativeConeSupportOf_coeOrderHom_map_zeroSectionProd`);
* the multiplication by the sign `(-1)^(dim F)` (`CategoryTheory.IsIso.zsmul_of_isUnit`).

## Main results

* `SymplecticGeometry.isIso_relativeConeOrientationLineCross_app_singleton_of_mem_boundary`: the
  component at `{x}`, for `x ∈ ∂M`, is an isomorphism.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the relative cross
  product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Lemma A.6.4, for the relative
  cone.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Set Module TopologicalSpace Topology
open scoped TensorProduct

universe w

namespace SymplecticGeometry

open TauCeti
open TopCat (zeroSectionProd)

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- **The cross product with the orientation line on `𝓗⁰` of relative cones is an isomorphism at
boundary points.** Let `M` be a Hausdorff space charted on the half-space `{x | 0 ≤ f x}` of a
nonzero functional `f` on a real normed space of dimension `q + 1`, and `N` its boundary for the
half-space model `f.halfSpaceModelWithCorners hf`. For `x ∈ N`, the component at `{x}` of
`SymplecticGeometry.relativeConeOrientationLineCross k F N (q + 1)` is an isomorphism. -/
theorem isIso_relativeConeOrientationLineCross_app_singleton_of_mem_boundary {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : f ≠ 0) {q : ℕ}
    (hE : finrank ℝ E = q + 1) {M : Type w} [TopologicalSpace M] [T2Space M]
    [ChartedSpace {x : E | 0 ≤ f x} M] {x : M}
    (hx : x ∈ (f.halfSpaceModelWithCorners hf).boundary M) :
    IsIso ((relativeConeOrientationLineCross k F ((f.halfSpaceModelWithCorners hf).boundary M)
      (q + 1)).app (op {x})) := by
  set N := (f.halfSpaceModelWithCorners hf).boundary M
  have hδ : IsIso ((relativeConeHomologyZeroδ (ModuleCat.of k k) N
      (Compacts.coeOrderHom (TopCat.of M)) q).app (op {x})) := by
    let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hE M
    refine isIso_relativeConeHomologyZeroδ_app_singleton N _ ?_
    rwa [ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf hE M]
  have hf' : f ∘L ContinuousLinearMap.snd ℝ F E ≠ 0 :=
    ContinuousLinearMap.comp_snd_ne_zero F hf
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have hFE : finrank ℝ (F × E) = (finrank ℝ F + q) + 1 := by
    rw [Module.finrank_prod, hE, add_assoc]
  have hδ' : IsIso ((relativeConeHomologyZeroδ (ModuleCat.of k k) (univ ×ˢ N)
      (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + q)).app
      (op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous {x}))) := by
    let := ContinuousLinearMap.prodHalfSpaceChartedSpace F f M
    let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf' hFE (F × M)
    rw [Compacts.map_singleton]
    refine isIso_relativeConeHomologyZeroδ_app_singleton _ _ ?_
    rw [ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf' hFE,
      ContinuousLinearMap.boundary_prodHalfSpaceChartedSpace F M hf]
    exact ⟨mem_univ _, hx⟩
  have hC := isIso_orientationLineCrossKPresheafHomOf_app_of_eq_singleton k F N q
    (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M))) {x}
    (relativeConeSupportOf_coeOrderHom_singleton_of_mem hx)
  have hD : IsIso ((ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
      (localHomologyMap (ModuleCat.of k k) (prodSubtypeToSubtypeProd N)
        (preimage_relativeConeSupportOf_coeOrderHom_map_zeroSectionProd_subset (F := F) N
          (op ({x} : Compacts (TopCat.of M))).unop)
        (finrank ℝ F + q))) := by
    -- the support of the cone of `univ ×ˢ N` at `z({x})` is that along `K ↦ {0} ×ˢ K` at `{x}`
    -- only up to a proved equality, which `rw` cannot use under the inclusion that mentions it
    suffices ∀ {T : Set (univ ×ˢ N)}
        (h : prodSubtypeToSubtypeProd (X := F) N ⁻¹' T ⊆
          prodSupportOf {(0 : F)} (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)))
            {x}),
        T = relativeConeSupportOf (univ ×ˢ N)
          (prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M))) {x} →
        IsIso ((ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          (localHomologyMap (ModuleCat.of k k) _ h (finrank ℝ F + q))) from
      this _ (relativeConeSupportOf_coeOrderHom_map_zeroSectionProd N F {x})
    rintro _ _ rfl
    have := isIso_localHomologyMap_prodSubtypeToSubtypeProd (X := F) (T := {(0 : F)}) N
      (Compacts.coeOrderHom (TopCat.of M)) (ModuleCat.of k k) {x} (finrank ℝ F + q)
    infer_instance
  -- The square at `{x}`, with the map `b` after the component and the map `c` on its other side,
  -- both isomorphisms.
  have H : ∃ (Y : ModuleCat.{w} k) (b : _ ⟶ Y)
      (c : _ ⟶ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).obj Y), IsIso b ∧ IsIso c ∧
      (relativeConeOrientationLineCross k F N (q + 1)).app (op {x}) ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map b =
        ((-1 : ℤ) ^ finrank ℝ F) • c :=
    ⟨_, _, _, ?hb, IsIso.comp_isIso' hδ (IsIso.comp_isIso' hC hD),
      relativeConeOrientationLineCross_comp_relativeConeHomologyZeroδ_app k F N q (op {x})⟩
  case hb =>
    refine IsIso.comp_isIso' ?_ hδ'
    rw [eqToHom_app]
    exact (HomologicalComplex.homologyFunctor _ _ 0).map_isIso _
  obtain ⟨Y, b, c, hb, hc, hsq⟩ := H
  have := IsIso.zsmul_of_isUnit ((isUnit_neg_one (α := ℤ)).pow (finrank ℝ F)) c
  rw [← hsq] at this
  exact IsIso.of_isIso_comp_right _ ((ihom _).map b)

end SymplecticGeometry
