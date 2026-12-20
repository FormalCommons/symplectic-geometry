/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DiskBoundarySphere
public import SymplecticGeometry.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ClosedBallCollar
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DiskClosedBall

/-!
# The disc-pair orientation of the sphere in the oriented stereographic chart

Let `S` be the unit sphere of `E = ℝⁿ⁺²`, oriented by
`TauCeti.diskBoundarySphereOrientation (n + 1)`, whose fundamental class is the boundary of the
disc generator. Let `o` be the standard orientation of `E`, `ω` that of `ℝⁿ⁺¹`, and
`φ = SymplecticGeometry.orientedStereographic o w` the oriented stereographic chart of `S` at a
point `w`. This file shows that the local orientation of `S` at `w` is `(-1) ^ n` times the one
that `ω` selects in `φ` (`TauCeti.coe_diskBoundarySphereOrientation_apply_eq_neg_one_pow_smul`).
It then states this in the form of the hypothesis `hφ` of Tau Ceti's
`TauCeti.localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul`: the translated chart
`x ↦ φ x - φ w` sends the local orientation of `S` at `w` to `(-1) ^ n` times the local
orientation of `ℝⁿ⁺¹` at `0` selected by `ω`
(`TauCeti.localHomologyMap_orientedStereographic_sub_diskBoundarySphereOrientation`).

The proof reads the orientation of `S` as a boundary orientation. By
`TauCeti.diskBoundarySphereOrientation_eq_comap_boundary`, it is Tau Ceti's homological boundary
orientation of the closed unit ball `B`, pulled back along the homeomorphism
`Metric.sphereHomeomorphComplRangeInclusionBall` of `S` with `∂B`. At a point `z` of `∂B`, the
boundary orientation is the local image of `∂[B, ∂B]`
(`TauCeti.HomologicalOrientation.coe_boundary_apply`). Near `∂B`, the relative fundamental class
`[B, ∂B]` is the image under the complement collar of the local cross product of the chart local
orientation with the depth direction
(`TauCeti.localHomologyRestriction_fundamentalClassRel_closedBall_eq_collarCrossDepthClass`), so
the boundary formula for the cross product
(`TauCeti.IsCollar.singularHomologyToLocalHomology_singularHomologyδ_of_eq_collarCrossDepthClass`)
makes the local image of `∂[B, ∂B]` equal to `(-1) ^ (n + 2)` times the chart local orientation,
carried to `∂B`. The pullback along the homeomorphism undoes that carrying. Finally Tau Ceti's
`OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart`, for the identity
of `ℝⁿ⁺¹`, turns the chart local orientation into the local orientation of `ℝⁿ⁺¹` at `0`, as in
`TauCeti.localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas`.

The boundary step follows `TauCeti.SmoothCollar.singularHomologyToLocalHomology_boundaryClass`
and `TauCeti.SmoothCollar.coe_boundary_apply_eq_neg_one_pow_smul`, which do the same for a smooth
collar of a compact manifold.

## Main results

* `TauCeti.coe_diskBoundarySphereOrientation_apply_eq_neg_one_pow_smul`: the local orientation of
  `TauCeti.diskBoundarySphereOrientation (n + 1)` at `w` is `(-1) ^ n` times the one selected by
  the standard orientation of `ℝⁿ⁺¹` in the oriented stereographic chart at `w`.
* `TauCeti.localHomologyMap_orientedStereographic_sub_diskBoundarySphereOrientation`: the same,
  read through the translated chart `x ↦ φ x - φ w`, as `(-1) ^ n` times the standard local
  orientation of `ℝⁿ⁺¹` at `0`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations
  and the fundamental class of a manifold with boundary) and Section 3.B (the cross product and
  its boundary formula).
-/

public section

noncomputable section

open CategoryTheory Set Topology Metric unitInterval SymplecticGeometry

namespace TauCeti

variable {n : ℕ}

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- **The disc-pair orientation of the sphere in the oriented stereographic chart.** Let `S` be
the unit sphere of `ℝⁿ⁺²` and `w ∈ S`. The local orientation of `S` at `w` given by
`TauCeti.diskBoundarySphereOrientation (n + 1)` is `(-1) ^ n` times the local orientation selected
by the standard orientation of `ℝⁿ⁺¹` in the oriented stereographic chart
`SymplecticGeometry.orientedStereographic o w`, for the standard orientation `o` of `ℝⁿ⁺²`. -/
theorem coe_diskBoundarySphereOrientation_apply_eq_neg_one_pow_smul
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :
    (diskBoundarySphereOrientation (n + 1) w).val =
      (-1 : ℤ) ^ n • (OpenPartialHomeomorph.localOrientationOfOrientedChart
        (orientedStereographic (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation w)
        (mem_orientedStereographic_source _ w)
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
        finrank_euclideanSpace_fin).val := by
  set e := sphereHomeomorphComplRangeInclusionBall (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1
  -- Any charted structure on `∂B` will do; take the one carried from the sphere by `e`.
  let : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1)))
      ((range (inclusion (ball_subset_closedBall :
        ball (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 ⊆ closedBall 0 1)))ᶜ :
          Set (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)) :=
    e.chartedSpace
  -- A path of depths through `1 / 2`, increasing from `1 / 4` to `3 / 4`.
  have hτ (t : I) : 1 / 4 + (t : ℝ) / 2 ∈ Ico (0 : ℝ) 1 := by
    constructor <;> linarith [unitInterval.nonneg t, unitInterval.le_one t]
  let τ : C(I, Ico (0 : ℝ) 1) :=
    { toFun t := ⟨1 / 4 + (t : ℝ) / 2, hτ t⟩
      continuous_toFun := by fun_prop }
  have h₀ : (τ 0 : ℝ) < 1 / 2 := by
    norm_num [τ]
  have h₁ : 1 / 2 < (τ 1 : ℝ) := by
    norm_num [τ]
  rw [diskBoundarySphereOrientation_eq_comap_boundary, HomologicalOrientation.comap_apply,
    IsOpenEmbedding.coe_localOrientationEquiv_symm, HomologicalOrientation.coe_boundary_apply,
    IsCollar.singularHomologyToLocalHomology_singularHomologyδ_of_eq_collarCrossDepthClass
      isCollar_closedBallComplCollar (e w) (n + 1) τ h₀ h₁ _ _
      (localHomologyRestriction_fundamentalClassRel_closedBall_eq_collarCrossDepthClass w τ h₀
        h₁),
    map_zsmul, pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]
  congr 1
  -- The map of local homology induced by `e` is the isomorphism of the open embedding `e`.
  have he : (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) e.isOpenEmbedding w
      (n + 1)).hom = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) e.toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq rfl) (n + 1) :=
    localHomologyIsoOfIsOpenEmbedding_hom _ _ _ _
  rw [← he, Iso.hom_inv_id_apply]

/-- **The disc-pair orientation of the sphere through the translated stereographic chart.** Let
`S` be the unit sphere of `ℝⁿ⁺²`, `w ∈ S`, and `φ = SymplecticGeometry.orientedStereographic o w`
the oriented stereographic chart at `w`, for the standard orientation `o` of `ℝⁿ⁺²`. The
translated chart `x ↦ φ x - φ w` on the source of `φ` sends the local orientation of
`TauCeti.diskBoundarySphereOrientation (n + 1)` at `w`, read in the source of `φ` through
excision, to `(-1) ^ n` times the local orientation of `ℝⁿ⁺¹` at `0` selected by its standard
orientation. This is the hypothesis `hφ` of
`TauCeti.localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul`, with the sign
`(-1) ^ n` on its right side. -/
theorem localHomologyMap_orientedStereographic_sub_diskBoundarySphereOrientation
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : (orientedStereographic
            (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation w).source ↦
          orientedStereographic
            (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation w x -
          orientedStereographic
            (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation w w,
          (orientedStereographic
            (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
            w).continuousOn.domRestrict.sub continuous_const⟩ :
          C((orientedStereographic
            (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation w).source,
            EuclideanSpace ℝ (Fin (n + 1))))
        (OpenPartialHomeomorph.preimage_sub_zero_subset (orientedStereographic
            (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation w)
          (mem_orientedStereographic_source _ w)) (n + 1)
        (((orientedStereographic
            (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
            w).open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv
          ⟨w, mem_orientedStereographic_source _ w⟩ (n + 1)).symm
          (diskBoundarySphereOrientation (n + 1) w)).val =
      (-1 : ℤ) ^ n • (Orientation.localOrientation
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
        finrank_euclideanSpace_fin).val := by
  set φ := orientedStereographic
    (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation w
  have hw := mem_orientedStereographic_source
    (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation w
  rw [IsOpenEmbedding.coe_localOrientationEquiv_symm,
    coe_diskBoundarySphereOrientation_apply_eq_neg_one_pow_smul, map_zsmul, map_zsmul,
    ← IsOpenEmbedding.coe_localOrientationEquiv_symm]
  congr 1
  -- Tau Ceti's chart lemma for the identity of `ℝⁿ⁺¹`.
  have hσ : (ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1))) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))).comp
      ((⟨fun y ↦ y - φ w, by fun_prop⟩ :
        C(EuclideanSpace ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin (n + 1)))).comp
        φ.sourceRestrict) =
      (⟨fun y : φ.source ↦ φ y - φ w, φ.continuousOn.domRestrict.sub continuous_const⟩ :
        C(φ.source, EuclideanSpace ℝ (Fin (n + 1)))) :=
    ContinuousMap.ext fun y ↦ congrArg (fun v ↦ v - φ w) (φ.sourceRestrict_apply y)
  have h := φ.localHomologyMap_chart_localOrientationOfOrientedChart hw
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin (by rw [hσ]; exact φ.preimage_sub_zero_subset hw)
  simp only [hσ] at h
  -- `Orientation.map` uses the underlying linear identity, rather than the continuous structure.
  have hid : (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toLinearEquiv =
      LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1))) := (rfl)
  simpa only [hid, Orientation.map_refl, Equiv.refl_apply] using h

end TauCeti

end
