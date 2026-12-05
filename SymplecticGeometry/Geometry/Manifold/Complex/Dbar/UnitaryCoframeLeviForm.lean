/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframe
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import Mathlib.Algebra.Order.Chebyshev

/-!
# Levi forms in the dual unitary frame of a holomorphic chart

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, let
`φ = extChartAt 𝓘(ℝ, E) p` be the chart at a point `p`, and for `z` in its target let
`v = dφ⁻¹(z) w` be the tangent vector at `φ.symm z` that the vector `w : E` gives through the
real differential of the inverse chart.

* `TauCeti.leviForm_comp_extChartAt_symm_apply`: for a real function `u` that is `C²` at
  `φ.symm z`, the Levi form of the coordinate expression `u ∘ φ.symm` at `z`, on `w` and `w'`, is
  the Levi form of `u` at `φ.symm z` on `dφ⁻¹(z) w` and `dφ⁻¹(z) w'`. This is Tau Ceti's
  `TauCeti.manifoldLeviForm_tangentCoordChange` once the real differential of `φ.symm` is
  identified with the complex coordinate change of tangent spaces from the chart at `p` to the
  chart at `φ.symm z`.

Now let `M` carry a smooth Riemannian metric, `b` be a complex basis of `E`, `X j` the vectors
`SymplecticGeometry.unitaryCoframeDualAt b p j` of the frame dual to the unitary coframe, read in
the chart, and `κ` the Riemannian Jacobian of `φ.symm` in the basis `Module.finBasis ℝ E`.

* `SymplecticGeometry.exists_abs_re_leviForm_log_riemannianJacobian_sum_smul_le`: on every
  compact subset `K` of the chart target, one constant `B` gives
  `|Re L_{log κ}(z)(ξ, ξ)| ≤ B ∑ j, ‖F j‖²` for `ξ = ∑ j, F j • X j z`, all `z ∈ K` and all
  `F`. The second derivative of `log κ` and the vectors `X j` are continuous on the target, so
  bounded on `K`, and Tau Ceti's `ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le`
  bounds the Levi diagonal by the norm of the second derivative.
* `SymplecticGeometry.exists_abs_re_leviForm_log_riemannianJacobian_sum_smul_le_of_mem_image`:
  the case of `K = φ '' closure U`, for the domain `U = unitaryCoframeDomain E p` of the cut-off
  frame, stated on `φ '' U`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open Bundle Function Set TauCeti
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace TauCeti

/-- **The Levi form in the chart at `p`.** Let `φ = extChartAt 𝓘(ℝ, E) p` and let `z` lie in its
target. For a real function `u` that is `C²` at `φ.symm z`, the Levi form of `u ∘ φ.symm` at `z`
on `w` and `w'` is the Levi form of `u` at `φ.symm z` on the images of `w` and `w'` under the real
differential of `φ.symm` at `z`. -/
theorem leviForm_comp_extChartAt_symm_apply [IsManifold 𝓘(ℂ, E) 2 M] {p : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) {u : M → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u ((extChartAt 𝓘(ℝ, E) p).symm z)) (w w' : E) :
    leviForm (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z w w' =
      manifoldLeviForm E u ((extChartAt 𝓘(ℝ, E) p).symm z)
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z w)
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z w') := by
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.restrictScalars ℝ ‹_›
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := 2) (by norm_num)
  have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (n := 2) (by norm_num)
  set x := (extChartAt 𝓘(ℝ, E) p).symm z
  have hx : x ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hz
  have hxz : chartAt E p x = z := (extChartAt 𝓘(ℝ, E) p).right_inv hz
  -- The real differential of `φ.symm` at `z` is the complex coordinate change from the chart at
  -- `p` to the chart at `x`: it is inverse to the differential of the chart at `p`.
  have hD (v : E) : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
      (range 𝓘(ℝ, E)) z v = tangentCoordChange 𝓘(ℂ, E) p x x v := by
    have h : tangentCoordChange 𝓘(ℝ, E) x p x
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z v) = v := by
      have h := DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz) v
      rwa [extChartAt_coe, modelWithCornersSelf_coe, id_comp,
        mfderiv_chartAt_eq_tangentCoordChange hx] at h
    rw [← tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ
      ⟨hx, mem_chart_source E x⟩]
    exact (tangentCoordChange_tangentCoordChange (I := 𝓘(ℝ, E)) (mem_extChartAt_source x)
      (by rwa [extChartAt_source]) _).symm.trans (congrArg _ h)
  rw [hD, hD, manifoldLeviForm_tangentCoordChange hx hu, hxz, extChartAt_coe_symm,
    modelWithCornersSelf_coe_symm, comp_id]

end TauCeti

namespace SymplecticGeometry

variable [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] [LinearOrder ι]
  [LocallyFiniteOrderBot ι] [IsManifold 𝓘(ℂ, E) ∞ M]
  (b : Module.Basis ι ℂ E) (p : M)

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- **The Levi form of the volume density is bounded on the dual frame.** Let `κ` be the
Riemannian Jacobian of the inverse of the chart at `p`, in the basis `Module.finBasis ℝ E`, and
`X j = unitaryCoframeDualAt b p j`. On every compact subset `K` of the chart target there is `B`
such that, for all `z ∈ K` and all `F : ι → ℂ`, the real part of the Levi form of `log κ` at `z`
on `ξ = ∑ j, F j • X j z` is at most `B * ∑ j, ‖F j‖ ^ 2` in absolute value. -/
theorem exists_abs_re_leviForm_log_riemannianJacobian_sum_smul_le {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ B, ∀ z ∈ K, ∀ F : ι → ℂ,
      |(leviForm (fun y ↦ Real.log (riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
          (extChartAt 𝓘(ℝ, E) p).symm y)) z (∑ j, F j • unitaryCoframeDualAt b p j z)
          (∑ j, F j • unitaryCoframeDualAt b p j z)).re| ≤ B * ∑ j, ‖F j‖ ^ 2 := by
  set T := (extChartAt 𝓘(ℝ, E) p).target
  have hT : IsOpen T := isOpen_extChartAt_target p
  have hL := contDiffOn_log_riemannianJacobian_extChartAt_symm (m := ∞) (n := ∞)
    (I := 𝓘(ℝ, E)) (M := M) (Module.finBasis ℝ E) p (by simp)
  -- The second derivative of `log κ` is bounded on `K` by `A`.
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (((hL.fderiv_of_isOpen hT (m := ∞) (by simp)).continuousOn_fderiv_of_isOpen hT
      (by simp)).mono hKt)
  -- The vectors of the dual frame are bounded on `K` by `C`.
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_unitaryCoframeDualAt_le b p hK hKt 0
  refine ⟨A * C ^ 2 * Fintype.card ι / 2, fun z hz F ↦ ?_⟩
  set ξ := ∑ j, F j • unitaryCoframeDualAt b p j z
  have hξ : ‖ξ‖ ≤ C * ∑ j, ‖F j‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, mul_comm]
    have h := hC j 0 le_rfl z hz
    rw [norm_iteratedFDeriv_zero] at h
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hsq : ‖ξ‖ ^ 2 ≤ C ^ 2 * (Fintype.card ι * ∑ j, ‖F j‖ ^ 2) := by
    calc ‖ξ‖ ^ 2 ≤ (C * ∑ j, ‖F j‖) ^ 2 := by gcongr
      _ = C ^ 2 * (∑ j, ‖F j‖) ^ 2 := by ring
      _ ≤ C ^ 2 * (Fintype.card ι * ∑ j, ‖F j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq ..) (sq_nonneg C)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA z hz)
  rw [leviForm_def]
  refine (ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le _ ξ).trans ?_
  calc ‖fderiv ℝ (fderiv ℝ _) z‖ * ‖ξ‖ ^ 2 / 2 ≤ A * (C ^ 2 * (Fintype.card ι *
        ∑ j, ‖F j‖ ^ 2)) / 2 := by
        gcongr
        exact hA z hz
    _ = _ := by ring

/-- **The Levi form of the volume density is bounded on the dual frame**, on the chart image of
the domain `U = unitaryCoframeDomain E p` of the cut-off unitary frame: there is `B` with
`|Re L_{log κ}(z)(ξ, ξ)| ≤ B * ∑ j, ‖F j‖ ^ 2` for `ξ = ∑ j, F j • unitaryCoframeDualAt b p j z`,
all `z ∈ φ '' U` and all `F : ι → ℂ`, where `φ` is the chart at `p` and `κ` the Riemannian
Jacobian of `φ.symm` in the basis `Module.finBasis ℝ E`. -/
theorem exists_abs_re_leviForm_log_riemannianJacobian_sum_smul_le_of_mem_image [T2Space M] :
    ∃ B, ∀ z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p, ∀ F : ι → ℂ,
      |(leviForm (fun y ↦ Real.log (riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
          (extChartAt 𝓘(ℝ, E) p).symm y)) z (∑ j, F j • unitaryCoframeDualAt b p j z)
          (∑ j, F j • unitaryCoframeDualAt b p j z)).re| ≤ B * ∑ j, ‖F j‖ ^ 2 := by
  obtain ⟨B, hB⟩ := exists_abs_re_leviForm_log_riemannianJacobian_sum_smul_le b p
    (isCompact_image_closure_unitaryCoframeDomain (E := E) p)
    (image_closure_unitaryCoframeDomain_subset_target p)
  exact ⟨B, fun z hz ↦ hB z (image_mono subset_closure hz)⟩

end SymplecticGeometry

end
