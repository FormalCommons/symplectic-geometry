/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframe
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# The metric against the coefficients in the dual unitary frame

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with a
smooth Riemannian metric, let `b` be a complex basis of `E` indexed by a finite linear order `ι`,
and let `φ = extChartAt 𝓘(ℝ, E) p`. The vectors `X j z = unitaryCoframeDualAt b p j z` of `E` read
in the chart the frame dual to the unitary frame of `(0,1)`-forms. For `F : ι → ℂ`, carry
`∑ j, F j • X j z` to the tangent space at `φ.symm z` by the differential of `φ.symm`. This file
shows that on a compact subset of the chart target, and so on the image under `φ` of
`U = unitaryCoframeDomain E p`, the squared Riemannian norm of that tangent vector is bounded above
and below by positive multiples of `∑ j, ‖F j‖ ^ 2`, with constants independent of the point.
These are the comparisons between the pointwise norm of the metric and the coefficients in the
frame that the local `L²` estimates of Hörmander, §5.2, use.

The proof combines two uniform bounds on a compact set `K` of the target. The vectors `X j z` are
linearly independent, since their coefficient matrix in `b` is the conjugate transpose of an
invertible matrix, and continuous, so the library's
`IsCompact.exists_norm_le_mul_norm_sum_smul_of_linearIndependent` bounds `F` by
`∑ j, F j • X j z`; the reverse bound comes from a bound on the `X j` over `K`. The differential
of `φ.symm` is injective and continuous on the target, so
`ContMDiffOn.exists_norm_mfderiv_le_mul_norm` and `ContMDiffOn.exists_pos_mul_norm_le_norm_mfderiv`
bound it above and below on `K`.

## Main results

* `SymplecticGeometry.linearIndependent_unitaryCoframeDualAt`: the vectors `X j z` are linearly
  independent at every point of the chart target.
* `exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt_of_isCompact`:
  the two-sided comparison on a compact subset of the chart target.
* `exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt`:
  the same on the image under the chart of `unitaryCoframeDomain E p`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle Set TauCeti
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (b : Module.Basis ι ℂ E) (p : M)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [LinearOrder ι]
  [LocallyFiniteOrderBot ι] [Fintype ι]

namespace SymplecticGeometry

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

/-- At every point `z` of the target of the chart at `p`, the vectors `unitaryCoframeDualAt b p j z`
of the frame dual to the unitary frame, read in the chart, are linearly independent over `ℂ`. -/
theorem linearIndependent_unitaryCoframeDualAt
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    LinearIndependent ℂ fun j ↦ unitaryCoframeDualAt b p j z := by
  have hx : (extChartAt 𝓘(ℝ, E) p).symm z ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hz
  -- The coefficient matrix of the vectors in `b` is invertible.
  have hD : IsUnit (Matrix.of fun j k ↦ unitaryCoframeDualCoeffAt b p j k z) := by
    have h : (Matrix.of fun j k ↦ unitaryCoframeDualCoeffAt b p j k z) =
        (Matrix.of fun j k ↦ unitaryCoframeCoeffAt b p j k
          ((extChartAt 𝓘(ℝ, E) p).symm z))⁻¹.conjTranspose := by
      ext j k
      rw [Matrix.of_apply, unitaryCoframeDualCoeffAt_def]
    rw [h, Matrix.isUnit_conjTranspose, Matrix.isUnit_nonsing_inv_iff]
    exact isUnit_unitaryCoframeCoeffAt b p hx
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
  have hvec : Matrix.vecMul c (Matrix.of fun j k ↦ unitaryCoframeDualCoeffAt b p j k z) = 0 := by
    ext k
    have := congrArg (fun v ↦ b.repr v k) hc
    simpa [Matrix.vecMul, dotProduct] using this
  exact congrFun (Matrix.vecMul_injective_iff_isUnit.2 hD (hvec.trans (Matrix.zero_vecMul _).symm))

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- **The metric against the dual unitary frame on a compact set.** On a compact subset `K` of the
target of the chart `φ` at `p`, there are constants `0 < c ≤ c'` such that, for every `z ∈ K` and
every `F : ι → ℂ`, the tangent vector `v` at `φ.symm z` that the differential of `φ.symm` gives
from `∑ j, F j • unitaryCoframeDualAt b p j z` satisfies
`c * ∑ j, ‖F j‖ ^ 2 ≤ ⟪v, v⟫ ≤ c' * ∑ j, ‖F j‖ ^ 2` for the Riemannian metric. -/
theorem exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt_of_isCompact
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ c c' : ℝ, 0 < c ∧ c ≤ c' ∧ ∀ z ∈ K, ∀ F : ι → ℂ,
      c * ∑ j, ‖F j‖ ^ 2 ≤
        ⟪mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E)⟫ ∧
      ⟪mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E)⟫ ≤ c' * ∑ j, ‖F j‖ ^ 2 := by
  set φ := extChartAt 𝓘(ℝ, E) p
  set X := fun j ↦ unitaryCoframeDualAt b p j
  have hX (j : ι) : ContinuousOn (X j) K :=
    (contDiffOn_unitaryCoframeDualAt b p j).continuousOn.mono hKt
  -- Bounds for the frame map `F ↦ ∑ j, F j • X j z` on `K`.
  obtain ⟨A, hA, hAK⟩ := hK.exists_norm_le_mul_norm_sum_smul_of_linearIndependent hX
    fun z hz ↦ linearIndependent_unitaryCoframeDualAt b p (hKt hz)
  obtain ⟨B, hBK⟩ := hK.exists_bound_of_continuousOn
    (f := fun z ↦ ∑ j, ‖X j z‖) (continuousOn_finsetSum _ fun j _ ↦ (hX j).norm)
  -- Bounds for the differential of `φ.symm` on `K`.
  have hφ := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 1) p
  obtain ⟨d, hd, hdK⟩ := hφ.exists_pos_mul_norm_le_norm_mfderiv le_rfl
    (isOpen_extChartAt_target p) hK hKt fun z hz ↦
      (isInvertible_mfderiv_extChartAt_symm (hKt hz)).injective
  obtain ⟨D, hDK⟩ := hφ.exists_norm_mfderiv_le_mul_norm le_rfl (isOpen_extChartAt_target p) hK hKt
  -- The sup norm of `F` against `∑ j, ‖F j‖ ^ 2`.
  have hsup (F : ι → ℂ) : ‖F‖ ^ 2 ≤ ∑ j, ‖F j‖ ^ 2 := by
    rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j ↦ ‖F j‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ j)
  have hsum (F : ι → ℂ) : ∑ j, ‖F j‖ ^ 2 ≤ max (Fintype.card ι : ℝ) 1 * ‖F‖ ^ 2 := by
    calc ∑ j, ‖F j‖ ^ 2 ≤ ∑ _j : ι, ‖F‖ ^ 2 := by gcongr with j; exact norm_le_pi_norm F j
      _ = Fintype.card ι * ‖F‖ ^ 2 := by simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  set c := (d / A) ^ 2 / max (Fintype.card ι : ℝ) 1
  set c' := (max D 0 * max B 0) ^ 2
  refine ⟨c, max c' c, by positivity, le_max_right _ _, fun z hz F ↦ ?_⟩
  rw [real_inner_self_eq_norm_sq, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  set ξ := ∑ j, F j • X j z
  constructor
  · calc c * ∑ j, ‖F j‖ ^ 2 ≤ c * (max (Fintype.card ι : ℝ) 1 * ‖F‖ ^ 2) := by
          gcongr; exact hsum F
      _ = (d / A * ‖F‖) ^ 2 := by simp only [c]; field_simp
      _ ≤ (d * ‖ξ‖) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          calc d / A * ‖F‖ ≤ d / A * (A * ‖ξ‖) := by gcongr; exact hAK z hz F
            _ = d * ‖ξ‖ := by field_simp
      _ ≤ _ := by gcongr; exact hdK z hz ξ
  · have hξ : ‖ξ‖ ≤ max B 0 * ‖F‖ := by
      calc ‖ξ‖ ≤ ∑ j, ‖F j‖ * ‖X j z‖ := (norm_sum_le _ _).trans (by simp [norm_smul])
        _ ≤ ∑ j, ‖F‖ * ‖X j z‖ := by gcongr with j; exact norm_le_pi_norm F j
        _ = ‖F‖ * ∑ j, ‖X j z‖ := by rw [Finset.mul_sum]
        _ ≤ ‖F‖ * max B 0 := by
          gcongr; exact (le_abs_self _).trans ((hBK z hz).trans (le_max_left _ _))
        _ = _ := mul_comm _ _
    calc ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z ξ‖ ^ 2 ≤ (max D 0 * ‖ξ‖) ^ 2 := by
          gcongr
          exact (hDK z hz ξ).trans (by gcongr; exact le_max_left _ _)
      _ ≤ (max D 0 * (max B 0 * ‖F‖)) ^ 2 := by gcongr
      _ = c' * ‖F‖ ^ 2 := by simp only [c']; ring
      _ ≤ c' * ∑ j, ‖F j‖ ^ 2 := by gcongr; exact hsup F
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- **The metric against the dual unitary frame.** Let `φ` be the chart at `p`. There are
constants `0 < c ≤ c'` such that, for every `z` in the image under `φ` of
`unitaryCoframeDomain E p` and every `F : ι → ℂ`, the tangent vector `v` at `φ.symm z` that the
differential of `φ.symm` gives from `∑ j, F j • unitaryCoframeDualAt b p j z` satisfies
`c * ∑ j, ‖F j‖ ^ 2 ≤ ⟪v, v⟫ ≤ c' * ∑ j, ‖F j‖ ^ 2` for the Riemannian metric. -/
theorem exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt [T2Space M] :
    ∃ c c' : ℝ, 0 < c ∧ c ≤ c' ∧
      ∀ z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p, ∀ F : ι → ℂ,
      c * ∑ j, ‖F j‖ ^ 2 ≤
        ⟪mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E)⟫ ∧
      ⟪mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E)⟫ ≤ c' * ∑ j, ‖F j‖ ^ 2 := by
  obtain ⟨c, c', hc, hcc', h⟩ :=
    exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt_of_isCompact b p
      (isCompact_image_closure_unitaryCoframeDomain p)
      (image_closure_unitaryCoframeDomain_subset_target p)
  exact ⟨c, c', hc, hcc', fun z hz ↦ h z (image_mono subset_closure hz)⟩

end SymplecticGeometry

end
