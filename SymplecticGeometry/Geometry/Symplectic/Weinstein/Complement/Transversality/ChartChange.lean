/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Analysis.Complex.GaussianDel.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Changes of chart for the reading of `∂ s`

Let `D` be rescaled unitary charts of radius `ρ₀ > 0`. The reading `D.delReading k x s` of
`∂ s` in the chart centred at `x` is the model `∂` of the reading of `s` for the structure
`J_{k,x}` pushed forward by the chart. Where the reading of `s` is `q * G`, for the Gaussian
`G = exp (-‖·‖ ^ 2 / 4)`, the model `∂` for the standard structure `J₀` is `G` times the
Gaussian `(1,0)`-derivative `SymplecticGeometry.gaussianDel (1 / 2)` of `q` read in the complex
coordinates of `TauCeti.complexToRealEuclideanIsometry ι`
(`SymplecticGeometry.modelDel_mul_gaussian_complexToRealEuclideanIsometry_single`). Replacing
`J_{k,x}` by `J₀` costs `O(k ^ (-1/2))`.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.delReading_mul_gaussian`: there is a constant `C`
  such that, for all large `k`, every centre `x`, every section `s` and every `q` with
  `D.reading k x s = q * G` on the ball of radius `2`, at each point `z` of that ball where `q` is
  `C²`, the `1`-jet norm at `z` of the difference between `D.delReading k x s` and
  `w ↦ G w • gaussianDel (1 / 2) (q ∘ e) (e.symm w)`, for `e = complexToRealEuclideanIsometry ι`,
  is at most `C * k ^ (-1/2)` times the `2`-jet norm of `q` at `z`. The difference is the change
  of structure in the model `∂` (`SymplecticGeometry.exists_jetNormAt_modelDelWith_sub_le`),
  and `J_{k,x} - J₀` is bounded by
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_chartPushforward_sub_le`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **The reading of `∂ s` for a reading `q * G`.** On a boundaryless manifold, for rescaled
unitary charts of radius `ρ₀ > 0`, there is a constant `C ≥ 0` such that, for all large `k`,
every centre `x`, every section `s` of `PowerBundle P k` and every `q : StdSpace ι → ℂ` with
`D.reading k x s y = q y * G y` on the ball of radius `2`, for the Gaussian
`G y = exp (-‖y‖ ^ 2 / 4)`, and at every point `z` of that ball where `q` is `C²`: the `1`-jet
norm at `z` of `D.delReading k x s` minus `w ↦ G w • gaussianDel (1 / 2) (q ∘ e) (e.symm w)`, for
`e = complexToRealEuclideanIsometry ι`, is at most `C * k ^ (-1/2)` times the `2`-jet norm of `q`
at `z`. -/
theorem delReading_mul_gaussian [I.Boundaryless] (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y)
      (q : StdSpace ι → ℂ),
      (∀ y ∈ ball (0 : StdSpace ι) 2, D.reading k x s y = q y * Real.exp (-‖y‖ ^ 2 / 4)) →
      ∀ z ∈ ball (0 : StdSpace ι) 2, ContDiffAt ℝ 2 q z →
        jetNormAt ℝ 1 (fun w ↦ D.delReading k x s w - (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) •
            gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)
              ((complexToRealEuclideanIsometry ι).symm w)) z ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) * jetNormAt ℝ 2 q z := by
  obtain ⟨A, hA0, hA⟩ := exists_jetNormAt_modelDelWith_sub_le (ι := ι) 1
  obtain ⟨C₀, hC₀0, hC₀⟩ := D.exists_jetNormAt_chartPushforward_sub_le 1
  obtain ⟨B, hB0, hB⟩ := exists_jetNormAt_le_of_isCompact
    (contDiff_ofReal_gaussian (E := StdSpace ι) (n := 2)) (isCompact_closedBall 0 2)
  set e := complexToRealEuclideanIsometry ι
  -- The coordinates on the vectors `e_i`, as a continuous linear map.
  set T : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).symm : (ι → ℂ) →L[ℝ] EuclideanSpace ℂ ι).comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℂ (e (EuclideanSpace.single i 1)))
  refine ⟨‖T‖ * A * C₀ * B * 36, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 2 hρ₀]
    with k hk hkρ x s q hsq z hz hq
  set Jx := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  set J₀ : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι :=
    fun _ ↦ LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap
  set g : StdSpace ι → ℂ := fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4)
  have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
  have hzb : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 (hz2.trans hkρ)
  -- Near `z`, the difference is the change of structure in the model `∂` of `g`.
  have heq : (fun w ↦ D.delReading k x s w - (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) •
      gaussianDel (1 / 2) (q ∘ e) (e.symm w)) =ᶠ[𝓝 z]
      T ∘ fun w ↦ modelDelWith Jx g w - modelDelWith J₀ g w := by
    filter_upwards [isOpen_ball.mem_nhds hz,
      hq.eventually (by simp)] with w hw hqw
    have hfg : D.reading k x s =ᶠ[𝓝 w] g :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hsq
    have hqw' : DifferentiableAt ℝ q (e (e.symm w)) := by
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hqw.differentiableAt (by norm_num)
    ext i
    have h := modelDel_mul_gaussian_complexToRealEuclideanIsometry_single hqw' i
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at h
    simp only [Function.comp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, T,
      ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.apply_apply, PiLp.toLp_apply]
    rw [delReading_def, PiLp.toLp_apply, modelDelWith_congr_of_eventuallyEq hfg, ← h,
      modelDel_def]
  have hJx : ContDiffAt ℝ 1 Jx z :=
    (J.contDiffAt_chartPushforward (D.chart k x) (D.ball_subset_target hk x hzb)).of_le
      (by exact_mod_cast le_top)
  have hJ₀ : ContDiffAt ℝ 1 J₀ z := contDiffAt_const
  have hG : ContDiffAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z :=
    contDiff_ofReal_gaussian.contDiffAt
  have hg : ContDiffAt ℝ (1 + 1 : ℕ) g z := hq.mul hG
  have hd : ContDiffAt ℝ 1 (fun w ↦ modelDelWith Jx g w - modelDelWith J₀ g w) z :=
    (contDiffAt_modelDelWith hJx hg).sub (contDiffAt_modelDelWith hJ₀ hg)
  -- The `2`-jet of `g` is at most `4 B` times that of `q`.
  have hgq : jetNormAt ℝ 2 g z ≤ 4 * B * jetNormAt ℝ 2 q z := by
    have h := jetNormAt_fun_smul_le (𝕜 := ℝ) hq hG
    simp only [smul_eq_mul] at h
    refine h.trans ?_
    have := jetNormAt_nonneg (𝕜 := ℝ) 2 q z
    have := hB z (mem_closedBall_zero_iff.2 hz2.le)
    nlinarith
  have hj := hC₀ hk x hzb
  rw [Real.inv_sqrt_eq_rpow] at hj
  have hAJ := hA Jx J₀ g hg hJx hJ₀
  rw [jetNormAt_congr_of_eventuallyEq 1 heq]
  refine (jetNormAt_comp_left_le T hd).trans ?_
  set t := (k : ℝ) ^ (-1 / 2 : ℝ)
  set a := jetNormAt ℝ 1 (fun w ↦ Jx w - J₀ w) z
  set b := jetNormAt ℝ (1 + 1) g z
  have : 0 ≤ t := by positivity
  have ha : 0 ≤ a := jetNormAt_nonneg _ _ _
  have hb : 0 ≤ b := jetNormAt_nonneg _ _ _
  have hz3 : 1 + ‖z‖ ≤ 3 := by linarith
  have hT : 0 ≤ ‖T‖ := norm_nonneg T
  have := jetNormAt_nonneg (𝕜 := ℝ) 2 q z
  calc ‖T‖ * jetNormAt ℝ 1 (fun w ↦ modelDelWith Jx g w - modelDelWith J₀ g w) z
      ≤ ‖T‖ * (A * 3 * (C₀ * t * 3) * (4 * B * jetNormAt ℝ 2 q z)) := by
        refine mul_le_mul_of_nonneg_left (hAJ.trans ?_) hT
        have : b ≤ 4 * B * jetNormAt ℝ 2 q z := hgq
        have ha' : a ≤ C₀ * t * 3 :=
          hj.trans (mul_le_mul_of_nonneg_left hz3 (by positivity))
        gcongr
    _ = ‖T‖ * A * C₀ * B * 36 * t * jetNormAt ℝ 2 q z := by ring

end RescaledUnitaryCharts

end SymplecticGeometry

end
