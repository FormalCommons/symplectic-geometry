/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Local
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Uniform
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The change of a section near a zero of `∇′s`: `∂̄` on the inner ball

Let `s₁` be asymptotically holomorphic, `c ≠ 0` with `‖c • s₁ k y‖ ≤ 2` for `k` large, and `a` a
point where the `(1,0)`-part of the covariant derivative of `s₁ k` vanishes. The changed section
`s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))` of
`Complement/Modification/Local.lean` has, in the chart at `a`, a small `∂̄` on the ball of
radius `r / 2`: `‖D.dbarReading k a s z‖ ≤ C * k ^ (-1/2) * ‖z‖`, with `C` and the largest radius
independent of `a` and `k`.

On the open ball of radius `r / 2` the reading of `s` is `c⁻¹ • f₀ * G`, for `f₀` the quadratic
model `D.quotientModel k a (D.peakPair k a c (s₁ k)) 0` and `G = exp (-‖·‖ ^ 2 / 4)`, so the
Leibniz rule `SymplecticGeometry.modelDbarWith_mul` splits `∂̄` into two terms:
* `G z` times the flat `∂̄` of `f₀`, bounded by
  `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_flatDbarWith_quotientModel_le_uniform`;
* `f₀ z` times the model `∂̄` of the Gaussian for the structure pushed forward by the chart.
  That model `∂̄` vanishes for the standard structure but not for the pushed-forward one: by
  `SymplecticGeometry.norm_modelDbarWith_gaussian_le` it is at most `‖z‖ / 4` times the distance
  between the two structures, which is `O(k ^ (-1/2))` on the unit ball
  (`SymplecticGeometry.RescaledUnitaryCharts.norm_chartPushforward_sub_le_of_norm_le_one`). The
  factor `f₀ z` is bounded uniformly, by
  `RescaledUnitaryCharts.exists_norm_quotientModel_peakPair_le_uniform`.

On the sphere of radius `r / 2` the bound follows by continuity, since the reading of `s` is
smooth there. The pattern is that of
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall`.

## Main results

* `RescaledUnitaryCharts.exists_norm_dbarReading_sub_smul_criticalPointCorrection_peakPair_le`:
  the bound on `∂̄` of the changed section on the closed ball of radius `r / 2`, uniformly in the
  centre.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff Topology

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

variable [T2Space M]

/-- **`∂̄` of the changed section on the inner ball.** Let `M` be a Hausdorff boundaryless
manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form and
`ρ₀ > 0`. Let `s₁` be asymptotically holomorphic, and `c ≠ 0` with `‖c • s₁ k y‖ ≤ 2` everywhere
for `k` large. There are `C` and `r₀ > 0` such that, for `k` large, at every point `a` where the
`(1,0)`-part of `D_k s₁` vanishes, for every `0 < r ≤ r₀` and every `z` with `‖z‖ ≤ r / 2`, the
`∂̄` reading at `a` of the changed section
`s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))` at `z` has norm at
most `C * k ^ (-1/2) * ‖z‖`. -/
theorem exists_norm_dbarReading_sub_smul_criticalPointCorrection_peakPair_le
    [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₁ : D.IsAsymptoticallyHolomorphic s₁)
    {c : ℂ} (hc : c ≠ 0) (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) :
    ∃ C, ∃ r₀ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ z : StdSpace ι, ‖z‖ ≤ r / 2 →
        ‖D.dbarReading k a
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) z‖ ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) * ‖z‖ := by
  obtain ⟨Cd, hCd⟩ := D.exists_norm_flatDbarWith_quotientModel_le_uniform hg hJ hα hρ₀ one_pos
    (t := fun k a ↦ D.peakPair k a c (s₁ k))
    (D.isAsymptoticallyHolomorphic_peakPair_fst hg hJ hα hρ₀ c s₁) (hs₁.peakPair_snd D c)
  obtain ⟨R, hR, hR1, Bf, hBf⟩ := D.exists_norm_quotientModel_peakPair_le_uniform hg hJ hα hρ₀
    hs₁ hcs
  set Bm := max (D.bound 1) 0
  set C := ‖c⁻¹‖ * (max Bf 0 * Bm / 4 + max Cd 0)
  refine ⟨C, R, hR, ?_⟩
  filter_upwards [hCd, hBf, ((D.isAsymptoticallyHolomorphic_def s₁).1 hs₁).1,
    D.eventually_half_le_norm_peakPair_self hρ₀ c hcs,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hCdk hBfk hs₁k hnk hk hk0 hkρ a ha r hr hrR z hz
  have hr1 : r ≤ 1 := hrR.trans hR1
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  -- The bound on the open ball of radius `r / 2`.
  have hopen : ∀ w : StdSpace ι, ‖w‖ < r / 2 →
      ‖D.dbarReading k a
          (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) w‖ ≤
        C * κ * ‖w‖ := by
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := by linarith
    have hwρ : w ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 (by linarith)
    have hf₀ : ‖D.quotientModel k a (D.peakPair k a c (s₁ k)) 0 w‖ ≤ max Bf 0 :=
      (hBfk a ha w (mem_ball_zero_iff.2 (by linarith))).trans (le_max_left _ _)
    have hf₀d : DifferentiableAt ℝ (D.quotientModel k a (D.peakPair k a c (s₁ k)) 0) w :=
      (D.contDiff_quotientModel (n := 1) k a _ 0).differentiable one_ne_zero w
    rw [dbarReading_def, modelDbarWith_congr_of_eventuallyEq
      (D.reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq hk hk0 a (by linarith)
        (by linarith) hc (s₁ k) hw), modelDbarWith_smul,
      modelDbarWith_mul hf₀d (differentiableAt_ofReal_gaussian w), norm_smul]
    have hG := norm_modelDbarWith_gaussian_le
      (J.chartPushforward (D.chart k a).toOpenPartialHomeomorph) w
    have hJw := D.norm_chartPushforward_sub_le_of_norm_le_one hk a hwρ hw1
    have hd := hCdk a (hnk a).1 (hnk a).2 0 w hw1
    have hGw := norm_ofReal_exp_neg_norm_sq_div_four_le_one w
    have hd' : Cd * κ * ‖w‖ ≤ max Cd 0 * κ * ‖w‖ := by gcongr; exact le_max_left _ _
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_smul, norm_smul]
    have h1 : ‖D.quotientModel k a (D.peakPair k a c (s₁ k)) 0 w‖ *
        ‖modelDbarWith (J.chartPushforward (D.chart k a).toOpenPartialHomeomorph)
          (fun y ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) w‖ ≤ max Bf 0 * (‖w‖ / 4 * (Bm * κ)) := by
      exact mul_le_mul hf₀ (hG.trans (mul_le_mul_of_nonneg_left hJw (by positivity)))
        (norm_nonneg _) ((norm_nonneg _).trans hf₀)
    have h2 : ‖(Real.exp (-‖w‖ ^ 2 / 4) : ℂ)‖ *
        ‖flatDbarWith (J.chartPushforward (D.chart k a).toOpenPartialHomeomorph)
          (D.quotientModel k a (D.peakPair k a c (s₁ k)) 0) w‖ ≤ 1 * (max Cd 0 * κ * ‖w‖) := by
      exact mul_le_mul hGw (hd.trans hd') (norm_nonneg _) zero_le_one
    calc _ ≤ ‖c⁻¹‖ * (max Bf 0 * (‖w‖ / 4 * (Bm * κ)) + 1 * (max Cd 0 * κ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (norm_nonneg _)
      _ = C * κ * ‖w‖ := by simp only [C]; ring
  -- On the sphere of radius `r / 2`, by continuity.
  rcases hz.lt_or_eq with hz' | -
  · exact hopen z hz'
  have hzρ : ‖z‖ < ρ₀ * √k := by linarith
  have hcont : ContinuousAt (D.dbarReading k a
      (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k)))) z := by
    exact (D.contDiffAt_dbarReading (n := 0)
      (D.ball_subset_target hk a (mem_ball_zero_iff.2 hzρ))
      (D.contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair (m := 1) hk hk0 a hr hr1
        (by linarith) c (fun y ↦ (hs₁k y).1.of_le (by simp)) hzρ)).continuousAt
  have hmem : z ∈ closure (ball (0 : StdSpace ι) (r / 2)) := by
    rw [closure_ball 0 (by positivity : r / 2 ≠ 0)]
    exact mem_closedBall_zero_iff.2 hz
  exact ContinuousWithinAt.closure_le hmem hcont.norm.continuousWithinAt
    (continuous_const.mul continuous_norm).continuousWithinAt
    fun w hw ↦ hopen w (mem_ball_zero_iff.1 hw)

end RescaledUnitaryCharts

end SymplecticGeometry

end
