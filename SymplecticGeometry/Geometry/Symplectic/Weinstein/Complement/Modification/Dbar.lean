/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Local
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Uniform
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BallBoundary
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange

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
  factor `f₀ z` is bounded uniformly: `f₀` is the pencil quotient up to the error of
  `RescaledUnitaryCharts.exists_norm_quotientReading_sub_quotientModel_le_uniform`,
  and the pencil quotient is `c` times the reading of `s₁ k` divided by the Gaussian.

On the sphere of radius `r / 2` the bound follows by continuity, since the reading of `s` is
smooth there. The pattern is that of
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall`.

## Main results

All in the namespace `SymplecticGeometry.RescaledUnitaryCharts`:

* `reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq`:
  near a point of the open ball of radius `r / 2`, the reading of the changed section is
  `c⁻¹` times the quadratic model times the Gaussian.
* `contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair`: the reading of the changed
  section is `C¹` on the chart ball, for `r ≤ 1`.
* `exists_norm_dbarReading_sub_smul_criticalPointCorrection_peakPair_le`:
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

/-- **The reading of the changed section on the inner ball.** For `k₀ ≤ k` with `k ≠ 0`,
`r ≤ 2` with `r / 2 < ρ₀ * √k`, and `c ≠ 0`, near every point `z` with `‖z‖ < r / 2` the reading
at `a` of `s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)` is `c⁻¹` times the
quadratic model `D.quotientModel k a (D.peakPair k a c s) 0` times the Gaussian
`exp (-‖·‖ ^ 2 / 4)`. -/
theorem reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr : r ≤ 2) (hrk : r / 2 < ρ₀ * √k) {c : ℂ} (hc : c ≠ 0)
    (s : Π y, PowerBundle P k y) {z : StdSpace ι} (hz : ‖z‖ < r / 2) :
    D.reading k a (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) =ᶠ[𝓝 z]
      c⁻¹ • fun y ↦
        D.quotientModel k a (D.peakPair k a c s) 0 y * (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with y hy
  rw [mem_ball_zero_iff] at hy
  set s' := s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)
  have h₁ := D.quotientReading_peakPair_eqOn hk a c s'
    (mem_ball_zero_iff.2 (hy.trans hrk))
  have h₂ := D.quotientReading_peakPair_sub_smul_eqOn hk hk0 a hr hrk hc 0 s
    (mem_closedBall_zero_iff.2 hy.le)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 6 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hk0)) (by norm_num)
  have hG := peakFunction_eqOn_ball k (mem_ball_zero_iff.2 (by linarith : ‖y‖ < _))
  rw [h₁] at h₂
  simp only at h₂
  rw [hG] at h₂
  rw [Pi.smul_apply, smul_eq_mul, ← h₂]
  field_simp

variable [T2Space M]

/-- The changed section has a `C¹` reading at `a` on the ball of radius `ρ₀ * √k`, for `k₀ ≤ k`
with `k ≠ 0`, `0 < r ≤ 1` and `r < ρ₀ * √k`, if `s` has a smooth reading at `0` in the chart
centred at every point. -/
theorem contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrk : r < ρ₀ * √k) (c : ℂ) {s : Π y, PowerBundle P k y}
    (hs : ∀ y, ContDiffAt ℝ ∞ (D.reading k y s) 0) {z : StdSpace ι}
    (hz : ‖z‖ < ρ₀ * √k) :
    ContDiffAt ℝ 1
      (D.reading k a (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))) z := by
  have hsz : ∀ w ∈ ball (0 : StdSpace ι) (ρ₀ * √k), ContDiffAt ℝ 1 (D.reading k a s) w :=
    fun w hw ↦ (D.contDiffAt_reading_of_forall_contDiffAt_zero hk a hw hs).of_le (by simp)
  have hwρ : ∀ w ∈ closedBall (0 : StdSpace ι) r, w ∈ ball (0 : StdSpace ι) (ρ₀ * √k) :=
    fun w hw ↦ closedBall_subset_ball hrk hw
  have h₀ : ∀ w ∈ closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ 1 (D.reading k a fun y ↦ (D.peakPair k a c s y).1) w := fun w hw ↦ by
    rw [fst_peakPair]
    exact (contDiff_peakFunction k).contDiffAt.congr_of_eventuallyEq
      ((D.reading_peakSection hk a).eventuallyEq_of_mem (isOpen_ball.mem_nhds (hwρ w hw)))
  have h₁ : ∀ w ∈ closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ 1 (D.reading k a fun y ↦ (D.peakPair k a c s y).2) w := fun w hw ↦ by
    rw [snd_peakPair, reading_smul]
    exact (hsz w (hwρ w hw)).const_smul c
  have hne : ∀ w ∈ closedBall (0 : StdSpace ι) r,
      D.reading k a (fun y ↦ (D.peakPair k a c s y).1) w ≠ 0 := fun w hw ↦ by
    rw [fst_peakPair, D.reading_peakSection hk a (hwρ w hw)]
    exact norm_pos_iff.1 ((Real.exp_pos _).trans_le (exp_neg_one_div_four_le_norm_peakFunction
      (Nat.one_le_iff_ne_zero.2 hk0) ((mem_closedBall_zero_iff.1 hw).trans hr1)))
  rw [reading_sub, reading_smul]
  exact (hsz z (mem_ball_zero_iff.2 hz)).sub
    ((D.contDiffAt_reading_criticalPointCorrection_of_mem_ball hk a hr hrk hz 0 h₀ h₁
      hne).const_smul c⁻¹)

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
  have ht₀ : ∀ x : ℕ → M,
      D.IsAsymptoticallyHolomorphic fun k y ↦ (D.peakPair k (x k) c (s₁ k) y).1 :=
    D.isAsymptoticallyHolomorphic_peakPair_fst hg hJ hα hρ₀ c s₁
  have ht₁ : ∀ x : ℕ → M,
      D.IsAsymptoticallyHolomorphic fun k y ↦ (D.peakPair k (x k) c (s₁ k) y).2 :=
    hs₁.peakPair_snd D c
  obtain ⟨Cd, hCd⟩ := D.exists_norm_flatDbarWith_quotientModel_le_uniform hg hJ hα hρ₀ one_pos
    (t := fun k a ↦ D.peakPair k a c (s₁ k)) ht₀ ht₁
  obtain ⟨R, hR, Ce, hCe⟩ := D.exists_norm_quotientReading_sub_quotientModel_le_uniform hg hJ hα
    hρ₀ one_pos (t := fun k a ↦ D.peakPair k a c (s₁ k)) ht₀ ht₁
  set Bm := max (D.bound 1) 0
  set Bf := 3 + 2 * max Ce 0
  set C := ‖c⁻¹‖ * (Bf * Bm / 4 + max Cd 0)
  refine ⟨C, min 1 R, lt_min one_pos hR, ?_⟩
  filter_upwards [hCd, hCe, hcs, ((D.isAsymptoticallyHolomorphic_def s₁).1 hs₁).1,
    D.eventually_half_le_norm_peakPair_self hρ₀ c hcs,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hCdk hCek hcsk hs₁k hnk hk hk0 hkρ a ha r hr hrr₀ z hz
  obtain ⟨hr1, hrR⟩ := le_min_iff.1 hrr₀
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hκ : 0 ≤ κ := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hκ1 : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hk0)) (by norm_num)
  have hdel := D.delFunction_pencilQuotient_peakPair_eq_zero hg hα hρ₀ hk hk0 a c
    (((hs₁k a).1.differentiableAt (by simp))) ha
  -- The bound on the open ball of radius `r / 2`.
  have hopen : ∀ w : StdSpace ι, ‖w‖ < r / 2 →
      ‖D.dbarReading k a
          (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) w‖ ≤
        C * κ * ‖w‖ := by
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := by linarith
    have hwρ : w ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 (by linarith)
    -- The quadratic model is bounded at `w`: it is the pencil quotient up to a small error.
    have hf₀ : ‖D.quotientModel k a (D.peakPair k a c (s₁ k)) 0 w‖ ≤ Bf := by
      have he := (hCek a (hnk a).1 (hnk a).2 hdel w (mem_ball_zero_iff.2 (by linarith))).1
      rw [Pi.sub_apply] at he
      have hq : ‖D.quotientReading k a (D.peakPair k a c (s₁ k)) w‖ ≤ 3 := by
        rw [D.quotientReading_peakPair_eqOn hk a c (s₁ k) hwρ, norm_div, norm_mul,
          norm_reading, ← norm_smul]
        have hp := exp_neg_one_div_four_le_norm_peakFunction (Nat.one_le_iff_ne_zero.2 hk0) hw1
        have he4 : 3 / 4 ≤ Real.exp (-1 / 4) := by
          have := Real.add_one_le_exp (-1 / 4)
          linarith
        rw [div_le_iff₀ (by linarith)]
        linarith [hcsk ((D.chart k a).symm w)]
      have hw3 : ‖w‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw1
      have hCe' : Ce * (κ * ‖w‖ + ‖w‖ ^ 3) ≤ max Ce 0 * 2 := by
        refine (mul_le_mul_of_nonneg_right (le_max_left Ce 0) (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w]) (le_max_right _ _)
      have := norm_sub_le (D.quotientReading k a (D.peakPair k a c (s₁ k)) w)
        (D.quotientReading k a (D.peakPair k a c (s₁ k)) w -
          D.quotientModel k a (D.peakPair k a c (s₁ k)) 0 w)
      rw [sub_sub_cancel] at this
      linarith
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
    have hGw : ‖(Real.exp (-‖w‖ ^ 2 / 4) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have := sq_nonneg ‖w‖
      linarith
    have hd' : Cd * κ * ‖w‖ ≤ max Cd 0 * κ * ‖w‖ := by gcongr; exact le_max_left _ _
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_smul, norm_smul]
    have h1 : ‖D.quotientModel k a (D.peakPair k a c (s₁ k)) 0 w‖ *
        ‖modelDbarWith (J.chartPushforward (D.chart k a).toOpenPartialHomeomorph)
          (fun y ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) w‖ ≤ Bf * (‖w‖ / 4 * (Bm * κ)) := by
      exact mul_le_mul hf₀ (hG.trans (mul_le_mul_of_nonneg_left hJw (by positivity)))
        (norm_nonneg _) ((norm_nonneg _).trans hf₀)
    have h2 : ‖(Real.exp (-‖w‖ ^ 2 / 4) : ℂ)‖ *
        ‖flatDbarWith (J.chartPushforward (D.chart k a).toOpenPartialHomeomorph)
          (D.quotientModel k a (D.peakPair k a c (s₁ k)) 0) w‖ ≤ 1 * (max Cd 0 * κ * ‖w‖) := by
      exact mul_le_mul hGw (hd.trans hd') (norm_nonneg _) zero_le_one
    calc _ ≤ ‖c⁻¹‖ * (Bf * (‖w‖ / 4 * (Bm * κ)) + 1 * (max Cd 0 * κ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (norm_nonneg _)
      _ = C * κ * ‖w‖ := by simp only [C]; ring
  -- On the sphere of radius `r / 2`, by continuity.
  rcases hz.lt_or_eq with hz' | -
  · exact hopen z hz'
  have hzρ : ‖z‖ < ρ₀ * √k := by linarith
  have hcont : ContinuousAt (D.dbarReading k a
      (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k)))) z := by
    rw [show D.dbarReading k a
        (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) = _ from
      funext (D.dbarReading_def k a _)]
    exact (contDiffAt_modelDbarWith (n := 0)
      ((J.contDiffAt_chartPushforward (D.chart k a)
        (D.ball_subset_target hk a (mem_ball_zero_iff.2 hzρ))).of_le (by simp))
      (D.contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair hk hk0 a hr hr1
        (by linarith) c (fun y ↦ (hs₁k y).1) hzρ)).continuousAt
  have hmem : z ∈ closure (ball (0 : StdSpace ι) (r / 2)) := by
    rw [closure_ball 0 (by positivity : r / 2 ≠ 0)]
    exact mem_closedBall_zero_iff.2 hz
  exact ContinuousWithinAt.closure_le hmem hcont.norm.continuousWithinAt
    (continuous_const.mul continuous_norm).continuousWithinAt
    fun w hw ↦ hopen w (mem_ball_zero_iff.1 hw)

end RescaledUnitaryCharts

end SymplecticGeometry

end
