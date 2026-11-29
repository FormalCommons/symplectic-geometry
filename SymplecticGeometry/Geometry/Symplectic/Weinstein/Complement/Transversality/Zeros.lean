/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import TauCeti.Analysis.Holder.MeanValue
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.SeparatedNet
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ZeroInBall

/-!
# Zeros of `∂ s`

Let `s` be an asymptotically holomorphic sequence of sections for rescaled unitary charts `D`
(`SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`), and let
`u = D.delReading k y (s k)` be the reading of `∂ (s k)` in the chart centred at `y`. This file
proves the two estimates on `u` from which Giroux's Lemma 15 follows by the quantitative inverse
function theorem of `Analysis/Calculus/InverseFunctionTheorem/ZeroInBall.lean`
(`SymplecticGeometry.exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq`), and
then proves that lemma: for `k` large the zeros of `∂ (s k)` form a finite set, uniformly
separated for the rescaled distance, and every point where `∂̄ (s k)` dominates is close to one.

## Main results

* `IsAsymptoticallyHolomorphic.exists_norm_delReading_zero_le`:
  there is a constant `C` such that, for `k` large, at every point `y` where
  `κ * ‖∂ (s k)‖ ≤ ‖∂̄ (s k)‖` for some `κ > 0`, `‖u 0‖ ≤ κ⁻¹ * C * k ^ (-1/2)`. This combines
  `norm_delReading_zero` with the bound `O(k ^ (-1/2))` on the rescaled `∂̄`
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_rpow_mul_norm_zeroOnePart_powerConnection_le`).
* `IsUniformlyTransverseDel.eventually_mul_norm_le_norm_fderiv_delReading`:
  if moreover `s` is uniformly transverse in the sense of `∂` with constant `η > 0`, then for
  `k` large, at every such point, `η * ‖v‖ ≤ ‖fderiv ℝ u 0 v‖` for all `v`. In dimension zero
  this holds since `v = 0`.
* `IsAsymptoticallyHolomorphic.exists_norm_fderiv_delReading_sub_le`:
  there is `c > 0` such that, for `k` large, every centre `y` and every `z` in the closed unit
  ball, `u` is differentiable at `z` and `‖fderiv ℝ u z - fderiv ℝ u 0‖ ≤ c * ‖z‖`. The second
  derivative of `u` on the ball of radius `2` is bounded by its `2`-jet, hence
  (`exists_jetNormAt_delReading_le`) by the `3`-jet of the reading of `s k`, which is bounded
  uniformly there (`IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le`); Tau Ceti's
  `Convex.holderOnWith_fderiv_of_norm_iteratedFDeriv_two_le`, with exponent `1`, concludes.
* `IsUniformlyTransverseDel.exists_eventually_oneZeroPart_chart_symm_eq_zero`: the inverse
  function theorem applied with these estimates. There is `0 < r ≤ 1` such that, for `k` large,
  at every point where `∂̄ (s k)` dominates and `‖u 0‖ ≤ η * r / 2`, `∂ (s k)` has a zero in the
  chart, at chart distance at most `2 * η⁻¹ * ‖u 0‖` from the centre, and no other zero in the
  image of the closed ball of radius `r`.
* `IsUniformlyTransverseDel.exists_eventually_le_rescaledDist_of_oneZeroPart_eq_zero` and
  `IsUniformlyTransverseDel.eventually_exists_rescaledDist_lt_of_le_norm_zeroOnePart`: the
  zeros are uniformly separated for the rescaled distance, by uniqueness in the chart centred at
  a zero and the comparison of distances of `RescaledChart.lean`
  (`RescaledUnitaryCharts.exists_norm_lt_symm_eq_of_rescaledEDist_lt`), and every point where
  `∂̄ (s k)` dominates is close to one, by `eventually_forall_rescaledDist_symm_le`.
* `IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`: Giroux's Lemma 15.
  If `s` is uniformly transverse in the sense of `∂` with constant `η > 0` and `κ > 0`, there
  is `ρ₁ > 0` such that for every `ρ > 0` and `k` large the zeros of `∂ (s k)` form a finite
  set whose distinct points are at rescaled distance at least `2 * ρ₁`, and every point where
  `κ * ‖∂ (s k)‖ ≤ ‖∂̄ (s k)‖` is at rescaled distance less than `ρ` from one of them. The
  inverse function theorem, with the two estimates above, gives a zero near such a point, and
  its uniqueness clause in the chart centred at a zero separates the zeros; the counting of
  `AsymptoticallyHolomorphic/SeparatedNet.lean` (`finite_of_le_rescaledDist`) gives finiteness.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
-/

public section

open scoped Manifold ContDiff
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

section Compact

variable [FiniteDimensional ℝ E] [CompactSpace M] [∀ y, Nonempty (P y)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **The reading of `∂ s` at the centre, where `∂̄ s` dominates.** Let `M` be compact, with the
metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form and `ρ₀ > 0`. For an
asymptotically holomorphic sequence `s` there is a constant `C` such that, for `k` large, at
every point `y` and for every `κ > 0` with `κ * ‖∂ (s k)‖ ≤ ‖∂̄ (s k)‖` at `y`, the reading of
`∂ (s k)` in the chart centred at `y` has norm at most `κ⁻¹ * C * k ^ (-1/2)` at `0`. -/
theorem IsAsymptoticallyHolomorphic.exists_norm_delReading_zero_le
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M) {κ : ℝ}, 0 < κ →
      κ * ‖J.oneZeroPart (powerConnection α k (s k) y)‖ ≤
          ‖J.zeroOnePart (powerConnection α k (s k) y)‖ →
        ‖D.delReading k y (s k) 0‖ ≤ κ⁻¹ * C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := D.exists_rpow_mul_norm_zeroOnePart_powerConnection_le hJ hα hρ₀ hs
  refine ⟨C, ?_⟩
  filter_upwards [hC, ((D.isAsymptoticallyHolomorphic_def s).1 hs).1,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0] with k hCk hsk hk hk0 y κ hκ hy
  rw [D.norm_delReading_zero hg hα hρ₀ hk hk0 ((hsk y).1.differentiableAt (by simp))]
  set a := (2 * Real.pi * k) ^ (-1 / 2 : ℝ)
  have : 0 ≤ a := by positivity
  calc a * ‖J.oneZeroPart (powerConnection α k (s k) y)‖
      = κ⁻¹ * (a * (κ * ‖J.oneZeroPart (powerConnection α k (s k) y)‖)) := by
        field_simp
    _ ≤ κ⁻¹ * (a * ‖J.zeroOnePart (powerConnection α k (s k) y)‖) := by gcongr
    _ ≤ κ⁻¹ * (C * (k : ℝ) ^ (-1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left (hCk y) (inv_nonneg.2 hκ.le)
    _ = κ⁻¹ * C * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring

/-- **Where `∂̄ s` dominates, the derivative of the reading of `∂ s` is bounded below.** Under
the hypotheses of `IsAsymptoticallyHolomorphic.exists_norm_delReading_zero_le`, if `s` is
uniformly transverse in the sense of `∂` with constant `η > 0` and `κ > 0`, then for `k` large,
at every point `y` where `κ * ‖∂ (s k)‖ ≤ ‖∂̄ (s k)‖`, the derivative at `0` of the reading of
`∂ (s k)` in the chart centred at `y` satisfies `η * ‖v‖ ≤ ‖fderiv ℝ u 0 v‖` for every `v`. -/
theorem IsUniformlyTransverseDel.eventually_mul_norm_le_norm_fderiv_delReading
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η κ : ℝ}
    (hη : 0 < η) (hκ : 0 < κ) {s : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : D.IsAsymptoticallyHolomorphic s) (ht : D.IsUniformlyTransverseDel η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      κ * ‖J.oneZeroPart (powerConnection α k (s k) y)‖ ≤
          ‖J.zeroOnePart (powerConnection α k (s k) y)‖ →
        ∀ v, η * ‖v‖ ≤ ‖fderiv ℝ (D.delReading k y (s k)) 0 v‖ := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    refine Filter.Eventually.of_forall fun k y _ v ↦ ?_
    simp [Subsingleton.elim v 0]
  | inr _ =>
    obtain ⟨C, hC⟩ := IsAsymptoticallyHolomorphic.exists_norm_delReading_zero_le D hg hJ hα hρ₀ hs
    filter_upwards [hC, (D.isUniformlyTransverseDel_def).1 ht,
      Real.eventually_mul_rpow_neg_half_lt (κ⁻¹ * C) hη] with k hCk htk hsmall y hy
    exact (D.le_delTransversalityQuantity_iff k (s k) y).1 (htk y)
      ((hCk y hκ hy).trans_lt hsmall)

end Compact

/-- **The derivative of the reading of `∂ s` is uniformly Lipschitz on the unit ball.** Let `M`
be a Hausdorff boundaryless manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair,
`α` a connection form and `ρ₀ > 0`. For an asymptotically holomorphic sequence `s` there is
`c > 0` such that, for `k` large, every centre `y` and every `z` in the closed unit ball, the
reading `u` of `∂ (s k)` in the chart centred at `y` is differentiable at `z` and
`‖fderiv ℝ u z - fderiv ℝ u 0‖ ≤ c * ‖z‖`. -/
theorem IsAsymptoticallyHolomorphic.exists_norm_fderiv_delReading_sub_le [T2Space M]
    [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M), ∀ z ∈ closedBall (0 : StdSpace ι) 1,
      DifferentiableAt ℝ (D.delReading k y (s k)) z ∧
        ‖fderiv ℝ (D.delReading k y (s k)) z - fderiv ℝ (D.delReading k y (s k)) 0‖ ≤
          c * ‖z‖ := by
  obtain ⟨B, hB0, hB⟩ :=
    IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀ hs 2 3
  obtain ⟨A, hA0, hA⟩ := D.exists_jetNormAt_delReading_le 2
  refine ⟨A * 9 * B + 1, by positivity, ?_⟩
  filter_upwards [hB, D.eventually_mem_ball_and_norm_chartPushforward_sub_lt_one hρ₀]
    with k hBk hk y
  set f := D.delReading k y (s k)
  -- On the ball of radius `2`, `f` is `C²` with second derivative at most `A * 9 * B`.
  have hf : ∀ z ∈ ball (0 : StdSpace ι) 2,
      ContDiffAt ℝ 2 f z ∧ ‖iteratedFDeriv ℝ 2 f z‖ ≤ (A * 9 * B).toNNReal := by
    intro z hz
    obtain ⟨hr, -, hj, -⟩ := hBk y z hz
    have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
    have hzk := (hk.2 y hz2.le).1
    have hr3 : ContDiffAt ℝ (2 + 1 : ℕ) (D.reading k y (s k)) z :=
      hr.of_le (by simp)
    refine ⟨D.contDiffAt_delReading (D.ball_subset_target hk.1 y hzk) hr3, ?_⟩
    have h9 : (1 + ‖z‖) ^ 2 ≤ 9 := by nlinarith [norm_nonneg z]
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    calc ‖iteratedFDeriv ℝ 2 f z‖ ≤ jetNormAt ℝ 2 f z :=
          norm_iteratedFDeriv_le_jetNormAt le_rfl f z
      _ ≤ A * (1 + ‖z‖) ^ 2 * jetNormAt ℝ (2 + 1) (D.reading k y (s k)) z :=
          hA hk.1 y (s k) hzk hr3
      _ ≤ A * 9 * B := by
          have := jetNormAt_nonneg (𝕜 := ℝ) (2 + 1) (D.reading k y (s k)) z
          gcongr
  intro z hz
  have hz2 : z ∈ ball (0 : StdSpace ι) 2 := closedBall_subset_ball (by norm_num) hz
  refine ⟨(hf z hz2).1.differentiableAt (by norm_num), ?_⟩
  have hL := (convex_ball (0 : StdSpace ι) 2).holderOnWith_fderiv_of_norm_iteratedFDeriv_two_le
    (α := 1) le_rfl subset_rfl (fun w hw ↦ (hf w hw).1) (fun w hw ↦ (hf w hw).2)
  have h := hL.dist_le hz2 (mem_ball_self two_pos)
  simp [dist_eq_norm] at h
  refine h.trans ?_
  rw [max_eq_left (by positivity)]
  gcongr
  linarith

section Lemma15

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [I.Boundaryless]
  [PreconnectedSpace M] [∀ y, Nonempty (P y)] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
  (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η κ : ℝ}
  (hη : 0 < η) (hκ : 0 < κ) {s : ∀ k : ℕ, Π y, PowerBundle P k y}
  (hs : D.IsAsymptoticallyHolomorphic s) (ht : D.IsUniformlyTransverseDel η s)

include hg hJ hα hρ₀ hη hκ hs ht

omit [PreconnectedSpace M] in
/-- **A unique zero of `∂ s` in the chart centred at a point where `∂̄ s` dominates.** Under the
hypotheses of `IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`, there is
a radius `0 < r ≤ 1` such that, for `k` large, at every point `x` where
`κ * ‖∂ (s k)‖ ≤ ‖∂̄ (s k)‖` and the reading `u` of `∂ (s k)` in the chart centred at `x` has
`‖u 0‖ ≤ η * r / 2`, there is `z` with `‖z‖ ≤ 2 * η⁻¹ * ‖u 0‖` at which `∂ (s k)` vanishes at
`(D.chart k x).symm z`, and `z` is the only point of the closed ball of radius `r` with this
property. -/
theorem IsUniformlyTransverseDel.exists_eventually_oneZeroPart_chart_symm_eq_zero :
    ∃ r > 0, r ≤ 1 ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      κ * ‖J.oneZeroPart (powerConnection α k (s k) x)‖ ≤
          ‖J.zeroOnePart (powerConnection α k (s k) x)‖ →
        ‖D.delReading k x (s k) 0‖ ≤ η * r / 2 →
        ∃ z ∈ closedBall (0 : StdSpace ι) (2 * η⁻¹ * ‖D.delReading k x (s k) 0‖),
          J.oneZeroPart (powerConnection α k (s k) ((D.chart k x).symm z)) = 0 ∧
            ∀ w ∈ closedBall (0 : StdSpace ι) r,
              J.oneZeroPart (powerConnection α k (s k) ((D.chart k x).symm w)) = 0 → w = z := by
  obtain ⟨c, hc, hcL⟩ :=
    IsAsymptoticallyHolomorphic.exists_norm_fderiv_delReading_sub_le D hg hJ hα hρ₀ hs
  obtain ⟨B, -, hB⟩ := IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀ hs 2 0
  set r := min 1 (η / (2 * c))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hcr : c * r ≤ η := by
    calc c * r ≤ c * (η / (2 * c)) := by gcongr; exact min_le_right _ _
      _ = η / 2 := by field_simp
      _ ≤ η := by linarith
  have hEF : Module.finrank ℝ (StdSpace ι) = Module.finrank ℝ (EuclideanSpace ℂ ι) :=
    (complexToRealEuclideanIsometry ι).toLinearEquiv.finrank_eq.symm
  refine ⟨r, lt_min one_pos (by positivity), hr1, ?_⟩
  filter_upwards [hcL, IsUniformlyTransverseDel.eventually_mul_norm_le_norm_fderiv_delReading D hg
      hJ hα hρ₀ hη hκ hs ht, hB, D.eventually_mem_ball_and_norm_chartPushforward_sub_lt_one hρ₀]
    with k hLk hDk hBk hJk x hx h0
  -- On the unit ball, the zeros of the reading of `∂ (s k)` are those of `∂ (s k)`.
  have hzero (z : StdSpace ι) (hz : z ∈ closedBall (0 : StdSpace ι) r) :
      D.delReading k x (s k) z = 0 ↔
        J.oneZeroPart (powerConnection α k (s k) ((D.chart k x).symm z)) = 0 := by
    have hz2 : ‖z‖ ≤ 2 := (mem_closedBall_zero_iff.1 hz).trans (hr1.trans one_le_two)
    have hz1 := mem_closedBall_zero_iff.1 hz
    exact D.delReading_eq_zero_iff hα hJk.1 (hJk.2 x hz2).1
      ((hBk x z (mem_ball_zero_iff.2 (by linarith))).1.differentiableAt (by simp)) (hJk.2 x hz2).2
  obtain ⟨z, hz, hz0, huniq⟩ :=
    exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq hEF hc.le hη
      (hDk x hx) (fun z hz ↦ (hLk x z (closedBall_subset_closedBall hr1 hz)).1)
      (fun z hz ↦ by
        rw [sub_zero]
        exact (hLk x z (closedBall_subset_closedBall hr1 hz)).2) h0 hcr
  have hzr : z ∈ closedBall (0 : StdSpace ι) r := by
    refine closedBall_subset_closedBall ?_ hz
    calc 2 * η⁻¹ * ‖D.delReading k x (s k) 0‖ ≤ 2 * η⁻¹ * (η * r / 2) := by gcongr
      _ = r := by field_simp
  exact ⟨z, hz, (hzero z hzr).1 hz0, fun w hw hw0 ↦ huniq w hw ((hzero w hw).2 hw0)⟩

omit hκ in
/-- **The zeros of `∂ s` are uniformly separated.** Under the hypotheses of
`IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`, there is `ρ₁ > 0` such
that, for `k` large, distinct zeros of `∂ (s k)` are at rescaled distance at least `2 * ρ₁`. -/
theorem IsUniformlyTransverseDel.exists_eventually_le_rescaledDist_of_oneZeroPart_eq_zero :
    ∃ ρ₁ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a b,
      J.oneZeroPart (powerConnection α k (s k) a) = 0 →
        J.oneZeroPart (powerConnection α k (s k) b) = 0 → a ≠ b →
          2 * ρ₁ ≤ rescaledDist I k a b := by
  obtain ⟨r, hr, -, hU⟩ :=
    IsUniformlyTransverseDel.exists_eventually_oneZeroPart_chart_symm_eq_zero D hg hJ hα hρ₀ hη
      one_pos hs ht
  obtain ⟨ρc, hρc, hρc₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  have hsqrt : Filter.Tendsto (fun k : ℕ ↦ √(k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨r / 4, by positivity, ?_⟩
  filter_upwards [hU, hsqrt.eventually_ge_atTop (r / ρc), Filter.eventually_ge_atTop k₀,
    ((D.isAsymptoticallyHolomorphic_def s).1 hs).1, Filter.eventually_ne_atTop 0]
    with k hUk hsqk hk₀ hsk hk0 a b ha hb hab
  by_contra hlt
  rw [not_le] at hlt
  -- `b` lies in the image of the ball of radius `r` of the chart centred at `a`.
  have hR : 2 * (r / 4) ≤ (√2)⁻¹ * (ρc * √k) := by
    have h1 : r ≤ ρc * √k := by
      rw [mul_comm]
      exact (div_le_iff₀ hρc).1 hsqk
    have h3 : (2 : ℝ)⁻¹ ≤ (√2)⁻¹ := inv_anti₀ (by positivity) h2
    nlinarith
  obtain ⟨z, hz, rfl⟩ := D.exists_norm_lt_symm_eq_of_rescaledEDist_lt hg hρc₀ hk₀ a
    (hcmp hk₀ a) hR
    (by rwa [← ofReal_rescaledDist, ENNReal.ofReal_lt_ofReal_iff (by positivity)])
  have hzr : z ∈ closedBall (0 : StdSpace ι) r := mem_closedBall_zero_iff.2 (by nlinarith)
  -- In that chart, `0` is the only point of the ball where `∂ (s k)` vanishes.
  have h0 : ‖D.delReading k a (s k) 0‖ = 0 := by
    rw [D.norm_delReading_zero hg hα hρ₀ hk₀ hk0 ((hsk a).1.differentiableAt (by simp)), ha,
      ContinuousLinearMap.opNorm_zero, mul_zero]
  obtain ⟨w, -, -, huniq⟩ := hUk a (by
    rw [ha, ContinuousLinearMap.opNorm_zero, mul_zero]
    exact ContinuousLinearMap.opNorm_nonneg _) (by rw [h0]; positivity)
  have hz0 : z = 0 := (huniq z hzr hb).trans
    (huniq 0 (mem_closedBall_self hr.le) (by rwa [D.chart_symm_zero hk₀])).symm
  exact hab (by rw [hz0, D.chart_symm_zero hk₀])

omit [PreconnectedSpace M] in
/-- **A zero of `∂ s` near every point where `∂̄ s` dominates.** Under the hypotheses of
`IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`, for every `ρ > 0` and
`k` large, every point `y` where `κ * ‖∂ (s k)‖ ≤ ‖∂̄ (s k)‖` is at rescaled distance less than
`ρ` from a zero of `∂ (s k)`. -/
theorem IsUniformlyTransverseDel.eventually_exists_rescaledDist_lt_of_le_norm_zeroOnePart
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y, κ * ‖J.oneZeroPart (powerConnection α k (s k) y)‖ ≤
        ‖J.zeroOnePart (powerConnection α k (s k) y)‖ →
      ∃ a, J.oneZeroPart (powerConnection α k (s k) a) = 0 ∧ rescaledDist I k a y < ρ := by
  obtain ⟨r, hr, hr1, hU⟩ :=
    IsUniformlyTransverseDel.exists_eventually_oneZeroPart_chart_symm_eq_zero D hg hJ hα hρ₀ hη
      hκ hs ht
  obtain ⟨C, hC⟩ := IsAsymptoticallyHolomorphic.exists_norm_delReading_zero_le D hg hJ hα hρ₀ hs
  have h32 : √(3 / 2 : ℝ) ≤ 5 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  filter_upwards [hU, hC, D.eventually_forall_rescaledDist_symm_le hg hρ₀ 2,
    Real.eventually_mul_rpow_neg_half_lt (κ⁻¹ * C)
      (lt_min (by positivity : 0 < η * r / 2) (by positivity : 0 < η * ρ / 3))]
    with k hUk hCk hdk hsmall y hy
  have hu := (hCk y hκ hy).trans_lt hsmall
  obtain ⟨z, hz, hz0, -⟩ := hUk y hy (hu.le.trans (min_le_left _ _))
  -- The zero is at chart distance less than `2 * ρ / 3` from the centre.
  have hηz : η * ‖z‖ ≤ 2 * ‖D.delReading k y (s k) 0‖ := by
    calc η * ‖z‖ ≤ η * (2 * η⁻¹ * ‖D.delReading k y (s k) 0‖) := by
          gcongr
          exact mem_closedBall_zero_iff.1 hz
      _ = 2 * ‖D.delReading k y (s k) 0‖ := by field_simp
  have hu1 := hu.trans_le (min_le_left _ _)
  have hu2 := hu.trans_le (min_le_right _ _)
  have hzr : ‖z‖ ≤ r := le_of_mul_le_mul_left (by linarith) hη
  have hzρ : ‖z‖ < 2 * ρ / 3 := lt_of_mul_lt_mul_left (by linarith) hη.le
  refine ⟨(D.chart k y).symm z, hz0, ?_⟩
  rw [rescaledDist_comm]
  refine (hdk y z (mem_ball_zero_iff.2 (by linarith))).trans_lt ?_
  nlinarith [norm_nonneg z, Real.sqrt_nonneg (3 / 2 : ℝ)]

/-- **Giroux's Lemma 15: the zeros of `∂ s`.** Let `M` be closed, Hausdorff and preconnected,
with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form and
`ρ₀ > 0`. Let `s` be asymptotically holomorphic and uniformly transverse in the sense of `∂`
with constant `η > 0`, and let `κ > 0`. There is `ρ₁ > 0` such that, for every `ρ > 0` and
all large `k`, the zero set of the `(1,0)`-part `∂ (s k)` of `D_k (s k)` is finite, its
distinct points are at rescaled distance `rescaledDist I k` at least `2 * ρ₁`, and every point
`y` where `κ * ‖∂ (s k)‖ ≤ ‖∂̄ (s k)‖` is at rescaled distance less than `ρ` from a zero. -/
theorem IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart :
    ∃ ρ₁ > 0, ∀ ρ > 0, ∀ᶠ k : ℕ in Filter.atTop,
      {a | J.oneZeroPart (powerConnection α k (s k) a) = 0}.Finite ∧
      (∀ a b, J.oneZeroPart (powerConnection α k (s k) a) = 0 →
        J.oneZeroPart (powerConnection α k (s k) b) = 0 → a ≠ b →
        2 * ρ₁ ≤ rescaledDist I k a b) ∧
      ∀ y, κ * ‖J.oneZeroPart (powerConnection α k (s k) y)‖ ≤
          ‖J.zeroOnePart (powerConnection α k (s k) y)‖ →
        ∃ a, J.oneZeroPart (powerConnection α k (s k) a) = 0 ∧
          rescaledDist I k a y < ρ := by
  obtain ⟨ρ₁, hρ₁, hsep⟩ :=
    IsUniformlyTransverseDel.exists_eventually_le_rescaledDist_of_oneZeroPart_eq_zero D hg hJ hα
      hρ₀ hη hs ht
  refine ⟨ρ₁, hρ₁, fun ρ hρ ↦ ?_⟩
  filter_upwards [hsep,
    IsUniformlyTransverseDel.eventually_exists_rescaledDist_lt_of_le_norm_zeroOnePart D hg hJ hα
      hρ₀ hη hκ hs ht hρ, Filter.eventually_ge_atTop (max k₀ 1)]
    with k hsepk hnear hk
  exact ⟨D.finite_of_le_rescaledDist hg hρ₀ (by positivity) hk fun a ha b hb hab ↦
    hsepk a b ha hb hab, hsepk, hnear⟩

end Lemma15

end RescaledUnitaryCharts

end SymplecticGeometry

end
