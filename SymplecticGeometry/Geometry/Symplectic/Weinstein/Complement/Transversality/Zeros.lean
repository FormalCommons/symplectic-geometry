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

/-!
# Zeros of `∂ s`: local estimates

Let `s` be an asymptotically holomorphic sequence of sections for rescaled unitary charts `D`
(`SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`), and let
`u = D.delReading k y (s k)` be the reading of `∂ (s k)` in the chart centred at `y`. This file
proves the two estimates on `u` from which Giroux's Lemma 15 follows by the quantitative inverse
function theorem of `Analysis/Calculus/InverseFunctionTheorem/ZeroInBall.lean`
(`SymplecticGeometry.exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq`).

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

end RescaledUnitaryCharts

end SymplecticGeometry

end
