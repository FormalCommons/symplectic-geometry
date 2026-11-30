/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledDist
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance

/-!
# Points where an asymptotically holomorphic section is large are far from its zeros

Let `s` be an asymptotically holomorphic sequence of sections for rescaled unitary charts `D`
(`SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`). On the unit ball of
the chart centred at any point `y`, the norm of `s k` at the point read as `z` is within
`B * ‖z‖` of `‖s k y‖` for `k` large, with a constant `B` that does not depend on `k` or on
the centre (`IsAsymptoticallyHolomorphic.exists_eventually_abs_norm_chart_symm_sub_norm_le`).
A point `b` at small rescaled distance from `a` reads in the chart centred at `a` as a vector of
small norm, for `k` large
(`SymplecticGeometry.RescaledUnitaryCharts.eventually_exists_norm_le_symm_eq_of_rescaledDist_lt`).
So `‖s k a‖ - ‖s k b‖` is at most a constant times `d_k(a, b)` once `d_k(a, b)` is small, for `k`
large. Hence a lower bound `η` on `‖s k a‖` keeps `a` at rescaled distance at least a constant
`c > 0` from every zero of `s k`, for `k` large. Read at a zero `b` of `s k`, the same chart
estimate shows that `‖s k‖` is at most a constant times `r` on the chart ball of radius `r`
about `b`.

## Main results

* In the namespace `RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`,
  `exists_eventually_norm_sub_norm_le_mul_rescaledDist`: there are `L ≥ 0` and `δ > 0`
  such that, for `k` large, `‖s k a‖ - ‖s k b‖ ≤ L * d_k(a, b)` whenever `d_k(a, b) < δ`.
* `RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.exists_eventually_le_rescaledDist_of_le_norm`:
  for every `η > 0` there is `c > 0` such that, for `k` large, `c ≤ d_k(a, b)` whenever
  `η ≤ ‖s k a‖` and `s k b = 0`.
* `RescaledUnitaryCharts.exists_eventually_le_rescaledDist_of_le_norm_prod`: the same for a pair
  of asymptotically holomorphic sequences, with the norm of the pair, which is the larger of the
  two norms.
* In the namespace `RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`,
  `exists_eventually_norm_chart_symm_le_of_eq_zero`: for `k` large, `s k` has norm at most
  `C * r` on the closed chart ball of radius `r ≤ 1` about each zero of `s k`. It is
  `IsAsymptoticallyHolomorphic.exists_eventually_abs_norm_chart_symm_sub_norm_le` at a zero.
* `RescaledUnitaryCharts.exists_eventually_norm_chart_symm_le_of_eq_zero_prod`: the same for a
  pair of asymptotically holomorphic sequences, about each common zero of the pair.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
-/

public section

open scoped Manifold ContDiff
open TauCeti Bundle Metric

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

variable [T2Space M] [I.Boundaryless] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **The norm of an asymptotically holomorphic section is uniformly Lipschitz for `d_k`.** Let
`M` be a preconnected Hausdorff boundaryless manifold with the metric `g_J(u, w) = σ(u, J w)` of a
compatible pair, `α` a connection form, `ρ₀ > 0`, and `s` an asymptotically holomorphic sequence
of sections. There are `L ≥ 0` and `δ > 0` such that, for `k` large, any two points `a`, `b` at
rescaled distance `d_k(a, b) = √(2π k) · d_{g_J}(a, b)` less than `δ` satisfy
`‖s k a‖ - ‖s k b‖ ≤ L * d_k(a, b)`. -/
theorem IsAsymptoticallyHolomorphic.exists_eventually_norm_sub_norm_le_mul_rescaledDist
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ L ≥ 0, ∃ δ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a b : M, rescaledDist I k a b < δ →
      ‖s k a‖ - ‖s k b‖ ≤ L * rescaledDist I k a b := by
  obtain ⟨B, hB0, hB⟩ :=
    hs.exists_eventually_abs_norm_chart_symm_sub_norm_le D hg hJ hα hρ₀ 1
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  refine ⟨B * √2, mul_nonneg hB0 (Real.sqrt_nonneg 2), 1 / 2, one_half_pos, ?_⟩
  filter_upwards [hB, D.eventually_exists_norm_le_symm_eq_of_rescaledDist_lt hg hρ₀ (1 / 2)]
    with k hBk hzk a b hab
  -- `b` reads as a point `z` of the unit ball in the chart centred at `a`.
  obtain ⟨z, hzn, hzb⟩ := hzk a b hab
  have hz1 : z ∈ ball (0 : StdSpace ι) 1 :=
    mem_ball_zero_iff.2 (hzn.trans_lt (by nlinarith [Real.sqrt_nonneg 2]))
  have h := hBk a z hz1
  rw [hzb, abs_sub_comm] at h
  calc ‖s k a‖ - ‖s k b‖ ≤ B * ‖z‖ := (le_abs_self _).trans h
    _ ≤ B * (√2 * rescaledDist I k a b) := by gcongr
    _ = B * √2 * rescaledDist I k a b := by ring

/-- **Points where an asymptotically holomorphic section is large are far from its zeros.** Let
`M` be a preconnected Hausdorff boundaryless manifold with the metric `g_J(u, w) = σ(u, J w)` of a
compatible pair, `α` a connection form, `ρ₀ > 0`, and `s` an asymptotically holomorphic sequence
of sections. For every `η > 0` there is `c > 0` such that, for `k` large, every point `a` with
`η ≤ ‖s k a‖` is at rescaled distance `d_k = √(2π k) · d_{g_J}` at least `c` from every zero `b`
of `s k`. -/
theorem IsAsymptoticallyHolomorphic.exists_eventually_le_rescaledDist_of_le_norm
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a b : M, η ≤ ‖s k a‖ → s k b = 0 →
      c ≤ rescaledDist I k a b := by
  obtain ⟨L, hL, δ, hδ, h⟩ :=
    hs.exists_eventually_norm_sub_norm_le_mul_rescaledDist D hg hJ hα hρ₀
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨min δ (η / (L + 1)), lt_min hδ (div_pos hη hL1), ?_⟩
  filter_upwards [h] with k hk a b ha hb
  by_contra! hab
  have hle := hk a b (hab.trans_le (min_le_left _ _))
  rw [hb, norm_zero, sub_zero] at hle
  have hlt := hab.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ hL1] at hlt
  nlinarith [rescaledDist_nonneg I k a b]

/-- **Points where a pair of asymptotically holomorphic sections is large are far from its common
zeros.** Under the hypotheses of
`IsAsymptoticallyHolomorphic.exists_eventually_le_rescaledDist_of_le_norm`, let `s` be a sequence
of pairs of sections whose two components are asymptotically holomorphic. For every `η > 0` there
is `c > 0` such that, for `k` large, every point `a` with `η ≤ ‖s k a‖`, for the norm of the pair,
is at rescaled distance at least `c` from every common zero `b` of the two components of `s k`. -/
theorem exists_eventually_le_rescaledDist_of_le_norm_prod
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a b : M, η ≤ ‖s k a‖ → s k b = 0 →
      c ≤ rescaledDist I k a b := by
  obtain ⟨c₀, hc₀, h₀⟩ :=
    hs₀.exists_eventually_le_rescaledDist_of_le_norm D hg hJ hα hρ₀ hη
  obtain ⟨c₁, hc₁, h₁⟩ :=
    hs₁.exists_eventually_le_rescaledDist_of_le_norm D hg hJ hα hρ₀ hη
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, ?_⟩
  filter_upwards [h₀, h₁] with k hk₀ hk₁ a b ha hb
  rw [Prod.norm_def, le_max_iff] at ha
  rcases ha with ha | ha
  · exact (min_le_left _ _).trans (hk₀ a b ha (by rw [hb, Prod.fst_zero]))
  · exact (min_le_right _ _).trans (hk₁ a b ha (by rw [hb, Prod.snd_zero]))

omit [PreconnectedSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **An asymptotically holomorphic section is small near its zeros.** Let `M` be a Hausdorff
boundaryless manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form and `ρ₀ > 0`, and let `s` be an asymptotically holomorphic sequence of sections.
There is `C ≥ 0` such that, for `k` large, every zero `b` of `s k`, every `r ≤ 1` and every `z`
in the closed ball of radius `r`, `‖s k ((D.chart k b).symm z)‖ ≤ C * r`. -/
theorem IsAsymptoticallyHolomorphic.exists_eventually_norm_chart_symm_le_of_eq_zero
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ C ≥ 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s k b = 0 → ∀ r : ℝ, r ≤ 1 →
      ∀ z ∈ closedBall (0 : StdSpace ι) r, ‖s k ((D.chart k b).symm z)‖ ≤ C * r := by
  obtain ⟨A, hA, h⟩ := hs.exists_eventually_abs_norm_chart_symm_sub_norm_le D hg hJ hα hρ₀ 2
  refine ⟨A, hA, ?_⟩
  filter_upwards [h] with k h b hb r hr z hz
  have hz' := mem_closedBall_zero_iff.1 hz
  have e := h b z (mem_ball_zero_iff.2 (by linarith))
  rw [hb, norm_zero, sub_zero, abs_norm] at e
  exact e.trans (by gcongr)

omit [PreconnectedSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **An asymptotically holomorphic pair is small near its common zeros.** Under the hypotheses
of `IsAsymptoticallyHolomorphic.exists_eventually_norm_chart_symm_le_of_eq_zero`, let both
components of the pair `s` be asymptotically holomorphic. There is `C ≥ 0` such that, for `k`
large, every common zero `b` of the two components of `s k`, every `r ≤ 1` and every `z` in the
closed ball of radius `r`, `‖s k ((D.chart k b).symm z)‖ ≤ C * r`, for the norm of the pair. -/
theorem exists_eventually_norm_chart_symm_le_of_eq_zero_prod
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C ≥ 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s k b = 0 → ∀ r : ℝ, r ≤ 1 →
      ∀ z ∈ closedBall (0 : StdSpace ι) r, ‖s k ((D.chart k b).symm z)‖ ≤ C * r := by
  obtain ⟨C₀, hC₀, h₀⟩ := hs₀.exists_eventually_norm_chart_symm_le_of_eq_zero D hg hJ hα hρ₀
  obtain ⟨C₁, -, h₁⟩ := hs₁.exists_eventually_norm_chart_symm_le_of_eq_zero D hg hJ hα hρ₀
  refine ⟨max C₀ C₁, le_max_of_le_left hC₀, ?_⟩
  filter_upwards [h₀, h₁] with k h₀ h₁ b hb r hr z hz
  have hr0 : 0 ≤ r := nonneg_of_mem_closedBall hz
  rw [Prod.norm_def]
  exact max_le
    ((h₀ b (by rw [hb, Prod.fst_zero]) r hr z hz).trans (by gcongr; exact le_max_left _ _))
    ((h₁ b (by rw [hb, Prod.snd_zero]) r hr z hz).trans (by gcongr; exact le_max_right _ _))

end RescaledUnitaryCharts

end SymplecticGeometry

end
