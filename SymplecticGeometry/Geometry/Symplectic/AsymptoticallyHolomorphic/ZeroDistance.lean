/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange

/-!
# Points where an asymptotically holomorphic section is large are far from its zeros

Let `s` be an asymptotically holomorphic sequence of sections for rescaled unitary charts `D`
(`SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`). Its `1`-jet bounds,
uniform in `k` and in the centre, give a radius `R > 0` such that, for `k` large, the reading of
`s k` in the chart centred at a point `a` with `η ≤ ‖s k a‖` has norm at least `η / 2` on the
ball of radius `R`
(`RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading`).
A point `b` at small rescaled distance from `a` reads in that chart as a vector of small norm
(`SymplecticGeometry.RescaledUnitaryCharts.mem_source_and_norm_le_of_rescaledEDist_le`), so it
cannot be a zero of `s k`. Hence a lower bound `η` on `‖s k a‖` keeps `a` at rescaled distance at
least a constant `c > 0` from every zero of `s k`, for `k` large.

## Main results

* `RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.exists_eventually_le_rescaledDist_of_le_norm`:
  for every `η > 0` there is `c > 0` such that, for `k` large, `c ≤ d_k(a, b)` whenever
  `η ≤ ‖s k a‖` and `s k b = 0`.
* `RescaledUnitaryCharts.exists_eventually_le_rescaledDist_of_le_norm_prod`: the same for a pair
  of asymptotically holomorphic sequences, with the norm of the pair, which is the larger of the
  two norms.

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
  obtain ⟨R, hR, hR'⟩ :=
    hs.exists_eventually_half_le_norm_reading D hg hJ hα hρ₀ hη
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  refine ⟨R / 2, half_pos hR, ?_⟩
  filter_upwards [hR', Real.eventually_lt_mul_sqrt (√2 * (R / 2)) hρ₁,
    Filter.eventually_ge_atTop k₀] with k hRk hkρ hk a b ha hb
  by_contra! hab
  -- `b` reads as a point of the ball of radius `R` in the chart centred at `a`.
  have hrρ : rescaledDist I k a b < (√2)⁻¹ * (ρ₁ * √k) := by
    rw [lt_inv_mul_iff₀ (by positivity)]
    calc √2 * rescaledDist I k a b < √2 * (R / 2) := by gcongr
      _ < ρ₁ * √k := hkρ
  obtain ⟨hbs, hzn⟩ := D.mem_source_and_norm_le_of_rescaledEDist_le hg hρ₁₀ hk a (hcmp hk a)
    (rescaledDist_nonneg I k a b) hrρ (by rw [ofReal_rescaledDist, rescaledEDist_comm])
  have hzR : D.chart k a b ∈ ball (0 : StdSpace ι) R := by
    rw [mem_ball_zero_iff]
    calc ‖D.chart k a b‖ ≤ √2 * rescaledDist I k a b := hzn
      _ < 2 * (R / 2) := by nlinarith [rescaledDist_nonneg I k a b, Real.sqrt_nonneg 2]
      _ = R := by ring
  -- There the reading has norm at least `η / 2`, but it is `‖s k b‖ = 0`.
  have := hRk a ha _ hzR
  rw [D.norm_reading, PartialDiffeomorph.symm_toPartialEquiv, (D.chart k a).left_inv hbs, hb,
    norm_zero] at this
  linarith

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

end RescaledUnitaryCharts

end SymplecticGeometry

end
