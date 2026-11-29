/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic

/-!
# Critical points of the pencil quotient

This file is about the critical points of the pencil quotient
`SymplecticGeometry.pencilQuotient k (s k)` of a pair `s = (s⁰, s¹)` of asymptotically
holomorphic sequences of sections. It bounds `∂̄` of the quotient where the pair
is not small and its first component carries a fixed share of its norm.

## Main result

* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_zeroOnePart_pencilQuotient_le`: for a
  pair of asymptotically holomorphic sequences and `η > 0`, there is `C` such that for `k` large,
  at every point `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the rescaled `∂̄` of the pencil
  quotient, `(2π k)^(-1/2) * ‖J.dbarFunction (pencilQuotient k (s k)) y‖`, is at most
  `C * k ^ (-1/2)`.

## Proof of the bound

Write `f⁰`, `f¹` for the readings of the components in the chart centred at `y` and `q` for the
reading of the pencil quotient, so that `q * f⁰ = f¹` near the centre, where `f⁰` does not vanish.
The Leibniz rule `SymplecticGeometry.RescaledUnitaryCharts.dbarReading_fun_smul` for the
`∂̄` readings (the connection terms of the two components cancel in the quotient) gives, at the
centre, `f⁰(0) • ∂̄q(0) = ∂̄f¹(0) - q(0) • ∂̄f⁰(0)`. The `∂̄` readings at the centre are
`O(k^(-1/2))` by asymptotic holomorphy, `|q(0)| = ‖s¹ y‖ / ‖s⁰ y‖ ≤ 2` and
`|f⁰(0)| = ‖s⁰ y‖ ≥ η / 4`, so `∂̄q(0)` is `O(k^(-1/2))`. The norm of `∂̄q(0)` is
`(2π k)^(-1/2)` times the operator norm of `∂̄` of the pencil quotient at `y`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_dbarFun_comp_chart_symm_zero`), which gives
the bound.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff Topology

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

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The `∂̄` of the pencil quotient is `O(k^(-1/2))` where the first component dominates.**
Let the metric of `M` be `g(u, w) = σ(u, J w)`, and let `s = (s⁰, s¹)` be a pair of
asymptotically holomorphic sequences of sections and `η > 0`. There is a constant `C` such that,
for `k` large, at every point `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the rescaled
operator norm `(2π k)^(-1/2) * ‖J.dbarFunction (pencilQuotient k (s k)) y‖` of `∂̄` of the
pencil quotient is at most `C * k ^ (-1/2)`. -/
theorem exists_norm_zeroOnePart_pencilQuotient_le
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {η : ℝ} (hη : 0 < η) {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.dbarFunction (pencilQuotient k (s k)) y‖ ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [isAsymptoticallyHolomorphic_def] at hs₀ hs₁
  obtain ⟨C₀, hC₀⟩ := hs₀.2 0
  obtain ⟨C₁, hC₁⟩ := hs₁.2 0
  refine ⟨4 * (C₁ + 2 * C₀) / η, ?_⟩
  filter_upwards [hs₀.1, hs₁.1, hC₀, hC₁, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0] with k h₀ h₁ hk₀ hk₁ hk hk0 y hy hy₁
  set f₀ := D.reading k y (fun y ↦ (s k y).1)
  set f₁ := D.reading k y (fun y ↦ (s k y).2)
  set q := D.quotientReading k y (s k)
  have hx := D.chart_symm_zero hk y
  have hd₀ : DifferentiableAt ℝ f₀ 0 := ((h₀ y).1.differentiableAt (by simp))
  have hd₁ : DifferentiableAt ℝ f₁ 0 := ((h₁ y).1.differentiableAt (by simp))
  -- The first component is at least `η / 4` at `y`.
  have hf₀ : ‖f₀ 0‖ = ‖(s k y).1‖ := by rw [norm_reading, hx]
  have hη₀ : η / 4 ≤ ‖f₀ 0‖ := by rw [hf₀]; linarith
  have hne : f₀ 0 ≠ 0 := norm_pos_iff.1 (by linarith)
  have hq : DifferentiableAt ℝ q 0 := D.differentiableAt_quotientReading hd₀ hd₁ hne
  have hgw (w : StdSpace ι) : pencilQuotient k (s k) ((D.chart k y).symm w) = q w :=
    (D.quotientReading_eq_pencilQuotient k y (s k) w).symm
  have hqd : DifferentiableAt ℝ (fun w ↦ pencilQuotient k (s k) ((D.chart k y).symm w)) 0 := by
    simpa only [hgw] using hq
  -- The pencil quotient is differentiable at `y`, as its reading is at the centre.
  have hp : MDifferentiableAt I 𝓘(ℝ, ℂ) (pencilQuotient k (s k)) y := by
    have hz := D.zero_mem_chart_target hk y
    have hy : (D.chart k y).symm 0 ∈ (D.chart k y).source := (D.chart k y).map_target hz
    have hev : q ∘ D.chart k y =ᶠ[𝓝 ((D.chart k y).symm 0)] pencilQuotient k (s k) := by
      filter_upwards [(D.chart k y).open_source.mem_nhds hy] with y' hy'
      rw [Function.comp_apply, ← hgw]
      exact congrArg (pencilQuotient k (s k)) ((D.chart k y).left_inv hy')
    have hq' : DifferentiableAt ℝ q (D.chart k y ((D.chart k y).symm 0)) := by
      convert hq using 1
      exact (D.chart k y).right_inv hz
    rw [← hx]
    exact (hq'.mdifferentiableAt.comp _
      ((D.chart k y).mdifferentiableAt (by simp) hy)).congr_of_eventuallyEq hev.symm
  -- Near the centre, the reading of `q • s⁰` is that of `s¹`.
  have hqw (w : StdSpace ι) : q w = f₁ w / f₀ w := D.quotientReading_def k y (s k) w
  have hev : D.reading k y (fun y' ↦ pencilQuotient k (s k) y' • (s k y').1) =ᶠ[𝓝 0] f₁ := by
    filter_upwards [hd₀.continuousAt.eventually_ne hne] with w hw
    rw [reading_fun_smul]
    dsimp only
    rw [hgw, hqw, smul_eq_mul, div_mul_cancel₀ _ hw]
  -- The Leibniz rule at the centre.
  have hL := D.dbarReading_fun_smul (g := pencilQuotient k (s k)) (s := fun y ↦ (s k y).1)
    (z := 0) hqd hd₀
  rw [D.dbarReading_congr_of_eventuallyEq hev] at hL
  set dq := D.dbarFun k y (fun w ↦ pencilQuotient k (s k) ((D.chart k y).symm w)) 0
  have hL' : f₀ 0 • dq =
      D.dbarReading k y (fun y ↦ (s k y).2) 0 -
        q 0 • D.dbarReading k y (fun y ↦ (s k y).1) 0 := by
    rw [hL, hgw]
    abel
  -- The bounds on the `∂̄` readings and on the quotient at the centre.
  have hb₀ : ‖D.dbarReading k y (fun y ↦ (s k y).1) 0‖ ≤ C₀ * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    have := (hk₀ y).2
    rwa [dbarJetNorm_def, jetNormAt_zero] at this
  have hb₁ : ‖D.dbarReading k y (fun y ↦ (s k y).2) 0‖ ≤ C₁ * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    have := (hk₁ y).2
    rwa [dbarJetNorm_def, jetNormAt_zero] at this
  have hq0 : ‖q 0‖ ≤ 2 := by
    rw [← hgw, hx, norm_pencilQuotient,
      div_le_iff₀ (by rw [← hf₀]; linarith)]
    exact (norm_snd_le (s k y)).trans hy₁
  set B := (C₁ + 2 * C₀) * (k : ℝ) ^ (-1 / 2 : ℝ)
  have hB : ‖f₀ 0‖ * ‖dq‖ ≤ B := by
    rw [← norm_smul, hL']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have : ‖q 0‖ * ‖D.dbarReading k y (fun y ↦ (s k y).1) 0‖ ≤
        2 * (C₀ * (k : ℝ) ^ (-1 / 2 : ℝ)) :=
      mul_le_mul hq0 hb₀ (norm_nonneg _) zero_le_two
    simp only [B]
    linarith
  rw [← D.norm_dbarFun_comp_chart_symm_zero hg hk hk0 hp]
  calc ‖dq‖ ≤ B / (η / 4) := by
        rw [le_div_iff₀ (by positivity)]
        calc ‖dq‖ * (η / 4) ≤ ‖dq‖ * ‖f₀ 0‖ := by gcongr
          _ ≤ B := by rw [mul_comm]; exact hB
    _ = 4 * (C₁ + 2 * C₀) / η * (k : ℝ) ^ (-1 / 2 : ℝ) := by
        simp only [B]
        field_simp

end RescaledUnitaryCharts

end SymplecticGeometry

end
