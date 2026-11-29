/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# Critical points of the pencil quotient

This file is about the critical points of the pencil quotient
`SymplecticGeometry.pencilQuotient k (s k)` of a pair `s = (s⁰, s¹)` of asymptotically
holomorphic sequences of sections. It bounds `∂̄` of the quotient where the pair
is not small and its first component carries a fixed share of its norm.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.norm_dbarFun_quotientReading_zero`: at the centre of
  the chart centred at `x`, the `∂̄` on the chart `SymplecticGeometry.RescaledUnitaryCharts.dbarFun`
  of the reading of the pencil quotient has norm `(2π k)^(-1/2)` times the operator norm of `∂̄`
  of the pencil quotient at `x`, `J.dbarFunction (pencilQuotient k s) x`. This is the
  counterpart for `∂̄` of
  `SymplecticGeometry.RescaledUnitaryCharts.norm_quotientDelReading_zero`, with the same proof.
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
`|f⁰(0)| = ‖s⁰ y‖ ≥ η / 4`, so `∂̄q(0)` is `O(k^(-1/2))`, and
`norm_dbarFun_quotientReading_zero` carries this to `∂̄` of the pencil quotient.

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

/-- **`∂̄` of the pencil quotient at the centre of a chart.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`. For `k₀ ≤ k` with `k ≠ 0`, if the reading of the pencil quotient in the
chart centred at `x` is differentiable at `0`, then the `∂̄` on the chart of that reading at `0`
has norm `(2π k)^(-1/2)` times the operator norm of `∂̄` of the pencil quotient at `x`,
`J.dbarFunction (pencilQuotient k s) x`. -/
theorem norm_dbarFun_quotientReading_zero
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M} {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hf : DifferentiableAt ℝ (D.quotientReading k x s) 0) :
    ‖D.dbarFun k x (D.quotientReading k x s) 0‖ =
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.dbarFunction (pencilQuotient k s) x‖ := by
  set f := D.quotientReading k x s
  have hz := D.zero_mem_chart_target hk x
  have hx := D.chart_symm_zero hk x
  -- `Φ` is the derivative of the inverse chart at the centre, a map into `T_x M`.
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : StdSpace ι →L[ℝ] TangentSpace I x,
      Φ = mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm 0 := ⟨_, rfl⟩
  -- The derivative of the pencil quotient at `x`, after `Φ`, is `df_0`.
  have hd (u : StdSpace ι) : mvfderiv I (pencilQuotient k s) x (Φ u) = fderiv ℝ f 0 u := by
    have h := D.fderiv_quotientReading hz hf
    rw [hx] at h
    rw [mvfderiv_apply_eq_mfderiv_apply, hΦ, h]
    -- `ContinuousLinearMap.comp_apply`; it does not rewrite here, since `Φ` and the derivative of
    -- the inverse chart differ in the base point of their tangent spaces.
    rfl
  -- At the centre, `Φ` carries `J₀` to `J`.
  have hJ (u : StdSpace ι) : J x (Φ u) = Φ (stdComplexStructure ι u) := by
    have h := J.mfderiv_symm_apply_chartPushforward_apply (D.chart k x) hz u
    rw [D.chartPushforward_zero hk x, hx] at h
    rw [hΦ]
    exact h.symm
  -- The derivative of the chart at its centre inverts `Φ`.
  have hinv (v : TangentSpace I x) : Φ (mvfderiv I (D.chart k x) x v) = v := by
    rw [hΦ]
    exact D.mfderiv_chart_symm_zero_apply_mvfderiv_apply hk x v
  have hη (u : StdSpace ι) :
      J.dbarFunction (pencilQuotient k s) x (Φ u) = D.dbarFun k x f 0 u := by
    rw [J.dbarFunction_apply, hJ, hd, hd, dbarFun_apply, D.chartPushforward_zero hk x]
    simp [smul_eq_mul]
  have h (v : TangentSpace I x) : ‖J.dbarFunction (pencilQuotient k s) x v‖ =
      ‖D.dbarFun k x f 0 (mvfderiv I (D.chart k x) x v)‖ := by
    rw [← hη, hinv]
  rw [D.rpow_mul_opNorm_eq_of_norm_apply_eq hg hk hk0 h]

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
  -- Near the centre, the reading of `q • s⁰` is that of `s¹`.
  have hgw (w : StdSpace ι) : pencilQuotient k (s k) ((D.chart k y).symm w) = q w :=
    (D.quotientReading_eq_pencilQuotient k y (s k) w).symm
  have hgq : (fun w ↦ pencilQuotient k (s k) ((D.chart k y).symm w)) = q := funext hgw
  have hqw (w : StdSpace ι) : q w = f₁ w / f₀ w := D.quotientReading_def k y (s k) w
  have hev : D.reading k y (fun y' ↦ pencilQuotient k (s k) y' • (s k y').1) =ᶠ[𝓝 0] f₁ := by
    filter_upwards [hd₀.continuousAt.eventually_ne hne] with w hw
    rw [reading_fun_smul]
    dsimp only
    rw [hgw, hqw, smul_eq_mul, div_mul_cancel₀ _ hw]
  -- The Leibniz rule at the centre.
  have hL := D.dbarReading_fun_smul (g := pencilQuotient k (s k)) (s := fun y ↦ (s k y).1)
    (z := 0) (hgq ▸ hq) hd₀
  rw [D.dbarReading_congr_of_eventuallyEq hev, hgq] at hL
  have hL' : f₀ 0 • D.dbarFun k y q 0 =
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
  have hB : ‖f₀ 0‖ * ‖D.dbarFun k y q 0‖ ≤ B := by
    rw [← norm_smul, hL']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have : ‖q 0‖ * ‖D.dbarReading k y (fun y ↦ (s k y).1) 0‖ ≤
        2 * (C₀ * (k : ℝ) ^ (-1 / 2 : ℝ)) :=
      mul_le_mul hq0 hb₀ (norm_nonneg _) zero_le_two
    simp only [B]
    linarith
  rw [← D.norm_dbarFun_quotientReading_zero hg hk hk0 hq]
  calc ‖D.dbarFun k y q 0‖ ≤ B / (η / 4) := by
        rw [le_div_iff₀ (by positivity)]
        calc ‖D.dbarFun k y q 0‖ * (η / 4) ≤ ‖D.dbarFun k y q 0‖ * ‖f₀ 0‖ := by gcongr
          _ ≤ B := by rw [mul_comm]; exact hB
    _ = 4 * (C₁ + 2 * C₀) / η * (k : ℝ) ^ (-1 / 2 : ℝ) := by
        simp only [B]
        field_simp

end RescaledUnitaryCharts

end SymplecticGeometry

end
