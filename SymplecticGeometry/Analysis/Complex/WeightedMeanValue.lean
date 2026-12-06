/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import SymplecticGeometry.Analysis.Calculus.FDeriv.FirstOrderVanishing
import SymplecticGeometry.Analysis.Complex.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Pointwise bounds from a weighted `L²` bound near a compact set

Let `E` be a finite-dimensional complex normed space with an additive Haar measure `μ`, of complex
dimension `n`, let `s ⊆ E` be open and `Q ⊆ s` compact. Let `F₀` be `C²` on `s`, with complex
linear real derivative at the points of `Q`, and let `ρ ≥ 0` be `C²` on `s` and vanish on `Q`.
For `t` large, if `H` is holomorphic on `s` and the weighted integral
`∫⁻ y in s, ‖H y - F₀ y‖ₑ ^ 2 * e^{-t ρ y}` is at most `a`, then at every point of `Q` the
value and the real derivative of `H - F₀` are bounded, with squares at most
`A * (t ^ n * a + t⁻¹ ^ 2)` and `A * (t ^ (n + 1) * a + t⁻¹)` for a constant `A` that depends
neither on `t`, nor on `H`, nor on the point
(`IsCompact.exists_norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le`).

## The argument

At `z ∈ Q`, take the ball of radius `r = √(t⁻¹)` about `z`. Since `ρ` is quadratically small near
its zeros in `Q` (`IsCompact.exists_pos_le_mul_norm_sub_sq_of_nonneg`), `t * ρ` is bounded on that
ball, so the weight is bounded below there, and the average of `‖H - F₀‖ ^ 2` over the ball is at
most a constant times `t ^ n * a`, the ball having measure a constant times `r ^ (2 * n)`. The
function `F₀` is within `B * r ^ 2` of its affine Taylor polynomial on the ball, uniformly in `z`
(Tau Ceti's `IsCompact.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul`), and that polynomial is
holomorphic since the derivative of `F₀` at `z` is complex linear. The `L²` mean value and Cauchy
estimates for a holomorphic function compared with an almost affine one
(`DiffContOnCl.norm_sub_sq_le_setAverage_ball_of_norm_sub_affine_le` and
`DiffContOnCl.norm_fderiv_sub_sq_le_setAverage_ball_of_norm_sub_affine_le`) then give the two
bounds. This is the pointwise step of the approximation argument of Harvey and Wells.

The step on one ball is
`DiffContOnCl.norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le`: it takes any weight
`e^{-w}` with `w ≤ C` on the ball. Its first step, which bounds the unweighted integral by `e^C`
times the weighted one, is `MeasureTheory.setIntegral_norm_sq_le_exp_mul_of_setLIntegral_le`.

## References

* R. Harvey, R. O. Wells, *Holomorphic approximation and hyperfunction theory on a `C¹` totally
  real submanifold of a complex manifold*, Math. Ann. 197 (1972).
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, §2.2.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **An unweighted `L²` bound from a weighted one.** If `w ≤ C` on a measurable set `S`, so that
the weight `e^{-w}` is at least `e^{-C}` there, and the integral of `‖g‖ₑ ^ 2 * e^{-w}` over `S`
is at most `a ≥ 0`, then the integral of `‖g‖ ^ 2` over `S` is at most `e^C * a`. -/
theorem MeasureTheory.setIntegral_norm_sq_le_exp_mul_of_setLIntegral_le {α G : Type*}
    [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup G] {g : α → G} {w : α → ℝ}
    {S : Set α} {C a : ℝ} (hS : MeasurableSet S) (ha : 0 ≤ a) (hw : ∀ y ∈ S, w y ≤ C)
    (hint : ∫⁻ y in S, ‖g y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-w y)) ∂ν ≤ ENNReal.ofReal a) :
    ∫ y in S, ‖g y‖ ^ 2 ∂ν ≤ Real.exp C * a := by
  by_cases hi : IntegrableOn (fun y ↦ ‖g y‖ ^ 2) S ν
  swap
  · rw [integral_undef hi]
    positivity
  have hpt : ∀ y ∈ S, ‖g y‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp C) *
      (‖g y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-w y))) := fun y hy ↦ by
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine le_mul_of_one_le_right' ?_
    rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
    linarith [hw y hy]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ sq_nonneg _), ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc ∫⁻ y in S, ENNReal.ofReal (‖g y‖ ^ 2) ∂ν
      = ∫⁻ y in S, ‖g y‖ₑ ^ 2 ∂ν := by
        congr 1; ext y; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ∫⁻ y in S, ENNReal.ofReal (Real.exp C) *
          (‖g y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-w y))) ∂ν :=
        setLIntegral_mono' hS hpt
    _ = ENNReal.ofReal (Real.exp C) *
          ∫⁻ y in S, ‖g y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-w y)) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp C) * ENNReal.ofReal a := by gcongr

/-- **Pointwise bounds on one ball from a weighted `L²` bound.** Let `H` be complex differentiable
on `ball z r` and continuous on its closure, with `0 < r`, let `F₀` be continuous on
`closedBall z r` and within `B * r ^ 2` of the affine map `y ↦ F₀ z + L (y - z)` on `ball z r`,
and let `w ≤ C` on `ball z r`. If the integral of `‖H - F₀‖ₑ ^ 2 * e^{-w}` over `ball z r` is at
most `a ≥ 0`, then, writing `m = e^C * a / μ.real (ball z r)`, `‖H z - F₀ z‖ ^ 2` is at most
`2 * m + 2 * B ^ 2 * r ^ 4`, and `‖fderiv ℂ H z - L‖ ^ 2` is at most
`16 * 2 ^ finrank ℝ E * r⁻¹ ^ 2` times `2 * m + 2 * B ^ 2 * r ^ 4`. -/
theorem DiffContOnCl.norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le {H F₀ : E → F}
    {z : E} {r : ℝ} (hH : DiffContOnCl ℂ H (ball z r)) (hr : 0 < r)
    (hF₀ : ContinuousOn F₀ (closedBall z r)) {L : E →L[ℂ] F} {B : ℝ}
    (hB : ∀ y ∈ ball z r, ‖F₀ y - F₀ z - L (y - z)‖ ≤ B * r ^ 2) {w : E → ℝ} {C a : ℝ}
    (ha : 0 ≤ a) (hw : ∀ y ∈ ball z r, w y ≤ C)
    (hint : ∫⁻ y in ball z r, ‖H y - F₀ y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-w y)) ∂μ ≤
      ENNReal.ofReal a) :
    ‖H z - F₀ z‖ ^ 2 ≤ 2 * (Real.exp C * a / μ.real (ball z r)) + 2 * B ^ 2 * r ^ 4 ∧
      ‖fderiv ℂ H z - L‖ ^ 2 ≤ 16 * 2 ^ finrank ℝ E * r⁻¹ ^ 2 *
        (2 * (Real.exp C * a / μ.real (ball z r)) + 2 * B ^ 2 * r ^ 4) := by
  have hHc : ContinuousOn H (closedBall z r) := by
    simpa [closure_ball z hr.ne'] using hH.continuousOn
  have hi : IntegrableOn (fun y ↦ ‖H y - F₀ y‖ ^ 2) (ball z r) μ :=
    (((hHc.sub hF₀).norm.pow 2).integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have havg : ⨍ y in ball z r, ‖H y - F₀ y‖ ^ 2 ∂μ ≤ Real.exp C * a / μ.real (ball z r) := by
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
    gcongr
    exact MeasureTheory.setIntegral_norm_sq_le_exp_mul_of_setLIntegral_le measurableSet_ball ha
      hw hint
  exact ⟨(hH.norm_sub_sq_le_setAverage_ball_of_norm_sub_affine_le hr hB hi).trans (by gcongr),
    (hH.norm_fderiv_sub_sq_le_setAverage_ball_of_norm_sub_affine_le hr hB hi).trans (by gcongr)⟩

/-- The arithmetic of the last step of
`IsCompact.exists_norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le`: the bounds on the
ball of radius `r = √t⁻¹`, put in the form that theorem states. -/
private theorem le_max_mul_of_le_of_sq_eq_inv {x y e v B K a t r : ℝ} {n : ℕ} (hK : 1 ≤ K)
    (ha : 0 ≤ a) (ht : 0 < t) (hr2 : r ^ 2 = t⁻¹)
    (h₁ : x ≤ 2 * (e / v * (t ^ n * a)) + 2 * B ^ 2 * r ^ 4)
    (h₂ : y ≤ K * r⁻¹ ^ 2 * (2 * (e / v * (t ^ n * a)) + 2 * B ^ 2 * r ^ 4)) :
    x ≤ K * max (2 * e / v) (2 * B ^ 2) * (t ^ n * a + t⁻¹ ^ 2) ∧
      y ≤ K * max (2 * e / v) (2 * B ^ 2) * (t ^ (n + 1) * a + t⁻¹) := by
  set A₀ := max (2 * e / v) (2 * B ^ 2)
  have hmain : 2 * (e / v * (t ^ n * a)) + 2 * B ^ 2 * r ^ 4 ≤ A₀ * (t ^ n * a + t⁻¹ ^ 2) := by
    have h4 : r ^ 4 = t⁻¹ ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
    rw [h4, mul_add]
    have h1 : 2 * (e / v) ≤ A₀ := by rw [← mul_div_assoc]; exact le_max_left _ _
    have h2 : 2 * B ^ 2 ≤ A₀ := le_max_right _ _
    have : 0 ≤ t ^ n * a := by positivity
    nlinarith
  have hA₀ : 0 ≤ A₀ * (t ^ n * a + t⁻¹ ^ 2) :=
    mul_nonneg ((by positivity : (0 : ℝ) ≤ 2 * B ^ 2).trans (le_max_right _ _)) (by positivity)
  refine ⟨?_, ?_⟩
  · calc x ≤ A₀ * (t ^ n * a + t⁻¹ ^ 2) := h₁.trans hmain
      _ ≤ K * A₀ * (t ^ n * a + t⁻¹ ^ 2) := by rw [mul_assoc]; exact le_mul_of_one_le_left hA₀ hK
  · calc y ≤ K * r⁻¹ ^ 2 * (2 * (e / v * (t ^ n * a)) + 2 * B ^ 2 * r ^ 4) := h₂
      _ ≤ K * r⁻¹ ^ 2 * (A₀ * (t ^ n * a + t⁻¹ ^ 2)) := by
          have : 0 ≤ K := zero_le_one.trans hK
          gcongr
      _ = K * A₀ * (t ^ (n + 1) * a + t⁻¹) := by
          rw [inv_pow, hr2, inv_inv]
          field_simp
          ring

/-- **Pointwise bounds from a weighted `L²` bound near a compact set.** Let `E` be a
finite-dimensional complex normed space of complex dimension `n`, with an additive Haar measure
`μ`, let `s ⊆ E` be open and `Q ⊆ s` compact. Let `F₀ : E → F` be `C²` on `s`, with real
derivative at each point of `Q` the restriction of scalars of a complex linear map, and let
`ρ : E → ℝ` be `C²` and nonnegative on `s` and vanish on `Q`. There are `A` and `t₀` such that for
every `t ≥ t₀`, every `H` complex differentiable on `s` and every `a ≥ 0` with
`∫⁻ y in s, ‖H y - F₀ y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ y))) ∂μ ≤ ENNReal.ofReal a`,
at every `z ∈ Q`, `‖H z - F₀ z‖ ^ 2 ≤ A * (t ^ n * a + t⁻¹ ^ 2)` and
`‖fderiv ℝ H z - fderiv ℝ F₀ z‖ ^ 2 ≤ A * (t ^ (n + 1) * a + t⁻¹)`. -/
theorem IsCompact.exists_norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le
    {s Q : Set E} (hs : IsOpen s) (hQ : IsCompact Q) (hQs : Q ⊆ s) {F₀ : E → F}
    (hF₀ : ContDiffOn ℝ 2 F₀ s)
    (hF₀Q : ∀ z ∈ Q, ∃ L : E →L[ℂ] F, fderiv ℝ F₀ z = L.restrictScalars ℝ) {ρ : E → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ s) (hρ0 : ∀ y ∈ s, 0 ≤ ρ y) (hρQ : ∀ z ∈ Q, ρ z = 0) :
    ∃ A t₀ : ℝ, ∀ t ≥ t₀, ∀ H : E → F, DifferentiableOn ℂ H s → ∀ a : ℝ, 0 ≤ a →
      ∫⁻ y in s, ‖H y - F₀ y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ y))) ∂μ ≤
        ENNReal.ofReal a →
      ∀ z ∈ Q, ‖H z - F₀ z‖ ^ 2 ≤ A * (t ^ finrank ℂ E * a + t⁻¹ ^ 2) ∧
        ‖fderiv ℝ H z - fderiv ℝ F₀ z‖ ^ 2 ≤ A * (t ^ (finrank ℂ E + 1) * a + t⁻¹) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  set n := finrank ℂ E with hn
  obtain ⟨δ, hδ, hδs⟩ := hQ.exists_cthickening_subset_open hs hQs
  obtain ⟨r₁, hr₁, B, hTaylor⟩ := hQ.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
    (F := fun _ : E ↦ F₀) (x := id)
    (fun p hp ↦ (hF₀.contDiffAt (hs.mem_nhds (hQs hp))).comp _ contDiffAt_snd) continuousOn_id
  obtain ⟨r₂, hr₂, C, hC, hquad⟩ := hQ.exists_pos_le_mul_norm_sub_sq_of_nonneg hs hQs hρ hρ0 hρQ
  set δ' := min (min δ r₁) r₂
  have hδ' : 0 < δ' := lt_min (lt_min hδ hr₁) hr₂
  set v := μ.real (ball (0 : E) 1) with hv_def
  have hv : 0 < v := Metric.measureReal_ball_pos μ 0 one_pos
  set B' := max B 0
  set K : ℝ := 16 * 2 ^ finrank ℝ E
  have hK : 1 ≤ K := by
    simp only [K]
    have : (1 : ℝ) ≤ 2 ^ finrank ℝ E := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨K * max (2 * Real.exp C / v) (2 * B' ^ 2), 1 + (δ' ^ 2)⁻¹,
    fun t ht H hH a ha hint z hz ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set r := √t⁻¹
  have hr : 0 < r := Real.sqrt_pos.2 (inv_pos.2 ht0)
  have hr2 : r ^ 2 = t⁻¹ := Real.sq_sqrt (inv_pos.2 ht0).le
  have hrδ' : r < δ' := by
    rw [← Real.sqrt_sq hδ'.le]
    refine Real.sqrt_lt_sqrt (inv_pos.2 ht0).le ?_
    rw [inv_lt_comm₀ ht0 (by positivity)]
    linarith
  have hrδ : r ≤ δ := hrδ'.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr₁ : r ≤ r₁ := hrδ'.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrr₂ : r ≤ r₂ := hrδ'.le.trans (min_le_right _ _)
  have hcl : closedBall z r ⊆ s :=
    ((closedBall_subset_cthickening hz r).trans (cthickening_mono hrδ Q)).trans hδs
  have hball : ball z r ⊆ s := ball_subset_closedBall.trans hcl
  obtain ⟨L, hL⟩ := hF₀Q z hz
  -- `F₀` is within `B' * r ^ 2` of its affine Taylor polynomial at `z` on the ball.
  have hBall : ∀ y ∈ ball z r, ‖F₀ y - F₀ z - L (y - z)‖ ≤ B' * r ^ 2 := fun y hy ↦ by
    have hyz : ‖y - z‖ < r := by rwa [← dist_eq_norm]
    have := hTaylor z hz (y - z) 0 (hyz.le.trans hrr₁) (by simpa using hr₁.le)
    simp only [id, add_sub_cancel, add_zero, sub_zero, norm_zero,
      max_eq_left (norm_nonneg (y - z)), hL, ContinuousLinearMap.coe_restrictScalars'] at this
    refine this.trans ?_
    calc B * ‖y - z‖ * ‖y - z‖ ≤ B' * ‖y - z‖ * ‖y - z‖ := by gcongr; exact le_max_left _ _
      _ ≤ B' * r ^ 2 := by rw [mul_assoc, ← sq]; gcongr
  -- The weight is at least `e^{-C}` on the ball.
  have hw : ∀ y ∈ ball z r, t * ρ y ≤ C := fun y hy ↦ by
    have hyz : ‖y - z‖ < r := by rwa [← dist_eq_norm]
    calc t * ρ y ≤ t * (C * ‖y - z‖ ^ 2) := by
          gcongr; exact hquad z hz y (hyz.trans_le hrr₂)
      _ ≤ t * (C * r ^ 2) := by gcongr
      _ = C := by rw [hr2, mul_left_comm, mul_inv_cancel₀ ht0.ne', mul_one]
  obtain ⟨h₁, h₂⟩ :=
    (hH.diffContOnCl_ball hcl).norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le
    hr (hF₀.continuousOn.mono hcl) hBall ha hw ((lintegral_mono_set hball).trans hint)
  -- The ball has measure `t⁻¹ ^ n * v`.
  have hm : Real.exp C * a / μ.real (ball z r) = Real.exp C / v * (t ^ n * a) := by
    rw [Measure.addHaar_real_ball_of_pos μ z hr, finrank_real_of_complex, ← hn, ← hv_def, pow_mul,
      hr2]
    rw [inv_pow]
    field_simp
  rw [hm] at h₁ h₂
  obtain ⟨h₁, h₂⟩ := le_max_mul_of_le_of_sq_eq_inv hK ha ht0 hr2 h₁ h₂
  refine ⟨h₁, ?_⟩
  have hd : fderiv ℝ H z - fderiv ℝ F₀ z = (fderiv ℂ H z - L).restrictScalars ℝ := by
    rw [(hH.differentiableAt (hs.mem_nhds (hQs hz))).fderiv_restrictScalars ℝ, hL]
    exact (ContinuousLinearMap.restrictScalars_sub _ _).symm
  rwa [hd, ContinuousLinearMap.norm_restrictScalars]

end
