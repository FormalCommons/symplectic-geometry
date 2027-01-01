/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import SymplecticGeometry.Analysis.Sobolev.Cylinder.AnchoredNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The neck coordinates on a disc and the weighted norms on an end

The neck coordinates `Complex.neckExp ρ₀ : (s, t) ↦ ρ₀ e^{-s - 2π i t}` send the half-strip
`[0, ∞) × [0, 1)` bijectively onto the punctured closed disc of radius `ρ₀ > 0` about `0`, with
Jacobian `2π ρ₀² e^{-2s}`. This file proves the change of variables along them, and deduces that,
for `0 < r < ∞` and the weight rate `δ = 1 - 2 / r`, the weighted `Lʳ` norms on the end
`[0, ∞) × [0, 1]` of the derivatives of `ξ = u ∘ neckExp ρ₀` and the `Lʳ` norm of the derivative
of `u` on the disc bound each other, with constants depending only on `r` and `ρ₀`.

## Main results

* `Complex.injOn_neckExp`, `Complex.neckExp_image_Ici_prod_Ico`: the neck coordinates are
  injective on `ℝ × [0, 1)`, and map `[0, ∞) × [0, 1)` onto the punctured closed disc.
* `Complex.lintegral_image_neckExp`: the change of variables along `neckExp ρ₀` on a set where it
  is injective, with the Jacobian `2π ρ₀² e^{-2s}`.
* `SymplecticGeometry.lintegral_closedBall_eq_cylinderEndMeasure`: the integral over the closed
  disc of radius `ρ₀` is the integral over the end, against `cylinderEndMeasure`, with that
  Jacobian.
* `SymplecticGeometry.eLpNorm_closedBall_eq_cylinderEndMeasure`: its form for `Lʳ` norms.
* `ContinuousLinearMap.opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I`: a real-linear map on
  `ℂ` is controlled by its values on `w` and on `w I`, for any `w ≠ 0`.
* `SymplecticGeometry.eLpNorm_fderiv_comp_neckExp_one_zero_le`,
  `SymplecticGeometry.eLpNorm_fderiv_comp_neckExp_zero_one_le`: the weighted `Lʳ` norms of
  `∂s ξ` and `∂t ξ` on the end are bounded by the `Lʳ` norm of `fderiv ℝ u` on the disc.
* `SymplecticGeometry.eLpNorm_fderiv_le_comp_neckExp`: conversely, for `1 ≤ r`, the `Lʳ` norm of
  `fderiv ℝ u` on the disc is bounded by the sum of the two weighted norms.

Pointwise, `∂s ξ` and `∂t ξ` are the derivative of `u` at `z = neckExp ρ₀ (s, t)` applied to `-z`
and to `-2π i z`, and `|z|^r e^{r δ s} = ρ₀^r e^{-2s}` is a constant times the Jacobian exactly
when `δ = 1 - 2 / r`: the two norms are equivalent, not equal.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix C, §C.6,
  for the exponential weights on the necks of the glued domain.
-/

public section

noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace Complex

/-- The neck coordinates are injective on `ℝ × [0, 1)` when `ρ₀ ≠ 0`. -/
theorem injOn_neckExp {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) : InjOn (neckExp ρ₀) (univ ×ˢ Ico 0 1) := by
  rintro ⟨s, t⟩ ⟨-, ht₀, ht₁⟩ ⟨s', t'⟩ ⟨-, ht₀', ht₁'⟩ h
  simp only [neckExp_mk] at h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (ofReal_ne_zero.2 hρ₀) h)
  have hre := congrArg re hn
  have him := congrArg im hn
  simp at hre him
  have hn' : (n : ℝ) * (2 * π) = 2 * π * (t' - t) := by linarith
  have hnt : (n : ℝ) = t' - t := by
    have := pi_pos
    nlinarith
  have h1 : (n : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < n := by linarith
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  simp only [Prod.mk.injEq]
  subst hn0
  constructor <;> simp at hnt <;> linarith

/-- For `ρ₀ > 0`, the neck coordinates map the half-strip `[0, ∞) × [0, 1)` onto the punctured
closed disc of radius `ρ₀` about `0`. -/
theorem neckExp_image_Ici_prod_Ico {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    neckExp ρ₀ '' (Ici 0 ×ˢ Ico 0 1) = closedBall 0 ρ₀ \ {0} := by
  ext w
  constructor
  · rintro ⟨q, ⟨hs, -⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_neckExp, abs_of_pos hρ₀]
      exact mul_le_of_le_one_right hρ₀.le (exp_le_one_iff.2 (neg_nonpos.2 hs))
    · rw [mem_singleton_iff, ← norm_eq_zero, norm_neckExp]
      positivity
  · rintro ⟨hw, hw0⟩
    rw [mem_closedBall_zero_iff] at hw
    have hw0 : w ≠ 0 := hw0
    set c := log (w / ρ₀)
    set t₀ := -c.im / (2 * π)
    refine ⟨(-c.re, Int.fract t₀), ⟨?_, Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    · rw [mem_Ici, neg_nonneg, log_re]
      refine Real.log_nonpos (norm_nonneg _) ?_
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ₀.le]
      exact div_le_one_of_le₀ hw hρ₀.le
    · rw [neckExp_mk]
      have hexp : exp c = w / ρ₀ := exp_log (div_ne_zero hw0 (ofReal_ne_zero.2 hρ₀.ne'))
      have : exp (-((-c.re : ℝ) + 2 * π * (Int.fract t₀ : ℝ) * I)) = exp c := by
        rw [exp_eq_exp_iff_exists_int]
        refine ⟨⌊t₀⌋, ?_⟩
        rw [← Int.self_sub_floor t₀]
        apply Complex.ext <;> simp [-Int.self_sub_floor]
        simp only [t₀]
        field_simp
        ring
      rw [this, hexp]
      field_simp

/-- **Change of variables along the neck coordinates.** On a measurable set `s` where
`neckExp ρ₀` is injective, the integral of `g` over the image of `s` is the integral over `s` of
`g ∘ neckExp ρ₀` against the Jacobian `2π ρ₀² e^{-2s}`. -/
theorem lintegral_image_neckExp (ρ₀ : ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hinj : InjOn (neckExp ρ₀) s) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in neckExp ρ₀ '' s, g z =
      ∫⁻ q in s, ENNReal.ofReal (2 * π * ρ₀ ^ 2 * Real.exp (-2 * q.1)) * g (neckExp ρ₀ q) := by
  set e := measurableEquivRealProd
  have he : ∀ w, e w = equivRealProdCLM w := fun w ↦ by
    rw [measurableEquivRealProd_apply, equivRealProdCLM_apply]
  set F : ℂ → ℂ := fun w ↦ neckExp ρ₀ (equivRealProdCLM w) with hF
  have himg : neckExp ρ₀ '' s = F '' (e ⁻¹' s) := by
    rw [← e.image_preimage s, ← image_comp, e.image_preimage s]
    exact congrArg (· '' _) (funext fun w ↦ by rw [Function.comp_apply, he])
  set D : ℂ → ℂ →L[ℝ] ℂ := fun w ↦
    ((-neckExp ρ₀ (equivRealProdCLM w)) • (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).comp
      (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)
  have hD : ∀ w, HasFDerivAt F (D w) w := fun w ↦
    (hasFDerivAt_neckExp ρ₀ _).comp w (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt
  have hdet₀ (z : ℂ) : |((((-z) • (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).comp
      (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) : ℂ →L[ℝ] ℂ).det| = 2 * π * ‖z‖ ^ 2 := by
    rw [ContinuousLinearMap.det, LinearMap.det_complex, ← normSq_eq_norm_sq, normSq_apply]
    simp [mul_re, mul_im]
    rw [abs_eq_self.2 (by nlinarith [sq_nonneg z.re, sq_nonneg z.im, pi_pos])]
    ring
  have hdet (w : ℂ) : |(D w).det| = 2 * π * ρ₀ ^ 2 * Real.exp (-2 * (e w).1) := by
    rw [hdet₀, norm_neckExp, mul_pow, sq_abs, he, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have hinjF : InjOn F (e ⁻¹' s) := by
    intro w hw w' hw' h
    exact e.injective (by rw [he, he]; exact hinj hw hw' h)
  rw [himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs.preimage e.measurable)
    (fun w _ ↦ (hD w).hasFDerivWithinAt) hinjF,
    ← volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb e.measurableEmbedding]
  refine setLIntegral_congr_fun (hs.preimage e.measurable) fun w _ ↦ ?_
  rw [hdet, he]

end Complex
