/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# Steps of Tau Ceti's proof that `Lᵠ` annihilators on the cylinder are square integrable

This file is a part of Tau Ceti's file `TauCeti/Analysis/Sobolev/Cylinder/Annihilator.lean`, copied
at commit `9417c6f053b8881b189573ee368b2d9a9610d05a`, which is the commit that the library pins.
Tau Ceti proves there
`TauCeti.CylinderSobolev.memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero`, for
first-order operators `∂s + J₀ ∂t + B_t` on the cylinder whose zero-order term depends on `t` only,
and keeps the steps of that proof `private`. The library proves the same result for zero-order
terms that also depend on `s`
(`SymplecticGeometry.Analysis.Sobolev.Cylinder.SquareIntegrable`), and the steps copied here do not
involve the zero-order term:

* `TauCeti.CylinderSobolev.jet_comp_translateChart_symm`: the jet of a map read on the plane
  through `TauCeti.translateChart c`;
* `TauCeti.CylinderSobolev.rpow_two_le_of_le_mul`: the exponent bookkeeping of a window estimate;
* `TauCeti.CylinderSobolev.setLIntegral_Ioo_rpow_two_le`: the window estimate;
* `TauCeti.CylinderSobolev.lintegral_rpow_two_ne_top_of_forall_window`: the summation of the window
  estimates over the strip.

Changes to Tau Ceti's code: these four declarations, `private` in Tau Ceti, are public here, under
their Tau Ceti names and namespace; the other declarations of Tau Ceti's file are left out; the
imports are those that these four declarations need, in place of Tau Ceti's, and the scope
`Distributions`, which none of them uses, is not opened. The docstrings of the
declarations are Tau Ceti's.

## References

These are the references of Tau Ceti's file, as it gives them.

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Appendix B.4 (interior regularity of weak solutions of the linear
  Cauchy–Riemann equation) and Section 3.1 (the Fredholm theory of the operators
  `∂s + J ∂t + S` on `W^{1,p}`).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti.CylinderSobolev

open StripSobolev (jet jet_apply stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]


omit [FiniteDimensional ℝ V] in
/-- The jet of `φ` read on the plane through `translateChart c` records the derivatives of `φ`
along `1` and `I`. -/
theorem jet_comp_translateChart_symm (φ : ℂ → V) (c : ℝ) (w : ℂ) :
    jet (φ ∘ (translateChart c).symm) (translateChart c w) =
      (φ w, fderiv ℝ φ w 1, fderiv ℝ φ w I) := by
  rw [jet_apply, ← fderiv_comp_translateChart_one, ← fderiv_comp_translateChart_I]
  simp [Function.comp_assoc, -translateChart_apply]

/-- The exponent bookkeeping of a window estimate: if `X ≤ C Y` and `Yᵠ ≤ 3 W ≤ 3 N` with
`1 ≤ q ≤ 2`, then `X² ≤ C² (3 N)^((2 - q) / q) (3 W)`. -/
theorem rpow_two_le_of_le_mul {X Y W N C : ℝ≥0∞} {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2)
    (hXY : X ≤ C * Y) (hY : Y ^ q ≤ 3 * W) (hWN : W ≤ N) :
    X ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * (3 * N) ^ ((2 - q) / q) * (3 * W) := by
  have he : 0 ≤ (2 - q) / q := div_nonneg (by linarith) hq.le
  have hsplit : Y ^ (2 : ℝ) = Y ^ q * (Y ^ q) ^ ((2 - q) / q) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ hq.le (mul_nonneg hq.le he)]
    congr 1
    field_simp
    ring
  calc X ^ (2 : ℝ) ≤ (C * Y) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hXY (by norm_num)
    _ = C ^ (2 : ℝ) * (Y ^ q * (Y ^ q) ^ ((2 - q) / q)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsplit]
    _ ≤ C ^ (2 : ℝ) * (3 * W * (3 * N) ^ ((2 - q) / q)) := by
      gcongr
      exact hY.trans (by gcongr)
    _ = C ^ (2 : ℝ) * (3 * N) ^ ((2 - q) / q) * (3 * W) := by ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **The window estimate.** If the translates of `g`, read on `ℂ`, satisfy the local estimate
`‖g ∘ translateChart c‖_{L²(U)} ≤ C ‖g ∘ translateChart c‖_{Lᵠ(Ω)}`, then `∫ ‖g‖²` over the window
`(c - 1, c + 1) × [0, 1]` is at most `C² (3 N)^((2 - q) / q)` times three times `∫ ‖g‖ᵠ` over the
window `(c - 2, c + 2) × [0, 1]`, where `N` is `∫ ‖g‖ᵠ` over the whole strip. -/
theorem setLIntegral_Ioo_rpow_two_le {g : ℝ × ℝ → V} (hgm : StronglyMeasurable g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t)) {q : ℝ≥0} (hq : 1 < q) (hq2 : q ≤ 2) {C : ℝ≥0}
    (hC : ∀ c, eLpNorm (g ∘ translateChart c) 2 (volume.restrict (Icc (-1) 1 ×ℂ Icc 0 1)) ≤
      C * eLpNorm (g ∘ translateChart c) q (volume.restrict (Ioo (-2) 2 ×ℂ Ioo (-1) 2)))
    (c : ℝ) :
    ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖g z‖ₑ ^ (2 : ℝ) ≤
      (C : ℝ≥0∞) ^ (2 : ℝ) * (3 * ∫⁻ z, ‖g z‖ₑ ^ (q : ℝ) ∂stripMeasure) ^ ((2 - q) / q : ℝ) *
        (3 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖g z‖ₑ ^ (q : ℝ)) := by
  borelize V
  have hgcm : AEStronglyMeasurable (g ∘ translateChart c) (volume : Measure ℂ) :=
    (hgm.comp_measurable (translateChart c).continuous.measurable).aestronglyMeasurable
  have hgcpt (w : ℂ) : (g ∘ translateChart c) w = g (w.re + c, w.im) := by
    simp [translateChart_apply]
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (f := g ∘ translateChart c)
    (μ := volume.restrict (Icc (-1) 1 ×ℂ Icc 0 1)) (p := 2) two_ne_zero hgcm.restrict
  have hq' := eLpNorm_nnreal_pow_eq_lintegral (f := g ∘ translateChart c)
    (μ := volume.restrict (Ioo (-2) 2 ×ℂ Ioo (-1) 2)) (zero_lt_one.trans hq).ne' hgcm.restrict
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, hgcpt] at h2 hq'
  refine (lintegral_mono_set (Set.prod_mono Ioo_subset_Icc_self le_rfl)).trans ?_
  rw [← setLIntegral_reProdIm_Icc_comp_add (fun z ↦ ‖g z‖ₑ ^ (2 : ℝ)) c, ← h2]
  refine rpow_two_le_of_le_mul (by positivity) (by exact_mod_cast hq2) (hC c) ?_
    (lintegral_mono_set (Set.prod_mono (subset_univ _) le_rfl))
  rw [hq']
  exact setLIntegral_reProdIm_Ioo_comp_add_le (g := fun z ↦ ‖g z‖ₑ ^ (q : ℝ))
    (fun s t ↦ by simp only [hgper]) c

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **Summing the window estimates.** If `∫ ‖g‖²` over every window `(c - 1, c + 1) × [0, 1]` is
at most `A` times three times `∫ ‖g‖ᵠ` over `(c - 2, c + 2) × [0, 1]`, with `A` finite and `∫ ‖g‖ᵠ`
finite over the strip, then `∫ ‖g‖²` is finite over the strip: integrating over the centre `c`
turns each window of radius `r` into `2 r` times the strip. -/
theorem lintegral_rpow_two_ne_top_of_forall_window {g : ℝ × ℝ → V}
    (hgm : StronglyMeasurable g) {q : ℝ} {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hN : ∫⁻ z, ‖g z‖ₑ ^ q ∂stripMeasure ≠ ∞)
    (hwin : ∀ c, ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖g z‖ₑ ^ (2 : ℝ) ≤
      A * (3 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖g z‖ₑ ^ q)) :
    ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂stripMeasure ≠ ∞ := by
  borelize V
  have h1 := lintegral_setLIntegral_Ioo_sub_add_prod (μ := volume)
    (hgm.measurable.eNorm.pow_const (2 : ℝ)) 1 (Icc 0 1)
  have h2 := lintegral_setLIntegral_Ioo_sub_add_prod (μ := volume)
    (hgm.measurable.eNorm.pow_const q) 2 (Icc 0 1)
  rw [mul_one, ENNReal.ofReal_ofNat] at h1
  rw [show (2 : ℝ) * 2 = 4 by norm_num, ENNReal.ofReal_ofNat] at h2
  have hint : 2 * ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂stripMeasure ≤
      A * (3 * (4 * ∫⁻ z, ‖g z‖ₑ ^ q ∂stripMeasure)) :=
    calc 2 * ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂stripMeasure
        = ∫⁻ c, ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖g z‖ₑ ^ (2 : ℝ) := h1.symm
      _ ≤ ∫⁻ c, A * (3 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖g z‖ₑ ^ q) :=
        lintegral_mono hwin
      _ = A * (3 * (4 * ∫⁻ z, ‖g z‖ₑ ^ q ∂stripMeasure)) := by
        rw [lintegral_const_mul' _ _ hA, lintegral_const_mul' _ _ (by norm_num), h2]
  intro htop
  rw [htop, ENNReal.mul_top two_ne_zero] at hint
  exact ENNReal.mul_ne_top hA (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (by norm_num) hN)) (top_le_iff.1 hint)

end TauCeti.CylinderSobolev
