/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import Mathlib.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Bounded
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# Jets of square-integrable solutions of `∂ₛ + i ∂ₜ + B` lie in `Lʳ`

Let `F` be a finite-dimensional complex inner product space and `M : ℝ × ℝ → F × F × F →L[ℝ] F`
a continuous coefficient field of the form `M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀`, with
`‖B z‖ ≤ K` on the strip `ℝ × [0, 1]`. Suppose `ζ` is `C¹`, `1`-periodic in `t` and square
integrable on the strip, and solves `M z (jet ζ z) = 0` there. Then for every `2 ≤ r < ∞` the
jet `(ζ, ∂ₛ ζ, ∂ₜ ζ)` lies in `Lʳ` of the strip. If `ζ` is `C²`, the class of its jet therefore
lies in the Sobolev space `TauCeti.CylinderSobolev.W1p F r`, where the first-order operator
`TauCeti.jetOperator r stripMeasure M` sends it to `0` whenever `M` is essentially bounded.
No decay of `ζ` and no condition on `B` at the ends of the cylinder is needed.

## Main results

* `TauCeti.CylinderSobolev.memLp_jet_of_memLp_of_jetCoeff_eq_zero`: the jet of such a `ζ` is in
  `Lʳ` of the strip for `2 ≤ r < ∞`.
* `TauCeti.CylinderSobolev.toLp_jet_mem_W1p_of_memLp_of_jetCoeff_eq_zero`: for `C²` such `ζ`,
  the class of the jet lies in `W1p F r`.
* `TauCeti.jetOperator_toLp_eq_zero`, in `SymplecticGeometry/Analysis/Sobolev/JetOperator.lean`:
  the first-order operator of an essentially bounded `M` sends that class to `0`.

## Proof

The local estimate `TauCeti.CylinderSobolev.exists_setLIntegral_jet_le_of_jetCoeff_eq_zero`
bounds `∫ ‖jet ζ‖ʳ` over each window `(c - 1, c + 1) × [0, 1]` by `A ∫ ‖ζ‖ʳ` over
`(c - 2, c + 2) × [0, 1]`. Integrating over the centre `c`
(`TauCeti.lintegral_setLIntegral_Ioo_sub_add_prod`, as in Tau Ceti's
`Analysis/Sobolev/Cylinder/LpEstimate.lean`) gives `2 ∫ ‖jet ζ‖ʳ ≤ 4 A ∫ ‖ζ‖ʳ` over the strip.
The pointwise bound `‖ζ z‖ ≤ C ‖ζ‖_{L²}`
(`TauCeti.CylinderSobolev.exists_enorm_le_mul_eLpNorm_of_jetCoeff_eq_zero`) gives
`‖ζ‖ʳ ≤ (C ‖ζ‖_{L²})^{r - 2} ‖ζ‖²` pointwise, so the right side is finite. Membership in
`W1p F r` is then `TauCeti.CylinderSobolev.toLp_jet_mem_W1p`. These are the interior elliptic
estimates of [McDuffSalamon2012, Appendix B], summed over the cylinder.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open Complex MeasureTheory Set
open TauCeti.StripSobolev (jet continuous_jet stripMeasure)
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : ℝ × ℝ → F × F × F →L[ℝ] F} {B : ℝ × ℝ → F →L[ℝ] F} {K : ℝ≥0} {ζ : ℝ × ℝ → F}

/-- **Jets of square-integrable solutions of `∂ₛ + i ∂ₜ + B` are in `Lʳ`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`, and `2 ≤ r < ∞`. If `ζ` is `C¹`, of period one in `t`, square integrable on
the strip, and `M z (jet ζ z) = 0` on the strip, then `jet ζ = (ζ, ∂ₛ ζ, ∂ₜ ζ)` is in `Lʳ` of the
strip. -/
theorem memLp_jet_of_memLp_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) {r : ℝ≥0∞} (hr : 2 ≤ r) (hrt : r ≠ ∞)
    (hζ : ContDiff ℝ 1 ζ) (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (hζ₂ : MemLp ζ 2 stripMeasure) (h0 : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) :
    MemLp (jet ζ) r stripMeasure := by
  have hr0 : r ≠ 0 := (lt_of_lt_of_le two_pos hr).ne'
  have hr2 : (2 : ℝ) ≤ r.toReal := by
    simpa using ENNReal.toReal_mono hrt hr
  have hp : (1 : ℝ≥0) < r.toNNReal := by
    rw [← NNReal.coe_lt_coe, ENNReal.coe_toNNReal_eq_toReal]
    push_cast
    linarith
  obtain ⟨A, hA⟩ := exists_setLIntegral_jet_le_of_jetCoeff_eq_zero hp hMc hM hBK
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_of_jetCoeff_eq_zero hMc hM hBK
  rw [ENNReal.coe_toNNReal_eq_toReal] at hA
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top hr0 hrt
    (continuous_jet hζ).aestronglyMeasurable).2 ?_
  set q := r.toReal
  set L := (C : ℝ≥0∞) * eLpNorm ζ 2 stripMeasure
  have hL : L ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hζ₂.eLpNorm_ne_top
  have hN : ∫⁻ z, ‖ζ z‖ₑ ^ (2 : ℝ) ∂stripMeasure < ∞ := by
    simpa using (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hζ₂.aestronglyMeasurable).1 hζ₂
  have hjm : Measurable fun z ↦ ‖jet ζ z‖ₑ ^ q :=
    (continuous_jet hζ).eNorm.measurable.pow_const _
  have hfm : Measurable fun z ↦ ‖ζ z‖ₑ ^ q := hζ.continuous.eNorm.measurable.pow_const _
  -- Pointwise, `‖ζ‖^q ≤ L^(q - 2) ‖ζ‖²`.
  have hpt (z : ℝ × ℝ) : ‖ζ z‖ₑ ^ q ≤ L ^ (q - 2) * ‖ζ z‖ₑ ^ (2 : ℝ) := by
    have h := ENNReal.rpow_add_of_nonneg (x := ‖ζ z‖ₑ) _ _ (sub_nonneg.2 hr2) zero_le_two
    rw [sub_add_cancel] at h
    rw [h]
    gcongr
    exact hC ζ hζ hper h0 z
  -- Summing the window estimates over the centre.
  have hsum : 2 * ∫⁻ z, ‖jet ζ z‖ₑ ^ q ∂stripMeasure ≤
      A * (4 * ∫⁻ z, ‖ζ z‖ₑ ^ q ∂stripMeasure) := by
    calc 2 * ∫⁻ z, ‖jet ζ z‖ₑ ^ q ∂stripMeasure
        = ∫⁻ c, ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ q := by
          rw [lintegral_setLIntegral_Ioo_sub_add_prod hjm 1 (Icc 0 1), mul_one,
            ENNReal.ofReal_ofNat]
      _ ≤ ∫⁻ c, A * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ζ z‖ₑ ^ q :=
          lintegral_mono fun c ↦ hA ζ hζ hper h0 c
      _ = A * (4 * ∫⁻ z, ‖ζ z‖ₑ ^ q ∂stripMeasure) := by
          rw [lintegral_const_mul _ (measurable_setLIntegral_Ioo_sub_add_prod hfm 2 (Icc 0 1)),
            lintegral_setLIntegral_Ioo_sub_add_prod hfm 2 (Icc 0 1),
            show (2 : ℝ) * 2 = 4 by norm_num, ENNReal.ofReal_ofNat]
  have hfin : ∫⁻ z, ‖ζ z‖ₑ ^ q ∂stripMeasure < ∞ :=
    (lintegral_mono hpt).trans_lt (by
      rw [lintegral_const_mul _ (hζ.continuous.eNorm.measurable.pow_const _)]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hr2) hL) hN)
  have h2 : 2 * ∫⁻ z, ‖jet ζ z‖ₑ ^ q ∂stripMeasure < ∞ :=
    hsum.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top (by norm_num) hfin))
  exact ENNReal.lt_top_of_mul_ne_top_right h2.ne two_ne_zero

/-- **Square-integrable `C²` solutions of `∂ₛ + i ∂ₜ + B` lie in `W^{1,r}`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`, and `2 ≤ r < ∞`. If `ζ` is `C²`, of period one in `t`, square integrable on
the strip, and `M z (jet ζ z) = 0` on the strip, then the class in `Lʳ` of `jet ζ` lies in
`W1p F r = W^{1,r}(ℝ × S¹, F)`. If `M` is essentially bounded on the strip,
`TauCeti.jetOperator_toLp_eq_zero` shows that `TauCeti.jetOperator r stripMeasure M` sends this
class to `0`. -/
theorem toLp_jet_mem_W1p_of_memLp_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 ≤ r)
    (hrt : r ≠ ∞) (hζ : ContDiff ℝ 2 ζ) (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (hζ₂ : MemLp ζ 2 stripMeasure) (h0 : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) :
    (memLp_jet_of_memLp_of_jetCoeff_eq_zero hMc hM hBK hr hrt (hζ.of_le one_le_two) hper hζ₂
      h0).toLp (jet ζ) ∈ W1p F r :=
  toLp_jet_mem_W1p hrt hζ hper _

end TauCeti.CylinderSobolev

end
