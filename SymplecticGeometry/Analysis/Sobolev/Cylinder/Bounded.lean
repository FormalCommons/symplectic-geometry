/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
public import Mathlib.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Embedding
import SymplecticGeometry.Analysis.Sobolev.Cylinder.LpEstimate
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Window
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Square-integrable solutions of `∂ₛ + i ∂ₜ + B` on the cylinder are bounded

Let `F` be a finite-dimensional complex inner product space and `M : ℝ × ℝ → F × F × F →L[ℝ] F`
a continuous coefficient field of the form `M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀`, with
`‖B z‖ ≤ K` on the strip `ℝ × [0, 1]`. A `C¹` map `ζ : ℝ × ℝ → F` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies `‖ζ z‖ ≤ C ‖ζ‖_{L²(ℝ × [0, 1])}` at every point, with
a constant `C` that depends only on `M`. In particular, a square-integrable such `ζ` is bounded.

## Main results

* `TauCeti.CylinderSobolev.exists_setLIntegral_jet_le_of_jetCoeff_eq_zero`: the local `Lᵖ`
  estimate for solutions, `‖jet ζ‖ᵖ` on a window of radius `1` against `‖ζ‖ᵖ` on the window of
  radius `2`.
* `TauCeti.CylinderSobolev.exists_eLpNorm_jet_two_le_mul_eLpNorm_of_jetCoeff_eq_zero`,
  `TauCeti.CylinderSobolev.exists_eLpNorm_three_le_mul_eLpNorm_of_jetCoeff_eq_zero` and
  `TauCeti.CylinderSobolev.exists_eLpNorm_jet_three_le_mul_eLpNorm_of_jetCoeff_eq_zero`: on every
  unit window `W_r = [r, r + 1] × [0, 1]`, the `L²` norm of `jet ζ`, the `L³` norm of `ζ` and
  the `L³` norm of `jet ζ` are at most a fixed multiple of `‖ζ‖_{L²}`.
* `TauCeti.CylinderSobolev.exists_enorm_le_mul_eLpNorm_of_jetCoeff_eq_zero`: the pointwise bound
  `‖ζ z‖ ≤ C ‖ζ‖_{L²}`, with `C` independent of `ζ`.
* `TauCeti.CylinderSobolev.exists_norm_le_of_memLp_of_jetCoeff_eq_zero`: a solution that is
  square integrable on the strip is bounded on the plane.

## Proof

Since `M (jet ζ) = 0`, the local estimate with a term of order zero,
`TauCeti.CylinderSobolev.setLIntegral_window_jet_le` (with
`TauCeti.CylinderSobolev.exists_setLIntegral_jet_le` for its constant), bounds the `L²` norm of
`jet ζ` on each `W_r` by a fixed multiple of `‖ζ‖_{L²}`. The Sobolev embedding on unit
windows, `TauCeti.CylinderSobolev.exists_eLpNorm_le_mul_add_eLpNorm_jet`, turns this into a bound
on the `L³` norm of `ζ` on each `W_r`. Four unit windows cover the window
`(c - 2, c + 2) × [0, 1]` (`MeasureTheory.setLIntegral_Ioo_prod_Icc_le_four_mul`), so the local
estimate, now at the exponent `3`, bounds the `L³` norm of `jet ζ` on each `W_r`; Morrey's
estimate on windows, `TauCeti.CylinderSobolev.exists_enorm_le_mul_add_eLpNorm_jet`, gives the
pointwise bound. Every constant is independent of the window, so the bound is uniform.

This is the usual bootstrap of interior elliptic estimates and Sobolev embeddings in dimension
two; see [McDuffSalamon2012, Appendix B] for these estimates.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open Complex MeasureTheory Set
open TauCeti.StripSobolev (jet continuous_jet stripMeasure)
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : ℝ × ℝ → F × F × F →L[ℝ] F} {B : ℝ × ℝ → F →L[ℝ] F} {K : ℝ≥0}

/-- **The local estimate for solutions of `∂ₛ + i ∂ₜ + B`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`, and `1 < p`. There is a constant `A` such that every `C¹` map `ζ` of period one
in `t` with `M z (jet ζ z) = 0` on the strip satisfies
`∫_{(c - 1, c + 1) × [0, 1]} ‖jet ζ‖ᵖ ≤ A ∫_{(c - 2, c + 2) × [0, 1]} ‖ζ‖ᵖ` for every `c`. -/
theorem exists_setLIntegral_jet_le_of_jetCoeff_eq_zero {p : ℝ≥0} (hp : 1 < p)
    (hMc : Continuous M) (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) :
    ∃ A : ℝ≥0, ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) → ∀ c : ℝ,
      ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (p : ℝ) ≤
        A * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ζ z‖ₑ ^ (p : ℝ) := by
  obtain ⟨A, hA, hAu⟩ := exists_setLIntegral_jet_le (F := F) hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h2 : (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  set a : ℝ≥0∞ := A * (2 ^ ((p : ℝ) - 1) + (2 ^ ((p : ℝ) - 1) * (K : ℝ≥0∞) ^ (p : ℝ) + 1))
  have ha : a ≠ ∞ := ENNReal.mul_ne_top hA <| ENNReal.add_ne_top.2 ⟨h2, ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top h2 (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top),
      ENNReal.one_ne_top⟩⟩
  refine ⟨a.toNNReal, fun ζ hζ hper h0 c ↦ ?_⟩
  rw [ENNReal.coe_toNNReal ha]
  have hzero : ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖M z (jet ζ z)‖ₑ ^ (p : ℝ) = 0 := by
    rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Icc)
      (g := fun _ ↦ 0) fun z hz ↦ ?_, lintegral_zero]
    simp [h0 z ⟨mem_univ _, hz.2⟩, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp1)]
  have h := setLIntegral_window_jet_le hp hMc hM hBK hAu hζ hper c
  rwa [hzero, zero_add] at h

/-- **`L²` bounds on the jet of a solution of `∂ₛ + i ∂ₜ + B`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. There is a constant `C` such that every `C¹` map `ζ` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies `‖jet ζ‖_{L²([r, r + 1] × [0, 1])} ≤ C ‖ζ‖_{L²}` for
every `r`, the norm on the right being that of `L²(ℝ × [0, 1])`. -/
theorem exists_eLpNorm_jet_two_le_mul_eLpNorm_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) :
    ∃ C : ℝ≥0, ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) → ∀ r : ℝ,
      eLpNorm (jet ζ) 2 (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
        C * eLpNorm ζ 2 stripMeasure := by
  obtain ⟨A, hA⟩ := exists_setLIntegral_jet_le_of_jetCoeff_eq_zero one_lt_two hMc hM hBK
  have hc : (A : ℝ≥0∞) ^ (2 : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
  refine ⟨((A : ℝ≥0∞) ^ (2 : ℝ)⁻¹).toNNReal, fun ζ hζ hper h0 r ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hc]
  refine ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow two_pos ?_
  have hw := hA ζ hζ hper h0 (r + 1 / 2)
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two] at hw ⊢
  rw [eLpNorm_two_sq_eq_lintegral (continuous_jet hζ).aestronglyMeasurable,
    eLpNorm_two_sq_eq_lintegral hζ.continuous.aestronglyMeasurable]
  refine (lintegral_mono_set (prod_mono (Icc_subset_Ioo ?_ ?_) le_rfl)).trans (hw.trans ?_)
  · linarith
  · linarith
  gcongr
  exact Measure.restrict_mono (prod_mono (subset_univ _) le_rfl) le_rfl

/-- **`L³` bounds on a solution of `∂ₛ + i ∂ₜ + B`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. There is a constant `C` such that every `C¹` map `ζ` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies `‖ζ‖_{L³([s, s + 1] × [0, 1])} ≤ C ‖ζ‖_{L²}` for
every `s`, the norm on the right being that of `L²(ℝ × [0, 1])`. -/
theorem exists_eLpNorm_three_le_mul_eLpNorm_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) :
    ∃ C : ℝ≥0, ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) → ∀ s : ℝ,
      eLpNorm ζ ((3 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
        C * eLpNorm ζ 2 stripMeasure := by
  obtain ⟨c, hc⟩ := exists_eLpNorm_jet_two_le_mul_eLpNorm_of_jetCoeff_eq_zero hMc hM hBK
  obtain ⟨Cq, hCq⟩ := exists_eLpNorm_le_mul_add_eLpNorm_jet (V := F) (q := 3) (by norm_num)
  refine ⟨Cq * (3 * c), fun ζ hζ hper h0 s ↦ (hCq hζ hper s).trans ?_⟩
  have h₁ := hc ζ hζ hper h0 (s - 1)
  rw [sub_add_cancel] at h₁
  have h₃ := hc ζ hζ hper h0 (s + 1)
  rw [show s + 1 + 1 = s + 2 by ring] at h₃
  calc _ ≤ (Cq : ℝ≥0∞) * (c * eLpNorm ζ 2 stripMeasure + c * eLpNorm ζ 2 stripMeasure +
        c * eLpNorm ζ 2 stripMeasure) :=
        mul_le_mul_right (add_le_add (add_le_add h₁ (hc ζ hζ hper h0 s)) h₃) _
    _ = _ := by push_cast; ring

/-- **`L³` bounds on the jet of a solution of `∂ₛ + i ∂ₜ + B`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. There is a constant `C` such that every `C¹` map `ζ` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies `‖jet ζ‖_{L³([r, r + 1] × [0, 1])} ≤ C ‖ζ‖_{L²}` for
every `r`, the norm on the right being that of `L²(ℝ × [0, 1])`. -/
theorem exists_eLpNorm_jet_three_le_mul_eLpNorm_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) :
    ∃ C : ℝ≥0, ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) → ∀ r : ℝ,
      eLpNorm (jet ζ) ((3 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
        C * eLpNorm ζ 2 stripMeasure := by
  obtain ⟨A, hA⟩ := exists_setLIntegral_jet_le_of_jetCoeff_eq_zero (p := 3) (by norm_num)
    hMc hM hBK
  obtain ⟨L, hL⟩ := exists_eLpNorm_three_le_mul_eLpNorm_of_jetCoeff_eq_zero hMc hM hBK
  have hc : ((A : ℝ≥0∞) * 4) ^ (((3 : ℝ≥0) : ℝ))⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (by positivity) (ENNReal.mul_ne_top ENNReal.coe_ne_top (by norm_num))
  refine ⟨(((A : ℝ≥0∞) * 4) ^ (((3 : ℝ≥0) : ℝ))⁻¹).toNNReal * L, fun ζ hζ hper h0 r ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hc, mul_assoc]
  refine ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow (by norm_num) ?_
  rw [eLpNorm_nnreal_pow_eq_lintegral (by norm_num) (continuous_jet hζ).aestronglyMeasurable]
  refine (lintegral_mono_set (prod_mono (Icc_subset_Ioo ?_ ?_) le_rfl)).trans
    ((hA ζ hζ hper h0 (r + 1 / 2)).trans ?_)
  · linarith
  · linarith
  rw [mul_assoc]
  gcongr
  refine setLIntegral_Ioo_prod_Icc_le_four_mul fun r' _ ↦ ?_
  rw [← eLpNorm_nnreal_pow_eq_lintegral (by norm_num) hζ.continuous.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (hL ζ hζ hper h0 r') (by positivity)

/-- **Solutions of `∂ₛ + i ∂ₜ + B` are bounded by their `L²` norm.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. There is a constant `C` such that every `C¹` map `ζ` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies `‖ζ z‖ ≤ C ‖ζ‖_{L²(ℝ × [0, 1])}` at every point `z`
of the plane. -/
theorem exists_enorm_le_mul_eLpNorm_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) :
    ∃ C : ℝ≥0, ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) →
      ∀ z, ‖ζ z‖ₑ ≤ C * eLpNorm ζ 2 stripMeasure := by
  obtain ⟨c, hc⟩ := exists_eLpNorm_jet_three_le_mul_eLpNorm_of_jetCoeff_eq_zero hMc hM hBK
  obtain ⟨Kp, hKp⟩ := exists_enorm_le_mul_add_eLpNorm_jet (V := F) (p := 3) (by norm_num)
  refine ⟨Kp * (2 * c), fun ζ hζ hper h0 z ↦ (hKp hζ hper z).trans ?_⟩
  have h₁ := hc ζ hζ hper h0 (z.1 - 1)
  rw [sub_add_cancel] at h₁
  calc _ ≤ (Kp : ℝ≥0∞) * (c * eLpNorm ζ 2 stripMeasure + c * eLpNorm ζ 2 stripMeasure) :=
        mul_le_mul_right (add_le_add h₁ (hc ζ hζ hper h0 z.1)) _
    _ = _ := by push_cast; ring

/-- **Square-integrable solutions of `∂ₛ + i ∂ₜ + B` are bounded.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. If `ζ` is `C¹`, `1`-periodic in `t` and square integrable on the strip, and
`M z (jet ζ z) = 0` holds on the strip, then `ζ` is bounded on the plane. -/
theorem exists_norm_le_of_memLp_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) {ζ : ℝ × ℝ → F}
    (hζ : ContDiff ℝ 1 ζ) (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (hζ₂ : MemLp ζ 2 stripMeasure) (h0 : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) :
    ∃ C : ℝ, ∀ z, ‖ζ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_of_jetCoeff_eq_zero hMc hM hBK
  refine ⟨C * (eLpNorm ζ 2 stripMeasure).toReal, fun z ↦ ?_⟩
  have h := hC ζ hζ hper h0 z
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hζ₂.eLpNorm_ne_top, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

end TauCeti.CylinderSobolev

end
