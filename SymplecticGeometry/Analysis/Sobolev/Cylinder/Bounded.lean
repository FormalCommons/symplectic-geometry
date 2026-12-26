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

* `TauCeti.CylinderSobolev.exists_enorm_le_mul_eLpNorm_of_jetCoeff_eq_zero`: the pointwise bound
  `‖ζ z‖ ≤ C ‖ζ‖_{L²}`, with `C` independent of `ζ`.
* `TauCeti.CylinderSobolev.exists_norm_le_of_memLp_of_jetCoeff_eq_zero`: a solution that is
  square integrable on the strip is bounded on the plane.

## Proof

Write `W_r = [r, r + 1] × [0, 1]` for the unit windows of the strip. Since `M (jet ζ) = 0`, the
local estimate with a term of order zero, `TauCeti.CylinderSobolev.setLIntegral_window_jet_le`
(with `TauCeti.CylinderSobolev.exists_setLIntegral_jet_le` for its constant), bounds the `L²`
norm of `jet ζ` on each `W_r` by a fixed multiple of `‖ζ‖_{L²}`. The Sobolev embedding on unit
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

/-- **Solutions of `∂ₛ + i ∂ₜ + B` are bounded by their `L²` norm.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. There is a constant `C` such that every `C¹` map `ζ` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies `‖ζ z‖ ≤ C ‖ζ‖_{L²(ℝ × [0, 1])}` at every point `z`
of the plane. -/
theorem exists_enorm_le_mul_eLpNorm_of_jetCoeff_eq_zero {M : ℝ × ℝ → F × F × F →L[ℝ] F}
    (hMc : Continuous M) {B : ℝ × ℝ → F →L[ℝ] F} (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    {K : ℝ≥0} (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) :
    ∃ C : ℝ≥0, ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) →
      ∀ z, ‖ζ z‖ₑ ≤ C * eLpNorm ζ 2 stripMeasure := by
  obtain ⟨A₂, hA₂, hA₂u⟩ := exists_setLIntegral_jet_le (F := F) (p := 2) one_lt_two
  obtain ⟨A₃, hA₃, hA₃u⟩ := exists_setLIntegral_jet_le (F := F) (p := 3) (by norm_num)
  obtain ⟨Cq, hCq⟩ := exists_eLpNorm_le_mul_add_eLpNorm_jet (V := F) (q := 3) (by norm_num)
  obtain ⟨Kp, hKp⟩ := exists_enorm_le_mul_add_eLpNorm_jet (V := F) (p := 3) (by norm_num)
  -- The constants of the local estimate at the exponents `2` and `3`.
  set a : ℝ≥0 → ℝ≥0∞ := fun p ↦ 2 ^ ((p : ℝ) - 1) + (2 ^ ((p : ℝ) - 1) * (K : ℝ≥0∞) ^ (p : ℝ) + 1)
  have ha (p : ℝ≥0) (hp : 1 ≤ (p : ℝ)) : a p ≠ ∞ := by
    have h2 : (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
    exact ENNReal.add_ne_top.2 ⟨h2, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h2
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top), ENNReal.one_ne_top⟩⟩
  set c₂ := (A₂ * a 2) ^ (2 : ℝ)⁻¹
  set c₃ := (A₃ * a 3 * 4) ^ (3 : ℝ)⁻¹
  have hc₂ : c₂ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hA₂ (ha 2 (by norm_num)))
  have hc₃ : c₃ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA₃ (ha 3 (by norm_num))) (by norm_num))
  set D := Kp * (2 * (c₃ * (Cq * (3 * c₂))))
  have hD : D ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top hc₃ (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top (by norm_num) hc₂))))
  refine ⟨D.toNNReal, fun ζ hζ hper h0 z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hD]
  set N := eLpNorm ζ 2 stripMeasure
  -- The local estimate, for `M (jet ζ) = 0`, on the unit windows.
  have hwin {p : ℝ≥0} (hp : 1 < p) {A : ℝ≥0∞} (hAu : ∀ ξ : ℝ × ℝ → F, ContDiff ℝ 1 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ c : ℝ,
        ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) ≤
          A * ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
            ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ)) +
          ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ))) (r : ℝ) :
      ∫⁻ z in Icc r (r + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (p : ℝ) ≤
        A * a p * ∫⁻ z in Ioo (r + 1 / 2 - 2) (r + 1 / 2 + 2) ×ˢ Icc 0 1, ‖ζ z‖ₑ ^ (p : ℝ) := by
    have hp0 : (0 : ℝ) < p := by positivity
    have hzero : ∫⁻ z in Ioo (r + 1 / 2 - 2) (r + 1 / 2 + 2) ×ˢ Icc 0 1,
        ‖M z (jet ζ z)‖ₑ ^ (p : ℝ) = 0 := by
      rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Icc)
        (g := fun _ ↦ 0) fun z hz ↦ ?_, lintegral_zero]
      simp [h0 z ⟨mem_univ _, hz.2⟩, ENNReal.zero_rpow_of_pos hp0]
    have h := setLIntegral_window_jet_le hp hMc hM hBK hAu hζ hper (r + 1 / 2)
    rw [hzero, zero_add] at h
    refine (lintegral_mono_set (prod_mono (Icc_subset_Ioo ?_ ?_) le_rfl)).trans h <;> linarith
  -- Step 1: the `L²` norm of `jet ζ` on each unit window is at most `c₂ N`.
  have h₁ (r : ℝ) : eLpNorm (jet ζ) 2 (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤ c₂ * N := by
    refine ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow two_pos ?_
    have hw := hwin one_lt_two hA₂u r
    simp only [NNReal.coe_ofNat, ENNReal.rpow_two] at hw ⊢
    rw [eLpNorm_two_sq_eq_lintegral (continuous_jet hζ).aestronglyMeasurable,
      show N ^ 2 = _ from eLpNorm_two_sq_eq_lintegral hζ.continuous.aestronglyMeasurable]
    refine hw.trans ?_
    gcongr
    exact Measure.restrict_mono (prod_mono (subset_univ _) le_rfl) le_rfl
  -- Step 2: the `L³` norm of `ζ` on each unit window is at most `L = Cq (3 c₂ N)`.
  set L := Cq * (3 * (c₂ * N))
  have h₂ (s : ℝ) :
      eLpNorm ζ ((3 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤ L := by
    refine (hCq hζ hper s).trans ?_
    have h₁' := h₁ (s + 1)
    rw [show s + 1 + 1 = s + 2 by ring] at h₁'
    have h₁'' := h₁ (s - 1)
    rw [sub_add_cancel] at h₁''
    refine mul_le_mul_right ?_ _
    calc _ ≤ c₂ * N + c₂ * N + c₂ * N := add_le_add (add_le_add h₁'' (h₁ s)) h₁'
      _ = 3 * (c₂ * N) := by ring
  -- Step 3: the `L³` norm of `jet ζ` on each unit window is at most `c₃ L`.
  have h₃ (r : ℝ) :
      eLpNorm (jet ζ) ((3 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
        c₃ * L := by
    refine ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow (ρ := ((3 : ℝ≥0) : ℝ)) (by norm_num) ?_
    rw [eLpNorm_nnreal_pow_eq_lintegral (by norm_num) (continuous_jet hζ).aestronglyMeasurable]
    refine (hwin (by norm_num) hA₃u r).trans ?_
    rw [mul_assoc (A₃ * a 3)]
    gcongr
    refine setLIntegral_Ioo_prod_Icc_le_four_mul fun r' _ ↦ ?_
    rw [← eLpNorm_nnreal_pow_eq_lintegral (by norm_num) hζ.continuous.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (h₂ r') (by positivity)
  -- Step 4: Morrey's estimate on the windows.
  have h₃' := h₃ (z.1 - 1)
  rw [sub_add_cancel] at h₃'
  calc ‖ζ z‖ₑ ≤ Kp * (eLpNorm (jet ζ) ((3 : ℝ≥0) : ℝ≥0∞)
        (volume.restrict (Icc (z.1 - 1) z.1 ×ˢ Icc 0 1)) +
        eLpNorm (jet ζ) ((3 : ℝ≥0) : ℝ≥0∞)
          (volume.restrict (Icc z.1 (z.1 + 1) ×ˢ Icc 0 1))) := hKp hζ hper z
    _ ≤ Kp * (c₃ * L + c₃ * L) := mul_le_mul_right (add_le_add h₃' (h₃ z.1)) _
    _ = D * N := by simp only [D, L]; ring

/-- **Square-integrable solutions of `∂ₛ + i ∂ₜ + B` are bounded.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. If `ζ` is `C¹`, `1`-periodic in `t` and square integrable on the strip, and
`M z (jet ζ z) = 0` holds on the strip, then `ζ` is bounded on the plane. -/
theorem exists_norm_le_of_memLp_of_jetCoeff_eq_zero {M : ℝ × ℝ → F × F × F →L[ℝ] F}
    (hMc : Continuous M) {B : ℝ × ℝ → F →L[ℝ] F} (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    {K : ℝ≥0} (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) {ζ : ℝ × ℝ → F}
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
