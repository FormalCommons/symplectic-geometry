/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Embedding
import SymplecticGeometry.Analysis.Sobolev.Cylinder.LocalEstimate
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Window
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Topology.EMetricSpace.Basic

/-!
# Solutions of `∂ₛ + i ∂ₜ + B` on the cylinder are bounded by their local `L²` norm

Let `F` be a finite-dimensional complex inner product space and `M : ℝ × ℝ → F × F × F →L[ℝ] F`
a continuous coefficient field of the form `M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀`, with
`‖B z‖ ≤ K` on the strip `ℝ × [0, 1]`. A `C¹` map `ζ : ℝ × ℝ → F` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies `‖ζ (s, t)‖ ≤ C ‖ζ‖_{L²([s - 6, s + 6] × [0, 1])}` at
every point, with a constant `C` that depends only on `M`. Hence such a `ζ` is bounded by a
multiple of its `L²` norm on the strip, it is bounded when its `L²` norms on the unit windows are,
and it tends to zero at an end of the cylinder, uniformly in `t`, when those norms do.

## Main results

* `TauCeti.CylinderSobolev.exists_setLIntegral_jet_le_of_jetCoeff_eq_zero`: the local `Lᵖ`
  estimate for solutions, `‖jet ζ‖ᵖ` on a window of radius `1` against `‖ζ‖ᵖ` on the window of
  radius `2`.
* `TauCeti.CylinderSobolev.exists_eLpNorm_jet_two_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero`,
  `TauCeti.CylinderSobolev.exists_eLpNorm_three_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero` and
  `TauCeti.CylinderSobolev.exists_eLpNorm_jet_three_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero`:
  on every unit window `W_r = [r, r + 1] × [0, 1]`, the `L²` norm of `jet ζ`, the `L³` norm of `ζ`
  and the `L³` norm of `jet ζ` are at most a fixed multiple of the `L²` norm of `ζ` on a window
  `[r - a, r + b] × [0, 1]` around it.
* `TauCeti.CylinderSobolev.exists_enorm_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero`: the
  pointwise bound `‖ζ (s, t)‖ ≤ C ‖ζ‖_{L²([s - 6, s + 6] × [0, 1])}`, with `C` independent of `ζ`
  and of `s`.
* `TauCeti.CylinderSobolev.exists_enorm_le_mul_eLpNorm_of_jetCoeff_eq_zero`: the pointwise bound
  `‖ζ z‖ ≤ C ‖ζ‖_{L²(ℝ × [0, 1])}`.
* `TauCeti.CylinderSobolev.exists_norm_le_of_eLpNorm_restrict_le_of_jetCoeff_eq_zero` and
  `TauCeti.CylinderSobolev.exists_norm_le_of_memLp_of_jetCoeff_eq_zero`: a solution whose `L²`
  norms on the unit windows are bounded, in particular one that is square integrable on the
  strip, is bounded on the plane.
* `TauCeti.CylinderSobolev.tendstoUniformly_of_tendsto_eLpNorm_restrict_of_jetCoeff_eq_zero`:
  if the `L²` norms of a solution on the unit windows tend to zero along a filter that is
  invariant under translations, then `ζ (s, t)` tends to zero along it, uniformly in `t`.
* `TauCeti.CylinderSobolev.tendstoUniformly_atTop_of_tendsto_eLpNorm_restrict_of_jetCoeff_eq_zero`
  and
  `TauCeti.CylinderSobolev.tendstoUniformly_atBot_of_tendsto_eLpNorm_restrict_of_jetCoeff_eq_zero`:
  its cases `s → ∞` and `s → -∞`.

## Proof

Since `M (jet ζ) = 0`, the local estimate with a term of order zero,
`TauCeti.CylinderSobolev.exists_setLIntegral_jet_le_of_norm_le`, bounds the `L²` norm of
`jet ζ` on each `W_r` by a fixed multiple of the `L²` norm of `ζ` on a window around it. The
Sobolev embedding on unit windows, `TauCeti.CylinderSobolev.exists_eLpNorm_le_mul_add_eLpNorm_jet`,
turns this into a bound on the `L³` norm of `ζ` on each `W_r`. Four unit windows cover the window
`(c - 2, c + 2) × [0, 1]` (`MeasureTheory.setLIntegral_Ioo_prod_Icc_le_four_mul`), so the local
estimate, now at the exponent `3`, bounds the `L³` norm of `jet ζ` on each `W_r`; Morrey's
estimate on windows, `TauCeti.CylinderSobolev.exists_enorm_le_mul_add_eLpNorm_jet`, gives the
pointwise bound. Every constant is independent of the window, so the bound is uniform, and each
step enlarges the window by a fixed amount. The window `[s - 6, s + 6] × [0, 1]` is covered by
twelve unit windows (`MeasureTheory.eLpNorm_restrict_Icc_prod_Icc_le_sum`), which gives the two
consequences for the norms on unit windows.

This is the usual bootstrap of interior elliptic estimates and Sobolev embeddings in dimension
two; see [McDuffSalamon2012, Appendix B] for these estimates.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open Complex MeasureTheory Set Topology
open Filter (Tendsto atTop atBot)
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
  obtain ⟨A, hA, hAu⟩ := exists_setLIntegral_jet_le_of_norm_le (F := F) hp K
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  refine ⟨A.toNNReal, fun ζ hζ hper h0 c ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hA]
  have hzero : ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖M z (jet ζ z)‖ₑ ^ (p : ℝ) = 0 := by
    rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Icc)
      (g := fun _ ↦ 0) fun z hz ↦ ?_, lintegral_zero]
    simp [h0 z ⟨mem_univ _, hz.2⟩, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp1)]
  have h := hAu M B hMc hM hBK ζ hζ hper c
  rwa [hzero, zero_add] at h

/-- **Local `L²` bounds on the jet of a solution of `∂ₛ + i ∂ₜ + B`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. There is a constant `C` such that every `C¹` map `ζ` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies
`‖jet ζ‖_{L²([r, r + 1] × [0, 1])} ≤ C ‖ζ‖_{L²([r - 2, r + 3] × [0, 1])}` for every `r`. -/
theorem exists_eLpNorm_jet_two_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) :
    ∃ C : ℝ≥0, ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) → ∀ r : ℝ,
      eLpNorm (jet ζ) 2 (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
        C * eLpNorm ζ 2 (volume.restrict (Icc (r - 2) (r + 3) ×ˢ Icc 0 1)) := by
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
  refine Ioo_subset_Icc_self.trans (Icc_subset_Icc ?_ ?_)
  · linarith
  · linarith

/-- **Local `L³` bounds on a solution of `∂ₛ + i ∂ₜ + B`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. There is a constant `C` such that every `C¹` map `ζ` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies
`‖ζ‖_{L³([s, s + 1] × [0, 1])} ≤ C ‖ζ‖_{L²([s - 3, s + 4] × [0, 1])}` for every `s`. -/
theorem exists_eLpNorm_three_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) :
    ∃ C : ℝ≥0, ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) → ∀ s : ℝ,
      eLpNorm ζ ((3 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
        C * eLpNorm ζ 2 (volume.restrict (Icc (s - 3) (s + 4) ×ˢ Icc 0 1)) := by
  obtain ⟨c, hc⟩ := exists_eLpNorm_jet_two_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero hMc hM hBK
  obtain ⟨Cq, hCq⟩ := exists_eLpNorm_le_mul_add_eLpNorm_jet (V := F) (q := 3) (by norm_num)
  refine ⟨Cq * (3 * c), fun ζ hζ hper h0 s ↦ (hCq hζ hper s).trans ?_⟩
  set N := eLpNorm ζ 2 (volume.restrict (Icc (s - 3) (s + 4) ×ˢ Icc 0 1))
  have hN : ∀ r, s - 1 ≤ r → r ≤ s + 1 →
      eLpNorm (jet ζ) 2 (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤ c * N := fun r h₁ h₂ ↦
    (hc ζ hζ hper h0 r).trans (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono
      (prod_mono (Icc_subset_Icc (by linarith) (by linarith)) le_rfl) le_rfl)) _)
  have h₁ := hN (s - 1) le_rfl (by linarith)
  rw [sub_add_cancel] at h₁
  have h₃ := hN (s + 1) (by linarith) le_rfl
  rw [show s + 1 + 1 = s + 2 by ring] at h₃
  calc _ ≤ (Cq : ℝ≥0∞) * (c * N + c * N + c * N) :=
        mul_le_mul_right (add_le_add (add_le_add h₁ (hN s (by linarith) (by linarith))) h₃) _
    _ = _ := by push_cast; ring

/-- **Local `L³` bounds on the jet of a solution of `∂ₛ + i ∂ₜ + B`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. There is a constant `C` such that every `C¹` map `ζ` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies
`‖jet ζ‖_{L³([r, r + 1] × [0, 1])} ≤ C ‖ζ‖_{L²([r - 5, r + 6] × [0, 1])}` for every `r`. -/
theorem exists_eLpNorm_jet_three_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) :
    ∃ C : ℝ≥0, ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) → ∀ r : ℝ,
      eLpNorm (jet ζ) ((3 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
        C * eLpNorm ζ 2 (volume.restrict (Icc (r - 5) (r + 6) ×ˢ Icc 0 1)) := by
  obtain ⟨A, hA⟩ := exists_setLIntegral_jet_le_of_jetCoeff_eq_zero (p := 3) (by norm_num)
    hMc hM hBK
  obtain ⟨L, hL⟩ := exists_eLpNorm_three_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero hMc hM hBK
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
  refine setLIntegral_Ioo_prod_Icc_le_four_mul fun r' hr' ↦ ?_
  have hr'₁ : r - 2 ≤ r' ∧ r' ≤ r + 2 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;> constructor <;> linarith
  rw [← eLpNorm_nnreal_pow_eq_lintegral (by norm_num) hζ.continuous.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ((hL ζ hζ hper h0 r').trans (mul_le_mul_right ?_ _)) (by positivity)
  exact eLpNorm_mono_measure _ (Measure.restrict_mono
    (prod_mono (Icc_subset_Icc (by linarith) (by linarith)) le_rfl) le_rfl)

/-- **Solutions of `∂ₛ + i ∂ₜ + B` are bounded by their local `L²` norm.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. There is a constant `C` such that every `C¹` map `ζ` of period one in `t` with
`M z (jet ζ z) = 0` on the strip satisfies
`‖ζ (s, t)‖ ≤ C ‖ζ‖_{L²([s - 6, s + 6] × [0, 1])}` at every point `(s, t)` of the plane. -/
theorem exists_enorm_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) :
    ∃ C : ℝ≥0, ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) →
      ∀ z, ‖ζ z‖ₑ ≤ C * eLpNorm ζ 2 (volume.restrict (Icc (z.1 - 6) (z.1 + 6) ×ˢ Icc 0 1)) := by
  obtain ⟨c, hc⟩ := exists_eLpNorm_jet_three_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero hMc hM hBK
  obtain ⟨Kp, hKp⟩ := exists_enorm_le_mul_add_eLpNorm_jet (V := F) (p := 3) (by norm_num)
  refine ⟨Kp * (2 * c), fun ζ hζ hper h0 z ↦ (hKp hζ hper z).trans ?_⟩
  set N := eLpNorm ζ 2 (volume.restrict (Icc (z.1 - 6) (z.1 + 6) ×ˢ Icc 0 1))
  have hN : ∀ r, z.1 - 1 ≤ r → r ≤ z.1 → eLpNorm (jet ζ) ((3 : ℝ≥0) : ℝ≥0∞)
      (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤ c * N := fun r h₁ h₂ ↦
    (hc ζ hζ hper h0 r).trans (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono
      (prod_mono (Icc_subset_Icc (by linarith) (by linarith)) le_rfl) le_rfl)) _)
  have h₁ := hN (z.1 - 1) le_rfl (by linarith)
  rw [sub_add_cancel] at h₁
  calc _ ≤ (Kp : ℝ≥0∞) * (c * N + c * N) :=
        mul_le_mul_right (add_le_add h₁ (hN z.1 (by linarith) le_rfl)) _
    _ = _ := by push_cast; ring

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
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero hMc hM hBK
  exact ⟨C, fun ζ hζ hper h0 z ↦ (hC ζ hζ hper h0 z).trans (mul_le_mul_right
    (eLpNorm_mono_measure _ (Measure.restrict_mono (prod_mono (subset_univ _) le_rfl) le_rfl)) _)⟩

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The `L²` norm on `[s - 6, s + 6] × [0, 1]` is at most the sum of the `L²` norms on the twelve
unit windows that cover it. -/
private theorem eLpNorm_restrict_Icc_le_sum (ζ : ℝ × ℝ → F) (s : ℝ) :
    eLpNorm ζ 2 (volume.restrict (Icc (s - 6) (s + 6) ×ˢ Icc 0 1)) ≤
      ∑ i ∈ Finset.range 12,
        eLpNorm ζ 2 (volume.restrict (Icc (s - 6 + i) (s - 6 + i + 1) ×ˢ Icc 0 1)) := by
  convert eLpNorm_restrict_Icc_prod_Icc_le_sum ζ one_le_two (s - 6) 12 using 5
  push_cast; ring

/-- **Solutions of `∂ₛ + i ∂ₜ + B` with bounded local `L²` norms are bounded.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. If `ζ` is `C¹`, `1`-periodic in `t`, satisfies `M z (jet ζ z) = 0` on the
strip, and its `L²` norms on the unit windows `[s, s + 1] × [0, 1]` are bounded by `D`, then `ζ`
is bounded on the plane. -/
theorem exists_norm_le_of_eLpNorm_restrict_le_of_jetCoeff_eq_zero (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) {ζ : ℝ × ℝ → F}
    (hζ : ContDiff ℝ 1 ζ) (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (h0 : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0) {D : ℝ≥0}
    (hD : ∀ s, eLpNorm ζ 2 (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤ D) :
    ∃ C : ℝ, ∀ z, ‖ζ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero hMc hM hBK
  refine ⟨C * (12 * D), fun z ↦ ?_⟩
  have h := (hC ζ hζ hper h0 z).trans (mul_le_mul_right ((eLpNorm_restrict_Icc_le_sum ζ z.1).trans
    (Finset.sum_le_sum fun i _ ↦ hD _)) _)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ofReal_norm] at h
  have h' : ENNReal.ofReal ‖ζ z‖ ≤ ENNReal.ofReal (C * (12 * D)) := by
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_mul (by norm_num)]
    simpa using h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'

/-- **Solutions of `∂ₛ + i ∂ₜ + B` decay where their local `L²` norms do.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`, and `l` a filter on `ℝ` that every translation `s ↦ s + c` maps into itself.
If `ζ` is `C¹`, `1`-periodic in `t`, satisfies `M z (jet ζ z) = 0` on the strip, and its `L²`
norms on the unit windows `[s, s + 1] × [0, 1]` tend to zero along `l`, then `ζ (s, t) → 0` along
`l`, uniformly in `t`. -/
theorem tendstoUniformly_of_tendsto_eLpNorm_restrict_of_jetCoeff_eq_zero {l : Filter ℝ}
    (hl : ∀ c : ℝ, Tendsto (· + c) l l) (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) {ζ : ℝ × ℝ → F}
    (hζ : ContDiff ℝ 1 ζ) (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (h0 : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0)
    (hlim : Tendsto (fun s ↦ eLpNorm ζ 2 (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1))) l (𝓝 0)) :
    TendstoUniformly (fun s t ↦ ζ (s, t)) 0 l := by
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_restrict_of_jetCoeff_eq_zero hMc hM hBK
  set g : ℝ → ℝ≥0∞ := fun s ↦ C * ∑ i ∈ Finset.range 12,
    eLpNorm ζ 2 (volume.restrict (Icc (s - 6 + i) (s - 6 + i + 1) ×ˢ Icc 0 1))
  have hg : Tendsto g l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (tendsto_finsetSum (Finset.range 12)
      fun i _ ↦ hlim.comp (hl (-6 + i))) (Or.inr ENNReal.coe_ne_top)
    simp only [Finset.sum_const_zero, mul_zero] at h
    refine h.congr fun s ↦ ?_
    simp only [g, Function.comp_apply, ← add_assoc, ← sub_eq_add_neg]
  have hle : ∀ s t, ‖ζ (s, t)‖ₑ ≤ g s := fun s t ↦
    (hC ζ hζ hper h0 (s, t)).trans (mul_le_mul_right (eLpNorm_restrict_Icc_le_sum ζ s) _)
  rw [← tendstoUniformlyOn_univ]
  exact TauCeti.tendstoUniformlyOn_of_edist_le hg
    (.of_forall fun s t _ ↦ by simpa [eDist_eq_eNorm_sub] using hle s t)

/-- **Solutions of `∂ₛ + i ∂ₜ + B` decay where their local `L²` norms do, as `s → ∞`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. If `ζ` is `C¹`, `1`-periodic in `t`, satisfies `M z (jet ζ z) = 0` on the
strip, and its `L²` norms on the unit windows `[s, s + 1] × [0, 1]` tend to zero as `s → ∞`, then
`ζ (s, t) → 0` as `s → ∞`, uniformly in `t`. -/
theorem tendstoUniformly_atTop_of_tendsto_eLpNorm_restrict_of_jetCoeff_eq_zero
    (hMc : Continuous M) (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) {ζ : ℝ × ℝ → F}
    (hζ : ContDiff ℝ 1 ζ) (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (h0 : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0)
    (hlim : Tendsto (fun s ↦ eLpNorm ζ 2 (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)))
      atTop (𝓝 0)) :
    TendstoUniformly (fun s t ↦ ζ (s, t)) 0 atTop :=
  tendstoUniformly_of_tendsto_eLpNorm_restrict_of_jetCoeff_eq_zero
    (fun c ↦ Filter.tendsto_atTop_add_const_right _ c Filter.tendsto_id) hMc hM hBK hζ hper h0 hlim

/-- **Solutions of `∂ₛ + i ∂ₜ + B` decay where their local `L²` norms do, as `s → -∞`.** Let
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` be a continuous coefficient field with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. If `ζ` is `C¹`, `1`-periodic in `t`, satisfies `M z (jet ζ z) = 0` on the
strip, and its `L²` norms on the unit windows `[s, s + 1] × [0, 1]` tend to zero as `s → -∞`,
then `ζ (s, t) → 0` as `s → -∞`, uniformly in `t`. -/
theorem tendstoUniformly_atBot_of_tendsto_eLpNorm_restrict_of_jetCoeff_eq_zero
    (hMc : Continuous M) (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) {ζ : ℝ × ℝ → F}
    (hζ : ContDiff ℝ 1 ζ) (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (h0 : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, M z (jet ζ z) = 0)
    (hlim : Tendsto (fun s ↦ eLpNorm ζ 2 (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)))
      atBot (𝓝 0)) :
    TendstoUniformly (fun s t ↦ ζ (s, t)) 0 atBot :=
  tendstoUniformly_of_tendsto_eLpNorm_restrict_of_jetCoeff_eq_zero
    (fun c ↦ Filter.tendsto_atBot_add_const_right _ c Filter.tendsto_id) hMc hM hBK hζ hper h0 hlim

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
