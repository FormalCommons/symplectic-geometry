/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.InnerProductSpace.Calculus
import SymplecticGeometry.Analysis.Calculus.FDeriv.Radial
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial smooth cut-offs on a real inner product space

For `0 ≤ a < b` there is a function `h : ℝ → ℝ` with values in `[0, 1]`, equal to `1` on
`[-a, a]` and to `0` outside `[-b, b]`, such that `z ↦ h ‖z‖` is smooth on any real inner
product space (`SymplecticGeometry.exists_contDiff_norm_cutoff`). It is
`t ↦ Real.smoothTransition ((b² - t²) / (b² - a²))`, which is smooth in `‖z‖²`. Being a
function of the norm, it is invariant under every map that preserves the norm, which Mathlib's
`ContDiffBump`, built from a chosen `ContDiffBumpBase`, is not known to be.

The profile is that of Tau Ceti's private `smoothTransition_radial_cutoff`
(`TauCeti/Analysis/Calculus/BumpFunction/Cutoff.lean`), centred at `0`.

For a cut-off `χ : ℝ → ℝ` that vanishes on `(-∞, 1]` and a scale `ρ`, the radial factor
`z ↦ χ (‖z‖ / ρ)` is `Cⁿ` when `χ` is (`SymplecticGeometry.contDiff_cutoff_norm_div`), and for
`ρ > 0` its derivative has norm at most `B / ρ` when `|χ'| ≤ B`
(`SymplecticGeometry.norm_fderiv_cutoff_norm_div_le`). Both follow from the library's
`ContDiff.comp_norm_of_eventuallyEq_const` and `norm_fderiv_comp_norm_le` for radial functions.
-/

public section

open Set
open scoped ContDiff

namespace SymplecticGeometry

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For `0 ≤ a < b`, a function `h : ℝ → ℝ` with values in `[0, 1]`, equal to `1` where
`|t| ≤ a` and to `0` where `b < |t|`, such that `z ↦ h ‖z‖` is smooth on the real inner product
space `V`. -/
theorem exists_contDiff_norm_cutoff {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ (fun z : V ↦ h ‖z‖) ∧ (∀ t, h t ∈ Icc 0 1) ∧
      (∀ t, |t| ≤ a → h t = 1) ∧ ∀ t, b < |t| → h t = 0 := by
  have hD : 0 < b ^ 2 - a ^ 2 := by nlinarith
  refine ⟨fun t ↦ Real.smoothTransition ((b ^ 2 - t ^ 2) / (b ^ 2 - a ^ 2)),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _),
    fun _ ↦ Real.smoothTransition.mem_Icc _,
    fun t ht ↦ Real.smoothTransition.one_of_one_le ?_,
    fun t ht ↦ Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hD.le)⟩
  · rw [le_div_iff₀ hD, one_mul, ← sq_abs t]
    nlinarith [abs_nonneg t]
  · rw [← sq_abs t]
    nlinarith

variable {V} {χ : ℝ → ℝ} {ρ : ℝ}

/-- The radial factor `z ↦ χ (‖z‖ / ρ)` is `Cⁿ` on `V` when `χ` is `Cⁿ` and vanishes on
`(-∞, 1]`. -/
theorem contDiff_cutoff_norm_div {n : WithTop ℕ∞} (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ : ContDiff ℝ n χ) : ContDiff ℝ n fun z : V ↦ χ (‖z‖ / ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · have : (fun z : V ↦ χ (‖z‖ / ρ)) = fun _ ↦ 0 := funext fun z ↦
      hχ0 _ ((div_nonpos_of_nonneg_of_nonpos (norm_nonneg z) hρ).trans zero_le_one)
    rw [this]
    exact contDiff_const
  refine (hχ.comp (contDiff_id.div_const ρ)).comp_norm_of_eventuallyEq_const ?_
  filter_upwards [Iio_mem_nhds hρ] with t ht
  simp only [Function.comp_apply, id, zero_div]
  rw [hχ0 _ ((div_le_one hρ).2 (le_of_lt ht)), hχ0 0 zero_le_one]

/-- For `ρ > 0`, the radial factor `z ↦ χ (‖z‖ / ρ)` has derivative of norm at most `B / ρ`
when `|χ'| ≤ B`. -/
theorem norm_fderiv_cutoff_norm_div_le (hρ : 0 < ρ) {B : ℝ} (hB : ∀ t, |deriv χ t| ≤ B)
    (z : V) : ‖fderiv ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z‖ ≤ B / ρ := by
  refine (norm_fderiv_comp_norm_le (fun t ↦ χ (t / ρ)) z).trans ?_
  have : deriv (fun t ↦ χ (t / ρ)) ‖z‖ = ρ⁻¹ * deriv χ (‖z‖ / ρ) := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using deriv_comp_mul_left (f := χ) ρ⁻¹ ‖z‖
  rw [this, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hρ, inv_mul_eq_div]
  gcongr
  exact hB _

end SymplecticGeometry

end
