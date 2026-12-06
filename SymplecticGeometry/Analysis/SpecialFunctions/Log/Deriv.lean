/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothness of the real logarithm on the positive reals

Mathlib's `Real.contDiffOn_log` states that `Real.log` is `C^n` on `{0}ᶜ`. This file restricts
it to the open half-line `(0, ∞)` (`Real.contDiffOn_log_Ioi`), the domain on which the
logarithm is usually composed with positive quantities such as squared norms.

It also treats `u ↦ √(log (u / δ))` for `δ > 0`, which vanishes at `δ`: it is continuous on
`[δ, ∞)` (`Real.continuousOn_sqrt_log_div`), and its derivative at `u > δ` is
`1 / (2 u √(log (u / δ)))` (`Real.hasDerivAt_sqrt_log_div`). Finally, `r ↦ -log (c - r)` is
`C^n` at every `r < c` (`Real.contDiffAt_neg_log_sub`), with derivative `(c - r)⁻¹`
(`Real.hasDerivAt_neg_log_sub`) and second derivative `((c - r) ^ 2)⁻¹`
(`Real.iteratedDeriv_two_neg_log_sub`) there.

Its sublevel sets are half-lines: for `r < c`, `-log (c - r) ≤ t` iff `r ≤ c - e^{-t}`
(`Real.neg_log_sub_le_iff`). Composed with a function `ρ < c` on a set `Ω` of a topological
space, this puts each sublevel set `{x ∈ Ω | -log (c - ρ x) ≤ t}` in
`closure Ω ∩ {ρ ≤ c - e^{-t}}` (`SymplecticGeometry.setOf_neg_log_sub_le_subset`).
-/

public section

open scoped ContDiff

namespace Real

/-- The real logarithm is `C^n` on `(0, ∞)`, for every order `n`. -/
theorem contDiffOn_log_Ioi {n : ℕ∞ω} : ContDiffOn ℝ n log (Set.Ioi 0) :=
  fun _ hx ↦ (contDiffAt_log.2 (ne_of_gt hx)).contDiffWithinAt

variable {δ : ℝ}

/-- For `δ > 0`, `u ↦ √(log (u / δ))` is continuous on `[δ, ∞)`. -/
theorem continuousOn_sqrt_log_div (hδ : 0 < δ) :
    ContinuousOn (fun u ↦ √(log (u / δ))) (Set.Ici δ) := by
  refine (ContinuousOn.log (continuousOn_id.div_const δ) fun u hu ↦ ?_).sqrt
  have : 0 < u / δ := div_pos (hδ.trans_le hu) hδ
  exact this.ne'

/-- The derivative of `u ↦ √(log (u / δ))` at `u > δ > 0` is `1 / (2 u √(log (u / δ)))`. -/
theorem hasDerivAt_sqrt_log_div (hδ : 0 < δ) {u : ℝ} (hu : δ < u) :
    HasDerivAt (fun u ↦ √(log (u / δ))) (1 / (2 * u * √(log (u / δ)))) u := by
  have hu₀ : 0 < u := hδ.trans hu
  have hL : 0 < log (u / δ) := log_pos ((one_lt_div hδ).2 hu)
  have h := (((hasDerivAt_id' u).div_const δ).log (div_pos hu₀ hδ).ne').sqrt hL.ne'
  convert h using 1
  field_simp

/-- For `r < c`, the derivative of `r ↦ -log (c - r)` at `r` is `(c - r)⁻¹`. -/
theorem hasDerivAt_neg_log_sub {c r : ℝ} (hr : r < c) :
    HasDerivAt (fun r ↦ -log (c - r)) (c - r)⁻¹ r :=
  (((hasDerivAt_id' r).const_sub c).log (sub_ne_zero.2 hr.ne')).neg.congr_deriv (by simp [neg_div])

/-- For `r < c`, the function `r ↦ -log (c - r)` is `C^n` at `r`, for every order `n`. -/
theorem contDiffAt_neg_log_sub {n : ℕ∞ω} {c r : ℝ} (hr : r < c) :
    ContDiffAt ℝ n (fun r ↦ -log (c - r)) r :=
  ((contDiffAt_log.2 (sub_ne_zero.2 hr.ne')).comp r (contDiffAt_const.sub contDiffAt_id)).neg

/-- For `r < c`, the second derivative of `r ↦ -log (c - r)` at `r` is `((c - r) ^ 2)⁻¹`. -/
theorem iteratedDeriv_two_neg_log_sub {c r : ℝ} (hr : r < c) :
    iteratedDeriv 2 (fun r ↦ -log (c - r)) r = ((c - r) ^ 2)⁻¹ := by
  have hderiv : deriv (fun r ↦ -log (c - r)) =ᶠ[nhds r] fun r ↦ (c - r)⁻¹ :=
    Filter.eventually_of_mem (Iio_mem_nhds hr) fun r hr ↦ (hasDerivAt_neg_log_sub hr).deriv
  have hd : HasDerivAt (fun r ↦ (c - r)⁻¹) (-(-1) / (c - r) ^ 2) r :=
    ((hasDerivAt_id' r).const_sub c).inv (sub_ne_zero.2 hr.ne')
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv.deriv_eq, hd.deriv, neg_neg, one_div]

/-- For `r < c`, `-log (c - r) ≤ t` if and only if `r ≤ c - exp (-t)`. -/
theorem neg_log_sub_le_iff {c r t : ℝ} (hr : r < c) : -log (c - r) ≤ t ↔ r ≤ c - exp (-t) := by
  rw [neg_le, le_log_iff_exp_le (sub_pos.2 hr), le_sub_comm]

end Real

namespace SymplecticGeometry

open Set

/-- If `ρ < c` on `Ω`, the points of `Ω` where `-log (c - ρ)` is at most `t` are points of
`closure Ω` where `ρ ≤ c - e^{-t}`. -/
theorem setOf_neg_log_sub_le_subset {M : Type*} [TopologicalSpace M] {ρ : M → ℝ} {c : ℝ}
    {Ω : Set M} (hρc : ∀ x ∈ Ω, ρ x < c) (t : ℝ) :
    {x ∈ Ω | -Real.log (c - ρ x) ≤ t} ⊆ closure Ω ∩ ρ ⁻¹' Iic (c - Real.exp (-t)) :=
  fun x ⟨hxΩ, hxt⟩ ↦ ⟨subset_closure hxΩ, (Real.neg_log_sub_le_iff (hρc x hxΩ)).1 hxt⟩

end SymplecticGeometry

end
