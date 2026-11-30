/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ConcaveTruncation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Deriv
import SymplecticGeometry.Order.Monotone.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bounds for the concave truncation

Tau Ceti's concave truncation `TauCeti.concaveTruncation a b` is the primitive of
`x ↦ 1 - τ((x - a) / (b - a))` that is the identity up to `a`, where `τ = Real.smoothTransition`.
This file adds to Tau Ceti's API for it:

* its second derivative, `-τ'((x - a) / (b - a)) / (b - a)`
  (`TauCeti.hasDerivAt_deriv_concaveTruncation`, `TauCeti.deriv_deriv_concaveTruncation`), and
  the lower bound `-2 / (b - a)` on it for `a ≤ b`
  (`TauCeti.neg_two_div_le_deriv_deriv_concaveTruncation`), from `τ' ≤ 2`;
* for `a < b`, the upper bound `b` (`TauCeti.concaveTruncation_le_right`), since the truncation is
  monotone and constant from `b` on, and the lower bound `x - (x - a) ^ 2 / (b - a)`
  (`TauCeti.sub_sq_div_le_concaveTruncation`), from `τ y ≤ 2 y` for `y ≥ 0`.

The bounds on `τ` come from
`SymplecticGeometry/Analysis/SpecialFunctions/SmoothTransition/Deriv.lean`. The statements
involve only Tau Ceti's `concaveTruncation` and, for the second derivative, the derivative of
`Real.smoothTransition`, so once those bounds on `τ` are in Tau Ceti, this file could move to
Tau Ceti's `TauCeti/Analysis/SpecialFunctions/ConcaveTruncation.lean`.
-/

public section

namespace TauCeti

/-- The second derivative of the concave truncation is `-τ' ((s - a) / (b - a)) / (b - a)`. -/
theorem hasDerivAt_deriv_concaveTruncation (a b s : ℝ) :
    HasDerivAt (deriv (concaveTruncation a b))
      (-(deriv Real.smoothTransition ((s - a) / (b - a)) / (b - a))) s := by
  rw [funext (deriv_concaveTruncation a b)]
  have h := ((((hasDerivAt_id' s).sub_const a).div_const (b - a)).smoothTransition).const_sub 1
  convert h using 1
  ring

/-- The second derivative of the concave truncation is `-τ' ((s - a) / (b - a)) / (b - a)`. -/
@[simp]
theorem deriv_deriv_concaveTruncation (a b s : ℝ) :
    deriv (deriv (concaveTruncation a b)) s =
      -(deriv Real.smoothTransition ((s - a) / (b - a)) / (b - a)) :=
  (hasDerivAt_deriv_concaveTruncation a b s).deriv

/-- For `a ≤ b`, the second derivative of the concave truncation is at least `-2 / (b - a)`. -/
theorem neg_two_div_le_deriv_deriv_concaveTruncation {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    -(2 / (b - a)) ≤ deriv (deriv (concaveTruncation a b)) s := by
  rw [deriv_deriv_concaveTruncation, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (Real.smoothTransition.deriv_le_two _) (sub_nonneg.2 hab)

/-- For `a < b`, the concave truncation is at most `b`. -/
theorem concaveTruncation_le_right {a b : ℝ} (hab : a < b) (s : ℝ) :
    concaveTruncation a b s ≤ b :=
  ((monotone_concaveTruncation a b).ge_of_eqOn_Ici
    (fun _ h ↦ concaveTruncation_of_right_le hab h) s).trans (concaveTruncation_le_self hab.le b)

/-- For `a < b`, the concave truncation falls short of the identity by at most
`(s - a) ^ 2 / (b - a)`. -/
theorem sub_sq_div_le_concaveTruncation {a b : ℝ} (hab : a < b) (s : ℝ) :
    s - (s - a) ^ 2 / (b - a) ≤ concaveTruncation a b s := by
  rcases le_total s a with h | h
  · rw [concaveTruncation_of_le_left hab.le h]
    exact sub_le_self s (div_nonneg (sq_nonneg _) (sub_pos.2 hab).le)
  have hba := sub_pos.2 hab
  let g : ℝ → ℝ := fun x ↦ concaveTruncation a b x - (x - (x - a) ^ 2 / (b - a))
  have hg : ∀ x, HasDerivAt g
      (1 - Real.smoothTransition ((x - a) / (b - a)) - (1 - 2 * ((x - a) / (b - a)))) x := by
    intro x
    refine HasDerivAt.congr_deriv ((hasDerivAt_concaveTruncation a b x).sub ((hasDerivAt_id' x).sub
      ((((hasDerivAt_id' x).sub_const a).pow 2).div_const (b - a)))) ?_
    field_simp
    ring
  have hm : MonotoneOn g (Set.Ici a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      (fun x _ ↦ (hg x).continuousAt.continuousWithinAt) (fun x _ ↦ (hg x).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have := Real.smoothTransition.le_two_mul (div_nonneg (sub_nonneg.2 (le_of_lt hx)) hba.le)
    linarith
  have := hm Set.self_mem_Ici h h
  simp only [g, concaveTruncation_left, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero] at this
  linarith

end TauCeti

end
