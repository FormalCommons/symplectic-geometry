/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Induction over real times in steps of length at most one

A supplement to `Mathlib.Algebra.Order.Archimedean.Real.Basic`: a property of real numbers that
holds at `0`, and passes from `u ≥ 0` to `v + u` for each `v ∈ (0, 1]` with `u + v ≤ t`, holds on
all of `[0, t]` (`Real.forall_mem_Icc_of_step`). The proof is an induction on `⌈u⌉₊`.
-/

public section

open Set

namespace Real

/-- **Induction on `[0, t]` in steps of length at most one.** If `P 0` holds, and `P u` implies
`P (v + u)` whenever `0 ≤ u`, `0 < v ≤ 1` and `u + v ≤ t`, then `P u` holds for every
`u ∈ [0, t]`. -/
theorem forall_mem_Icc_of_step {t : ℝ} {P : ℝ → Prop} (h0 : P 0)
    (hstep : ∀ u ≥ (0 : ℝ), ∀ v ∈ Ioc (0 : ℝ) 1, u + v ≤ t → P u → P (v + u)) :
    ∀ u ∈ Icc 0 t, P u := by
  -- By induction on `n`, `P u` holds at every time `u ∈ [0, t]` with `u ≤ n`.
  suffices h : ∀ n : ℕ, ∀ u ∈ Icc 0 t, u ≤ n → P u from
    fun u hu ↦ h ⌈u⌉₊ u hu (Nat.le_ceil u)
  intro n
  induction n with
  | zero =>
    rintro u ⟨hu0, -⟩ hu
    obtain rfl : u = 0 := le_antisymm (by simpa using hu) hu0
    exact h0
  | succ n ih =>
    rintro u ⟨hu0, hut⟩ hu
    rcases le_or_gt u n with hun | hnu
    · exact ih u ⟨hu0, hut⟩ hun
    · have hv : u - n ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by push_cast at hu; linarith⟩
      have hnt : (n : ℝ) ∈ Icc 0 t := ⟨n.cast_nonneg, by linarith⟩
      have := hstep n n.cast_nonneg (u - n) hv (by linarith) (ih n hnt le_rfl)
      rwa [sub_add_cancel] at this

end Real

end
