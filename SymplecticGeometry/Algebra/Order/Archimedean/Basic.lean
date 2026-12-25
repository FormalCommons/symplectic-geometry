/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Induction in steps of bounded length in an archimedean ordered additive monoid

A supplement to `Mathlib.Algebra.Order.Archimedean.Basic`. In an archimedean, linearly ordered
cancellative additive monoid `K` in which `a ≤ b` gives `c` with `b = a + c` (such as `ℕ`,
`ℤ`, `ℚ` or `ℝ`), let `h > 0`. A property that holds at `0`, and passes from `u ≥ 0` to
`v + u` for each `v ∈ (0, h]` with `u + v ≤ t`, holds on all of `[0, t]`
(`SymplecticGeometry.forall_mem_Icc_of_step`).

The proof is an induction on an `n : ℕ` with `u ≤ n • h`, which `Archimedean.arch` gives. The
archimedean property cannot be dropped: in a non-archimedean ordered field, steps of an
infinitesimal length `h` never reach `1` from `0`.
-/

public section

namespace SymplecticGeometry

open Set

/-- **Induction on `[0, t]` in steps of length at most `h`.** In an archimedean, linearly
ordered cancellative additive monoid in which `a ≤ b` gives `c` with `b = a + c`, let `h > 0`.
If `P 0` holds, and `P u` implies `P (v + u)` whenever `0 ≤ u`, `0 < v ≤ h` and `u + v ≤ t`,
then `P u` holds for every `u ∈ [0, t]`. -/
theorem forall_mem_Icc_of_step {K : Type*} [AddCommMonoid K] [LinearOrder K]
    [IsOrderedCancelAddMonoid K] [ExistsAddOfLE K] [Archimedean K] {t h : K} {P : K → Prop}
    (hh : 0 < h) (h0 : P 0)
    (hstep : ∀ u ≥ (0 : K), ∀ v ∈ Ioc (0 : K) h, u + v ≤ t → P u → P (v + u)) :
    ∀ u ∈ Icc 0 t, P u := by
  -- By induction on `n`, `P u` holds at every `u ∈ [0, t]` with `u ≤ n • h`.
  suffices H : ∀ n : ℕ, ∀ u ∈ Icc 0 t, u ≤ n • h → P u from
    fun u hu ↦ (Archimedean.arch u hh).elim fun n hn ↦ H n u hu hn
  intro n
  induction n with
  | zero =>
    rintro u ⟨hu0, -⟩ hu
    obtain rfl : u = 0 := le_antisymm (by simpa using hu) hu0
    exact h0
  | succ n ih =>
    rintro u ⟨hu0, hut⟩ hu
    rcases le_or_gt u (n • h) with hun | hnu
    · exact ih u ⟨hu0, hut⟩ hun
    · obtain ⟨v, rfl⟩ := exists_add_of_le hnu.le
      have hnh : 0 ≤ n • h := nsmul_nonneg hh.le n
      have hv : v ∈ Ioc 0 h :=
        ⟨pos_of_lt_add_right hnu, le_of_add_le_add_left (by rwa [succ_nsmul] at hu)⟩
      rw [add_comm]
      exact hstep _ hnh v hv hut (ih _ ⟨hnh, le_of_add_le_of_nonneg_left hut hv.1.le⟩ le_rfl)

end SymplecticGeometry

end
