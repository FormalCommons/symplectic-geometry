/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Union

/-!
# The intervals of a subdivision indexed by `Fin`

For `τ : Fin (n + 1) → α` with values in a linear order, the half-open intervals
`[τ i, τ (i + 1))` cover `[τ 0, τ n)` (`Fin.exists_mem_Ico_castSucc_succ`). This is Mathlib's
`Set.Ico_subset_biUnion_Ico`, for sequences indexed by `ℕ`, applied to `k ↦ τ (min k n)`. When
`τ` is monotone the intervals are pairwise disjoint, which is Mathlib's
`Monotone.pairwise_disjoint_on_Ico_succ` together with `Fin.orderSucc_castSucc`.
-/

public section

namespace Fin

open Set

variable {α : Type*} [LinearOrder α] {n : ℕ} {τ : Fin (n + 1) → α}

/-- For `τ : Fin (n + 1) → α`, a point `s` with `τ 0 ≤ s < τ n` lies in some half-open interval
`[τ i, τ (i + 1))`. -/
theorem exists_mem_Ico_castSucc_succ {s : α} (h₀ : τ 0 ≤ s) (hn : s < τ (Fin.last n)) :
    ∃ i : Fin n, s ∈ Ico (τ i.castSucc) (τ i.succ) := by
  have hs := Ico_subset_biUnion_Ico n (fun k ↦ τ ⟨min k n, by omega⟩)
    (show s ∈ Ico (τ ⟨min 0 n, by omega⟩) (τ ⟨min n n, by omega⟩) by
      simpa [Fin.last] using ⟨h₀, hn⟩)
  simp only [mem_iUnion, Finset.mem_range, exists_prop] at hs
  obtain ⟨i, hi, hs⟩ := hs
  refine ⟨⟨i, hi⟩, ?_⟩
  simpa [Fin.castSucc, Fin.succ, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using hs

end Fin

end
