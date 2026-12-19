/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.UpperLower.Basic

/-!
# Upper sets of `Fin n` and their cardinality

Supplements to `Mathlib/Order/Interval/Finset/Fin.lean`.

## Main results

* `Fin.mem_iff_le_card_add_of_isUpperSet`: an upper set `s` of `Fin n` consists of the last `#s`
  elements, so `k ∈ s` exactly when `n ≤ #s + k`.
-/

public section

open Finset

namespace Fin

/-- An upper set `s` of `Fin n` is made of its last `#s` elements: `k ∈ s` if and only if
`n ≤ #s + k`. -/
theorem mem_iff_le_card_add_of_isUpperSet {n : ℕ} {s : Finset (Fin n)}
    (hs : IsUpperSet (s : Set (Fin n))) (k : Fin n) : k ∈ s ↔ n ≤ #s + k := by
  refine ⟨fun hk ↦ ?_, fun h ↦ ?_⟩
  · have := card_le_card fun l hl ↦ mem_coe.1 (hs (mem_Ici.1 hl) (mem_coe.2 hk))
    rw [card_Ici] at this
    omega
  · by_contra hk
    have := card_le_card fun l hl ↦
      mem_Ioi.2 (lt_of_not_ge fun hlk ↦ hk (hs hlk (mem_coe.2 hl)))
    rw [card_Ioi] at this
    omega

end Fin

end
