/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Ring

/-!
# Counting unordered pairs after removing an element

* `Fintype.card_sum_sym2_subtype_ne_add_one`: for `a : σ` and `τ = {i // i ≠ a}`, the type
  `τ ⊕ Sym2 τ` has one element fewer than `Sym2 σ`. Removing `a` from `σ` removes from `Sym2 σ`
  exactly the pairs `s(a, i)`, which are as many as the elements of `τ ⊕ Unit`. The proof
  counts both sides with Mathlib's `Sym2.card`.
-/

public section

namespace Fintype

/-- For `a : σ` and `τ = {i // i ≠ a}`, `card (τ ⊕ Sym2 τ) + 1 = card (Sym2 σ)`. Both sides
equal `n (n + 1) / 2` for `n = card σ`. -/
theorem card_sum_sym2_subtype_ne_add_one {σ : Type*} [Fintype σ] [DecidableEq σ] (a : σ) :
    card ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) + 1 = card (Sym2 σ) := by
  have hσ : card σ = card {i // i ≠ a} + 1 := by
    rw [card_subtype_compl, card_subtype_eq]
    have := card_pos_iff.2 ⟨a⟩
    omega
  rw [card_sum, Sym2.card, Sym2.card, hσ, Nat.choose_succ_succ (_ + 1), Nat.choose_one_right]
  ring

end Fintype

end
