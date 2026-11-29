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
# Counting unordered pairs

* `Fintype.card_sum_sym2_subtype_ne_add_one`: for `a : σ` and `τ = {i // i ≠ a}`, the type
  `τ ⊕ Sym2 τ` has one element fewer than `Sym2 σ`. Removing `a` from `σ` removes from `Sym2 σ`
  exactly the pairs `s(a, i)`, which are as many as the elements of `τ ⊕ Unit`. The proof
  counts both sides with Mathlib's `Sym2.card`.
* `Fintype.two_mul_card_sum_sym2`: `σ ⊕ Sym2 σ` has `n (n + 3) / 2` elements, `n = card σ`, in
  the form `2 * card (σ ⊕ Sym2 σ) = n ^ 2 + 3 n`.
* `Sym2.equivSubtypeMem`: `i ↦ s(a, i)` is a bijection from `σ` onto the pairs that contain `a`,
  with inverse `Sym2.Mem.other`.
* `Sym2.card_subtype_notMem`: so there are `(card σ).choose 2` pairs that do not contain `a`.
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

/-- Twice the cardinality of `σ ⊕ Sym2 σ` is `n ^ 2 + 3 n`, `n = card σ`. -/
theorem two_mul_card_sum_sym2 (σ : Type*) [Fintype σ] :
    2 * card (σ ⊕ Sym2 σ) = card σ ^ 2 + 3 * card σ := by
  rw [card_sum, Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_add,
    Nat.mul_div_cancel' ((Nat.even_mul_succ_self _).two_dvd.trans (by rw [Nat.mul_comm]))]
  ring

end Fintype

namespace Sym2

variable {α : Type*}

/-- The pairs `s(a, i)`, `i : α`, are exactly the elements of `Sym2 α` that contain `a`, each
once. The inverse is `Sym2.Mem.other`. -/
noncomputable def equivSubtypeMem (a : α) : α ≃ {z : Sym2 α // a ∈ z} where
  toFun i := ⟨s(a, i), mem_mk_left a i⟩
  invFun z := Mem.other z.property
  left_inv i := congr_right.1 (other_spec (mem_mk_left a i))
  right_inv z := Subtype.ext (other_spec z.property)

@[simp]
theorem coe_equivSubtypeMem_apply (a i : α) : (equivSubtypeMem a i : Sym2 α) = s(a, i) := (rfl)

@[simp]
theorem equivSubtypeMem_symm_apply (a : α) (z : {z : Sym2 α // a ∈ z}) :
    (equivSubtypeMem a).symm z = Mem.other z.property := (rfl)

/-- There are `n.choose 2` elements of `Sym2 α` that do not contain a given `a`, `n = card α`:
the `n` pairs `s(a, i)` are left out of the `(n + 1).choose 2` pairs. -/
theorem card_subtype_notMem [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {z : Sym2 α // a ∉ z} = (Fintype.card α).choose 2 := by
  rw [Fintype.card_subtype_compl, Fintype.card_congr (equivSubtypeMem a).symm, Sym2.card,
    Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel_left]

end Sym2

end
