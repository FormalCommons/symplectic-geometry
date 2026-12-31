/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover

/-!
# The covers of a set

In the lattice `Set α`, the sets that cover `s` are exactly the sets `insert a s` with `a ∉ s`
(`Set.covBy_insert`, `CovBy.exists_set_insert`). This file packages that as an equivalence
`Set.covByEquiv s : ↥sᶜ ≃ {t : Set α // s ⋖ t}`, with `Set.coe_covByEquiv_apply` for its values.
For a finite type, `Set.natCard_covBy` counts the covers of `s`: there are as many as `s` has
non-members.
-/

public section

namespace Set

variable {α : Type*}

/-- The covers of a set `s` in `Set α` are the sets `insert a s` for `a ∉ s`, each obtained from
exactly one such `a`: the map `a ↦ insert a s` is an equivalence from the complement of `s` onto
the covers of `s`. -/
noncomputable def covByEquiv (s : Set α) : ↥sᶜ ≃ {t : Set α // s ⋖ t} :=
  Equiv.ofBijective (fun a ↦ ⟨insert a.val s, covBy_insert a.property⟩)
    ⟨fun a _ h ↦ Subtype.ext ((insert_inj a.property).1 (congrArg Subtype.val h)), fun t ↦
      let ⟨a, ha, ht⟩ := t.property.exists_set_insert
      ⟨⟨a, ha⟩, Subtype.ext ht⟩⟩

/-- `Set.covByEquiv s` sends `a ∉ s` to `insert a s`. -/
@[simp]
theorem coe_covByEquiv_apply (s : Set α) (a : ↥sᶜ) : (s.covByEquiv a : Set α) = insert a.val s :=
  (rfl)

/-- In the powerset of a finite type, a set `A` has as many covers as its complement has elements:
the covers of `A` are the sets `insert a A` with `a ∉ A`. -/
theorem natCard_covBy {T : Type*} [Finite T] (A : Set T) :
    Nat.card {B : Set T // A ⋖ B} = Aᶜ.ncard := by
  rw [← Nat.card_congr A.covByEquiv, Nat.card_coe_set_eq]

end Set

end
