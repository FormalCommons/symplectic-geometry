/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Operations

/-!
# The range of a function on `Fin` from two overlapping segments

The points `{0, …, a + b}` are covered by the initial segment `{0, …, a}` and the final segment
`{a, …, a + b}`, which share the point `a`. So the range of a function on `Fin (a + b + 1)` is the
union of its ranges on the two segments. This is how one reads off the range of a function that is
glued from two functions which agree at the shared point.

## Main results

* `Fin.range_eq_range_castLE_union_range_natAdd`: the range of `f : Fin (a + b + 1) → α` is the
  union of the ranges of `f` on `{0, …, a}` and on `{a, …, a + b}`.
-/

public section

namespace Fin

variable {α : Type*}

/-- The range of a function on `Fin (a + b + 1)` is the union of its ranges on the overlapping
segments `{0, …, a}` (through `Fin.castLE`) and `{a, …, a + b}` (through `Fin.natAdd a`). -/
lemma range_eq_range_castLE_union_range_natAdd {a b : ℕ} (f : Fin (a + b + 1) → α) :
    Set.range f = Set.range (fun i : Fin (a + 1) ↦ f (i.castLE (by omega))) ∪
      Set.range (fun i : Fin (b + 1) ↦ f ((i.natAdd a).cast (by omega))) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : (i : ℕ) ≤ a
    · exact Or.inl ⟨⟨i, by omega⟩, rfl⟩
    · exact Or.inr ⟨⟨i - a, by omega⟩, congrArg f (Fin.ext (by simp; omega))⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩

end Fin
