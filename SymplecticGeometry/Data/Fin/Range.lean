/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Operations
public import TauCeti.Order.Interval.Set.Fin

/-!
# The range of a function on `Fin` from two overlapping segments

The points `{0, …, a + b}` are covered by the initial segment `{0, …, a}` and the final segment
`{a, …, a + b}`, which share the point `a`. So the range of a function on `Fin (a + b + 1)` is the
union of its ranges on the two segments. This is how one reads off the range of a function that is
glued from two functions which agree at the shared point.

The two segments are given by Mathlib's `Fin.castLEOrderEmb` and Tau Ceti's
`Fin.intervalOrderEmb`, and the cover of the final segment comes from Tau Ceti's
`Fin.mem_range_intervalOrderEmb`.

## Main results

* `Fin.range_eq_range_castLEOrderEmb_union_range_intervalOrderEmb`: the range of
  `f : Fin (a + b + 1) → α` is the union of the ranges of `f` on `{0, …, a}` and on
  `{a, …, a + b}`.
-/

public section

namespace Fin

variable {α : Type*}

/-- The range of a function on `Fin (a + b + 1)` is the union of its ranges on the overlapping
segments `{0, …, a}` (through `Fin.castLEOrderEmb`) and `{a, …, a + b}` (through
`Fin.intervalOrderEmb a`). -/
lemma range_eq_range_castLEOrderEmb_union_range_intervalOrderEmb {a b : ℕ}
    (f : Fin (a + b + 1) → α) :
    Set.range f = Set.range (f ∘ Fin.castLEOrderEmb (by omega : a + 1 ≤ a + b + 1)) ∪
      Set.range (f ∘ Fin.intervalOrderEmb (m := a + b + 1) (d := b) a (by omega)) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : (i : ℕ) ≤ a
    · exact Or.inl ⟨⟨i, by omega⟩, rfl⟩
    · obtain ⟨k, hk⟩ := (mem_range_intervalOrderEmb (d := b) a (by omega) i).2 ⟨by omega, by omega⟩
      exact Or.inr ⟨k, congrArg f hk⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩

end Fin
