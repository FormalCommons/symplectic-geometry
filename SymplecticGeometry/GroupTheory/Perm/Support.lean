/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Set.Defs

/-!
# Sets that contain the points a permutation moves

A permutation `p` of a type `α` that fixes every point outside a set `s` maps every set `t ⊇ s`
onto itself: a point of `t` is sent into `t`, and a point outside `t` is fixed
(`Equiv.Perm.mem_iff_apply_mem_of_subset`). This is the set form of Mathlib's
`Equiv.Perm.isInvariant_of_support_le`, which asks for a finite support. It is the hypothesis of
Mathlib's `Equiv.subtypeEquiv`, and of its smooth form `Diffeomorph.subtype` in Tau Ceti, with
the same set as source and target.
-/

public section

namespace Equiv.Perm

variable {α : Type*}

/-- A permutation `p` that fixes every point outside `s` maps every set `t ⊇ s` onto itself. -/
theorem mem_iff_apply_mem_of_subset {p : Perm α} {s t : Set α} (hp : ∀ x ∉ s, p x = x)
    (hst : s ⊆ t) (x : α) : x ∈ t ↔ p x ∈ t := by
  by_cases hx : x ∈ s
  · refine iff_of_true (hst hx) (hst ?_)
    by_contra hpx
    have h : p x = x := p.injective (hp _ hpx)
    exact (h ▸ hpx) hx
  · rw [hp x hx]

end Equiv.Perm

end
