/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.BooleanAlgebra.Set

/-!
# Differences and intersections with a fixed set

Supplements to `Mathlib/Order/BooleanAlgebra/Set.lean`.

## Main results

* `Set.subset_sdiff_union_inter`: a subset `u` of `t` whose part in `k` lies in `v` lies in
  `(t ∖ k) ∪ (v ∩ k)`.
* `Set.sdiff_union_subset_sdiff_union_inter`: if moreover `s ⊆ t`, then `(s ∖ k) ∪ u` lies in
  `(t ∖ k) ∪ (v ∩ k)`.
-/

public section

namespace Set

variable {α : Type*} {s t u v k : Set α}

/-- If `u ⊆ t` and `u ∩ k ⊆ v`, then `u ⊆ (t ∖ k) ∪ (v ∩ k)`. -/
theorem subset_sdiff_union_inter (hut : u ⊆ t) (huv : u ∩ k ⊆ v) : u ⊆ t \ k ∪ v ∩ k := by
  intro x hx
  by_cases hxk : x ∈ k
  · exact Or.inr ⟨huv ⟨hx, hxk⟩, hxk⟩
  · exact Or.inl ⟨hut hx, hxk⟩

/-- If `s ⊆ t`, `u ⊆ t` and `u ∩ k ⊆ v`, then `(s ∖ k) ∪ u ⊆ (t ∖ k) ∪ (v ∩ k)`. -/
theorem sdiff_union_subset_sdiff_union_inter (hst : s ⊆ t) (hut : u ⊆ t) (huv : u ∩ k ⊆ v) :
    s \ k ∪ u ⊆ t \ k ∪ v ∩ k :=
  union_subset ((sdiff_subset_sdiff_left hst).trans subset_union_left)
    (subset_sdiff_union_inter hut huv)

end Set
