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

* `Set.sdiff_union_subset_sdiff_union_inter`: if `s, u ⊆ t` and `u ∩ k ⊆ v`, then `(s ∖ k) ∪ u`
  lies in `(t ∖ k) ∪ (v ∩ k)`. It is proved from Mathlib's `Set.subset_ite`, since
  `k.ite v t` is `(v ∩ k) ∪ (t ∖ k)`.
-/

public section

namespace Set

variable {α : Type*} {s t u v k : Set α}

/-- If `s ⊆ t`, `u ⊆ t` and `u ∩ k ⊆ v`, then `(s ∖ k) ∪ u ⊆ (t ∖ k) ∪ (v ∩ k)`. -/
theorem sdiff_union_subset_sdiff_union_inter (hst : s ⊆ t) (hut : u ⊆ t) (huv : u ∩ k ⊆ v) :
    s \ k ∪ u ⊆ t \ k ∪ v ∩ k :=
  union_subset ((sdiff_subset_sdiff_left hst).trans subset_union_left)
    (union_comm (v ∩ k) _ ▸ subset_ite.2 ⟨huv, sdiff_subset.trans hut⟩)

end Set
