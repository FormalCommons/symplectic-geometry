/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Disjoint
public import Mathlib.Order.SetNotation

/-!
# The index of the member of a family of sets that contains a point

For a family of sets `K : ι → Set α`, `Set.indexOf K x` is `some i` for an index `i` with
`x ∈ K i`, chosen when there are several, and `none` when `x` lies in no `K i`. When the family
is pairwise disjoint, the index is determined: `Set.indexOf K x = some i` exactly when `x ∈ K i`.
This is the function that glues a family of maps, each used on one member of a disjoint family,
with a default map used off their union, as in `Option.elim (Set.indexOf K x) f₀ f`.

## Main definitions

* `Set.indexOf K x`: an index `i` with `x ∈ K i`, or `none` if there is none.

## Main results

* `Set.indexOf_eq_none_iff`: the index is `none` exactly off `⋃ i, K i`.
* `Set.mem_of_indexOf_eq_some`: the index, when it is `some i`, names a set that contains `x`.
* `Set.indexOf_of_mem`, `Set.indexOf_eq_some_iff`: for a pairwise disjoint family, the index at
  a point of `K i` is `some i`.
-/

public section

noncomputable section

open Function

namespace Set

variable {α ι : Type*} {K : ι → Set α} {x : α} {i : ι}

open scoped Classical in
/-- The index of a member of the family `K` that contains `x`: `some i` for an index `i` with
`x ∈ K i`, chosen when there are several, and `none` when `x` lies in no `K i`. -/
def indexOf (K : ι → Set α) (x : α) : Option ι :=
  if h : ∃ i, x ∈ K i then some h.choose else none

open scoped Classical in
theorem indexOf_def (K : ι → Set α) (x : α) :
    indexOf K x = if h : ∃ i, x ∈ K i then some h.choose else none :=
  (rfl)

/-- The index of `x` is `none` exactly when `x` lies in no member of the family. -/
@[simp]
theorem indexOf_eq_none_iff : indexOf K x = none ↔ x ∉ ⋃ i, K i := by
  classical
  rw [indexOf_def, mem_iUnion]
  split <;> simp_all

/-- Off the union of the family, the index is `none`. -/
theorem indexOf_of_notMem (hx : x ∉ ⋃ i, K i) : indexOf K x = none :=
  indexOf_eq_none_iff.2 hx

/-- If the index of `x` is `some i`, then `x ∈ K i`. -/
theorem mem_of_indexOf_eq_some (h : indexOf K x = some i) : x ∈ K i := by
  classical
  rw [indexOf_def] at h
  split at h
  · next hx => exact Option.some.inj h ▸ hx.choose_spec
  · exact absurd h (Option.some_ne_none i).symm

/-- For a pairwise disjoint family, the index of a point of `K i` is `some i`. -/
theorem indexOf_of_mem (hK : Pairwise (Disjoint on K)) (hx : x ∈ K i) : indexOf K x = some i := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 <|
    mt indexOf_eq_none_iff.1 (not_not.2 (mem_iUnion.2 ⟨i, hx⟩))
  rw [hj]
  by_contra hne
  exact (hK fun h ↦ hne (congrArg some h)).ne_of_mem (mem_of_indexOf_eq_some hj) hx rfl

/-- For a pairwise disjoint family, the index of `x` is `some i` exactly when `x ∈ K i`. -/
theorem indexOf_eq_some_iff (hK : Pairwise (Disjoint on K)) : indexOf K x = some i ↔ x ∈ K i :=
  ⟨mem_of_indexOf_eq_some, indexOf_of_mem hK⟩

end Set

end

end
