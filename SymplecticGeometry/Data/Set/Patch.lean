/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Order.SetNotation
public import SymplecticGeometry.Data.Set.Pairwise.Index

/-!
# Changing a map on pairwise disjoint sets

Given a map `w : α → β`, sets `A i ⊆ α` and maps `f i : α → β`, the map `Set.patch w A f` is
`f i` on `A i` and `w` off all of these sets. It is the gluing
`Option.elim (PEquiv.ofRelFun (fun x i ↦ x ∈ A i) x) w f`
of `SymplecticGeometry.Data.Set.Pairwise.Index`; its value on `A i` is `f i` when the sets `A i`
are pairwise disjoint.

The finite case `Set.finsetPatch w A f s` patches on the sets `A i`, `i ∈ s`, for a finset `s`.
Adding an index `j` to `s` changes the map once more, on `A j`, as `Set.piecewise` does
(`Set.finsetPatch_insert`), so properties of `Set.piecewise` pass to `Set.finsetPatch` by
induction on `s`.

Nothing here involves a topology: the continuity of these maps is proved in
`SymplecticGeometry.Topology.Piecewise`, as Mathlib keeps `Set.piecewise` in
`Mathlib.Data.Set.Piecewise` and its continuity in `Mathlib.Topology.Piecewise`.

## Main definitions

* `Set.patch w A f`: `w` changed to `f i` on `A i`, for every `i`.
* `Set.finsetPatch w A f s`: `w` changed to `f i` on `A i`, for `i ∈ s`.

## Main results

* `Set.patch_of_mem`, `Set.patch_of_notMem`, `Set.patch_of_forall_notMem`: the values of the
  patched map.
* `Set.finsetPatch_of_mem`, `Set.finsetPatch_of_forall_notMem`: the values of the finite patch.
* `Set.finsetPatch_insert`: adding `A j` to the family is `Set.piecewise` on `A j`.
-/

public section

noncomputable section

open Function

namespace Set

section Patch

variable {α β ι : Type*} (w : α → β) (A : ι → Set α) (f : ι → α → β)

/-- The map `w` changed to `f i` on the set `A i`, for every `i`: at a point of some `A i` it is
`f i` for the index that `PEquiv.ofRelFun` chooses among such `i`, and elsewhere it is `w`. When
the sets `A i` are pairwise disjoint, its value on `A i` is `f i` (`Set.patch_of_mem`). -/
def patch (x : α) : β :=
  (PEquiv.ofRelFun (fun x i ↦ x ∈ A i) x).elim (w x) fun i => f i x

theorem patch_def (x : α) :
    patch w A f x = (PEquiv.ofRelFun (fun x i ↦ x ∈ A i) x).elim (w x) fun i => f i x :=
  (rfl)

/-- On `A i`, the patched map is `f i`, when the sets `A i` are pairwise disjoint. -/
theorem patch_of_mem (hd : Pairwise (Disjoint on A)) {i : ι} {x : α} (hx : x ∈ A i) :
    patch w A f x = f i x := by
  rw [patch_def, (PEquiv.ofRelFun_mem_eq_some_iff hd).2 hx, Option.elim_some]

/-- Off the union of the sets `A i`, the patched map is `w`. -/
theorem patch_of_notMem {x : α} (hx : x ∉ ⋃ i, A i) : patch w A f x = w x := by
  rw [patch_def, PEquiv.ofRelFun_eq_none_iff.2 fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩),
    Option.elim_none]

/-- Off every `A i`, the patched map is `w`. -/
theorem patch_of_forall_notMem {x : α} (hx : ∀ i, x ∉ A i) : patch w A f x = w x :=
  patch_of_notMem w A f (by simpa using hx)

end Patch

section FinsetPatch

variable {α β ι : Type*} (w : α → β) (A : ι → Set α) (f : ι → α → β) {s : Finset ι}

/-- The map `w` changed to `f i` on the set `A i`, for every `i ∈ s`: the patch `Set.patch` on
the family of the sets `A i` indexed by the subtype of `s`. When the sets `A i`, `i ∈ s`, are
pairwise disjoint, its value on `A i` is `f i` (`Set.finsetPatch_of_mem`). -/
def finsetPatch (s : Finset ι) : α → β :=
  patch w (fun i : s => A i) fun i => f i

theorem finsetPatch_def (s : Finset ι) :
    finsetPatch w A f s = patch w (fun i : s => A i) fun i => f i :=
  (rfl)

/-- On `A i`, `i ∈ s`, the patched map is `f i`, when the sets `A i`, `i ∈ s`, are pairwise
disjoint. -/
theorem finsetPatch_of_mem (hd : (s : Set ι).PairwiseDisjoint A) {i : ι} (hi : i ∈ s) {x : α}
    (hx : x ∈ A i) : finsetPatch w A f s x = f i x := by
  rw [finsetPatch_def, patch_of_mem w (fun j : s => A j) _ (i := ⟨i, hi⟩)
    ((pairwise_subtype_iff_pairwise_set _ _).2 hd) hx]

/-- Off every `A i`, `i ∈ s`, the patched map is `w`. -/
theorem finsetPatch_of_forall_notMem {x : α} (hx : ∀ i ∈ s, x ∉ A i) :
    finsetPatch w A f s x = w x := by
  rw [finsetPatch_def, patch_of_forall_notMem w _ _ fun i : s => hx i i.property]

/-- Patched on the empty family, the map is `w`. -/
@[simp]
theorem finsetPatch_empty : finsetPatch w A f ∅ = w :=
  funext fun _ => finsetPatch_of_forall_notMem w A f (by simp)

/-- Patching on `insert j s` is patching on `s` and then changing the map to `f j` on `A j`, when
the sets `A i`, `i ∈ insert j s`, are pairwise disjoint. -/
theorem finsetPatch_insert [DecidableEq ι] {j : ι} [∀ x, Decidable (x ∈ A j)]
    (hd : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint A) :
    finsetPatch w A f (insert j s) = (A j).piecewise (f j) (finsetPatch w A f s) := by
  have hds := hd.subset (Finset.coe_subset.2 (Finset.subset_insert j s))
  ext x
  by_cases hxj : x ∈ A j
  · rw [piecewise_eq_of_mem _ _ _ hxj, finsetPatch_of_mem w A f hd (Finset.mem_insert_self j s) hxj]
  rw [piecewise_eq_of_notMem _ _ _ hxj]
  by_cases hxs : ∃ i ∈ s, x ∈ A i
  · obtain ⟨i, hi, hxi⟩ := hxs
    rw [finsetPatch_of_mem w A f hd (Finset.mem_insert_of_mem hi) hxi,
      finsetPatch_of_mem w A f hds hi hxi]
  · push Not at hxs
    rw [finsetPatch_of_forall_notMem w A f (Finset.forall_mem_insert _ _ _ |>.2 ⟨hxj, hxs⟩),
      finsetPatch_of_forall_notMem w A f hxs]

end FinsetPatch

end Set

end
