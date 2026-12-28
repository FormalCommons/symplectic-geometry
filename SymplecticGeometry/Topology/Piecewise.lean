/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Topology.LocallyFinite
public import SymplecticGeometry.Data.Set.Pairwise.Index

/-!
# Changing a map on pairwise disjoint sets

Given a map `w : α → β`, sets `A i ⊆ α` and maps `f i : α → β`, the map `Set.patch w A f` is
`f i` on `A i` and `w` off all of these sets. It is the gluing `Option.elim (Set.indexOf A x) w f`
of `SymplecticGeometry.Data.Set.Pairwise.Index`; its value on `A i` is `f i` when the sets `A i`
are pairwise disjoint.

The continuity statement `Set.continuous_patch` extends Mathlib's `continuous_piecewise` to a
locally finite family: if the closures of the sets `A i` are pairwise disjoint and form a locally
finite family, each `f i` is continuous on the closure of `A i` and agrees with `w` on its
frontier, and `w` is continuous on the closure of the complement of the union of the sets `A i`,
then the patched map is continuous. The proof joins
`LocallyFinite.continuousOn_iUnion` on the union of the closures with the continuity of `w` on
the closure of the complement of that union, by `ContinuousOn.union_of_isClosed`.

The finite case `Set.finsetPatch w A f s` patches on the sets `A i`, `i ∈ s`, for a finset `s`.
Adding an index `j` to `s` changes the map once more, on `A j`, as `Set.piecewise` does
(`Set.finsetPatch_insert`), so properties of `Set.piecewise` pass to `Set.finsetPatch` by
induction on `s`.

## Main definitions

* `Set.patch w A f`: `w` changed to `f i` on `A i`, for every `i`.
* `Set.finsetPatch w A f s`: `w` changed to `f i` on `A i`, for `i ∈ s`.

## Main results

* `Set.patch_of_mem`, `Set.patch_of_notMem`, `Set.patch_of_forall_notMem`: the values of the
  patched map.
* `Set.patch_closure`: patching on the closures gives the same map, when the closures are
  pairwise disjoint and each `f i` agrees with `w` on the frontier of `A i`.
* `Set.continuous_patch`: the patched map over a locally finite family is continuous.
* `Set.finsetPatch_of_mem`, `Set.finsetPatch_of_forall_notMem`: the values of the finite patch.
* `Set.finsetPatch_insert`: adding `A j` to the family is `Set.piecewise` on `A j`.
* `Set.continuous_finsetPatch`: the finite patch is continuous.
-/

public section

noncomputable section

open Function

namespace Set

section Patch

variable {α β ι : Type*} (w : α → β) (A : ι → Set α) (f : ι → α → β)

/-- The map `w` changed to `f i` on the set `A i`, for every `i`: at a point of some `A i` it is
`f i` for the index that `Set.indexOf` chooses among such `i`, and elsewhere it is `w`. When the
sets `A i` are pairwise disjoint, its value on `A i` is `f i` (`Set.patch_of_mem`). -/
def patch (x : α) : β :=
  (indexOf A x).elim (w x) fun i => f i x

theorem patch_def (x : α) : patch w A f x = (indexOf A x).elim (w x) fun i => f i x :=
  (rfl)

/-- On `A i`, the patched map is `f i`, when the sets `A i` are pairwise disjoint. -/
theorem patch_of_mem (hd : Pairwise (Disjoint on A)) {i : ι} {x : α} (hx : x ∈ A i) :
    patch w A f x = f i x := by
  rw [patch_def, indexOf_of_mem hd hx, Option.elim_some]

/-- Off the union of the sets `A i`, the patched map is `w`. -/
theorem patch_of_notMem {x : α} (hx : x ∉ ⋃ i, A i) : patch w A f x = w x := by
  rw [patch_def, indexOf_of_notMem hx, Option.elim_none]

/-- Off every `A i`, the patched map is `w`. -/
theorem patch_of_forall_notMem {x : α} (hx : ∀ i, x ∉ A i) : patch w A f x = w x :=
  patch_of_notMem w A f (by simpa using hx)

variable [TopologicalSpace α]

/-- **Patching on the closures gives the same map**, when the closures of the sets `A i` are
pairwise disjoint and each `f i` agrees with `w` on the frontier of `A i`. -/
theorem patch_closure (hfw : ∀ i, ∀ x ∈ frontier (A i), f i x = w x)
    (hd : Pairwise (Disjoint on fun i => closure (A i))) :
    patch w (fun i => closure (A i)) f = patch w A f := by
  have hdA : Pairwise (Disjoint on A) := fun i j hij =>
    (hd hij).mono subset_closure subset_closure
  ext x
  by_cases hx : ∃ i, x ∈ closure (A i)
  · obtain ⟨i, hx⟩ := hx
    rw [patch_of_mem w _ f hd hx]
    by_cases hxA : x ∈ A i
    · rw [patch_of_mem w A f hdA hxA]
    · rw [patch_of_forall_notMem w A f fun j hj => ?_]
      · exact hfw i x ⟨hx, fun hxi => hxA (interior_subset hxi)⟩
      obtain rfl | hji := eq_or_ne j i
      · exact hxA hj
      · exact (hd hji).notMem_of_mem_left (subset_closure hj) hx
  · push Not at hx
    rw [patch_of_forall_notMem w _ f hx,
      patch_of_forall_notMem w A f fun i hi => hx i (subset_closure hi)]

variable [TopologicalSpace β]

/-- **The patched map is continuous** if `w` is continuous on the closure of the complement of
the union of the sets `A i`, each `f i` is continuous on the closure of `A i` and agrees with `w`
on the frontier of `A i`, and the closures of the sets `A i` are pairwise disjoint and form a
locally finite family. -/
theorem continuous_patch {w : α → β} {A : ι → Set α} {f : ι → α → β}
    (hw : ContinuousOn w (closure (⋃ i, A i)ᶜ))
    (hlf : LocallyFinite fun i => closure (A i)) (hf : ∀ i, ContinuousOn (f i) (closure (A i)))
    (hfw : ∀ i, ∀ x ∈ frontier (A i), f i x = w x)
    (hd : Pairwise (Disjoint on fun i => closure (A i))) :
    Continuous (patch w A f) := by
  rw [← patch_closure w A f hfw hd]
  set K := fun i => closure (A i)
  have hcl : ∀ i, IsClosed (K i) := fun _ => isClosed_closure
  have hK : ContinuousOn (patch w K f) (⋃ i, K i) :=
    hlf.continuousOn_iUnion hcl fun i => (hf i).congr fun _ hx => patch_of_mem w K f hd hx
  have hC : ContinuousOn (patch w K f) (closure (⋃ i, K i)ᶜ) := by
    refine (hw.mono <| closure_mono <| compl_subset_compl.2 <|
      iUnion_mono fun _ => subset_closure).congr fun x hx => ?_
    by_cases hxK : ∃ i, x ∈ K i
    · obtain ⟨i, hxi⟩ := hxK
      rw [patch_of_mem w K f hd hxi]
      -- `x` is not in the interior of `K i`, which lies in the interior of the union.
      refine hfw i x (frontier_closure_subset ⟨subset_closure hxi, fun hint => ?_⟩)
      rw [closure_compl] at hx
      exact hx (interior_mono (subset_iUnion K i) hint)
    · push Not at hxK
      exact patch_of_forall_notMem w K f hxK
  refine continuousOn_univ.1 ((hK.union_of_isClosed hC (hlf.isClosed_iUnion hcl)
    isClosed_closure).mono fun x _ => ?_)
  by_cases hx : x ∈ ⋃ i, K i
  · exact Or.inl hx
  · exact Or.inr (subset_closure hx)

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

variable [TopologicalSpace α] [TopologicalSpace β]

/-- **The patched map is continuous** if `w` is continuous, each `f i`, `i ∈ s`, is continuous on
the closure of `A i` and agrees with `w` on the frontier of `A i`, and the closures of the sets
`A i`, `i ∈ s`, are pairwise disjoint. -/
theorem continuous_finsetPatch {w : α → β} {A : ι → Set α} {f : ι → α → β} (hw : Continuous w)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (closure (A i)))
    (hfw : ∀ i ∈ s, ∀ x ∈ frontier (A i), f i x = w x)
    (hd : (s : Set ι).PairwiseDisjoint fun i => closure (A i)) :
    Continuous (finsetPatch w A f s) := by
  rw [finsetPatch_def]
  exact continuous_patch hw.continuousOn (locallyFinite_of_finite _) (fun i => hf i i.property)
    (fun i => hfw i i.property) ((pairwise_subtype_iff_pairwise_set _ _).2 hd)

end FinsetPatch

end Set

end
