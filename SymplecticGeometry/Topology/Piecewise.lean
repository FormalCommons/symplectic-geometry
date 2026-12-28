/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocallyFinite
public import SymplecticGeometry.Data.Set.Patch

/-!
# Continuity of a map changed on pairwise disjoint sets

This file proves the continuity of the patched maps `Set.patch` and `Set.finsetPatch` of
`SymplecticGeometry.Data.Set.Patch`, which are `w` changed to `f i` on the set `A i`.

The continuity statement `Set.continuous_patch` extends Mathlib's `continuous_piecewise` to a
locally finite family: if the closures of the sets `A i` are pairwise disjoint and form a locally
finite family, each `f i` is continuous on the closure of `A i` and agrees with `w` on its
frontier, and `w` is continuous on the closure of the complement of the union of the sets `A i`,
then the patched map is continuous. The proof joins
`LocallyFinite.continuousOn_iUnion` on the union of the closures with the continuity of `w` on
the closure of the complement of that union, by `ContinuousOn.union_of_isClosed`.

## Main results

* `Set.patch_closure`: patching on the closures gives the same map, when the closures are
  pairwise disjoint and each `f i` agrees with `w` on the frontier of `A i`.
* `Set.continuous_patch`: the patched map over a locally finite family is continuous.
* `Set.continuous_finsetPatch`: the finite patch is continuous.
-/

public section

open Function

namespace Set

section Patch

variable {α β ι : Type*} (w : α → β) (A : ι → Set α) (f : ι → α → β) [TopologicalSpace α]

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

variable {α β ι : Type*} {s : Finset ι} [TopologicalSpace α] [TopologicalSpace β]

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
