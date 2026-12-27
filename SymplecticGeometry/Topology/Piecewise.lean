/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Piecewise
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Piecewise

/-!
# Changing a map on finitely many pairwise disjoint sets

Given a map `w : α → β`, sets `A i ⊆ α` and maps `f i : α → β` for `i` in a finset `s`, the map
`Set.finsetPatch w A f s` is `f i` on `A i` for `i ∈ s` and `w` off all of these sets. It is
well defined, in the sense that the value on `A i` is `f i`, when the sets `A i`, `i ∈ s`, are
pairwise disjoint. Adding an index `j` to `s` changes the map once more, on `A j`, as
`Set.piecewise` does (`Set.finsetPatch_insert`), so properties of `Set.piecewise` pass to
`Set.finsetPatch` by induction on `s`.

The continuity statement `Set.continuous_finsetPatch` is the finite form of Mathlib's
`continuous_piecewise`: if each `f i` is continuous on the closure of `A i` and agrees with `w` on
its frontier, and the closures are pairwise disjoint, the patched map of a continuous `w` is
continuous.

## Main definitions

* `Set.finsetPatch w A f s`: `w` changed to `f i` on `A i`, for `i ∈ s`.

## Main results

* `Set.finsetPatch_of_mem`, `Set.finsetPatch_of_forall_notMem`: the values of the patched map.
* `Set.finsetPatch_insert`: adding `A j` to the family is `Set.piecewise` on `A j`.
* `Set.continuous_finsetPatch`: the patched map is continuous.
-/

public section

noncomputable section

namespace Set

variable {α β ι : Type*} (w : α → β) (A : ι → Set α) (f : ι → α → β) {s : Finset ι}

open scoped Classical in
/-- The map `w` changed to `f i` on the set `A i`, for every `i ∈ s`: at a point of some `A i`,
`i ∈ s`, it is `f i` for a choice of such an `i`, and elsewhere it is `w`. When the sets `A i`,
`i ∈ s`, are pairwise disjoint, its value on `A i` is `f i` (`Set.finsetPatch_of_mem`). -/
def finsetPatch (s : Finset ι) (x : α) : β :=
  if hx : ∃ i ∈ s, x ∈ A i then f hx.choose x else w x

/-- On `A i`, `i ∈ s`, the patched map is `f i`, when the sets `A i`, `i ∈ s`, are pairwise
disjoint. -/
theorem finsetPatch_of_mem (hd : (s : Set ι).PairwiseDisjoint A) {i : ι} (hi : i ∈ s) {x : α}
    (hx : x ∈ A i) : finsetPatch w A f s x = f i x := by
  have hx' : ∃ i ∈ s, x ∈ A i := ⟨i, hi, hx⟩
  rw [finsetPatch, dite_eq_left hx',
    hd.elim hx'.choose_spec.1 hi (not_disjoint_iff.2 ⟨x, hx'.choose_spec.2, hx⟩)]

/-- Off every `A i`, `i ∈ s`, the patched map is `w`. -/
theorem finsetPatch_of_forall_notMem {x : α} (hx : ∀ i ∈ s, x ∉ A i) :
    finsetPatch w A f s x = w x := by
  rw [finsetPatch, dite_eq_right]
  rintro ⟨i, hi, hxi⟩
  exact hx i hi hxi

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
  classical
  induction s using Finset.induction_on with
  | empty => rwa [finsetPatch_empty]
  | insert j s hj ih =>
    have hdA : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint A :=
      hd.mono fun i => subset_closure
    rw [finsetPatch_insert w A f hdA]
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfw i (Finset.mem_insert_of_mem hi)) (hd.subset (by simp))
    refine continuous_piecewise (fun x hx => ?_) (hf j (Finset.mem_insert_self j s))
      ih'.continuousOn
    rw [hfw j (Finset.mem_insert_self j s) x hx, finsetPatch_of_forall_notMem w A f fun i hi hxi =>
      (hd (by simp [hi]) (by simp) (ne_of_mem_of_not_mem hi hj)).notMem_of_mem_left
        (subset_closure hxi) (frontier_subset_closure hx)]

end Set

/-- A continuous map into a T₁ space that takes the value `a` off a set `K` takes it on the
frontier of `K` too. -/
theorem Continuous.apply_eq_of_mem_frontier {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T1Space β] {f : α → β} (hf : Continuous f) {K : Set α} {a : β}
    (h : ∀ x ∉ K, f x = a) {x : α} (hx : x ∈ frontier K) : f x = a :=
  closure_minimal (s := Kᶜ) (t := f ⁻¹' {a}) h (isClosed_singleton.preimage hf)
    (frontier_subset_closure (by rwa [frontier_compl] : x ∈ frontier Kᶜ))

end
