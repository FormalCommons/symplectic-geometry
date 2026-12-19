/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Regular

/-!
# The closure of the range of a curve with limits at both ends

A continuous map `f` from a linear order in which closed intervals are compact, such as `ℝ`,
to a regular Hausdorff space, with limits `a` at `-∞` and `b` at `∞`, has as closure of its
range the range together with `a` and `b`: outside closed neighbourhoods of `a` and `b`, the
range is the image of a closed interval, which is compact.

## Main results

* `Continuous.closure_range_eq_of_tendsto_atBot_atTop`: the closure of the range of `f` is
  `insert a (insert b (range f))`.
-/

public section

open Set Filter Topology

/-- The closure of the range of a continuous map `f` on a linear order with compact closed
intervals, into a regular Hausdorff space, that tends to `a` at `-∞` and to `b` at `∞`, is the
range of `f` together with `a` and `b`. -/
theorem Continuous.closure_range_eq_of_tendsto_atBot_atTop {α X : Type*} [LinearOrder α]
    [TopologicalSpace α] [CompactIccSpace α] [Nonempty α] [TopologicalSpace X] [T3Space X]
    {f : α → X} (hf : Continuous f) {a b : X} (ha : Tendsto f atBot (𝓝 a))
    (hb : Tendsto f atTop (𝓝 b)) : closure (range f) = insert a (insert b (range f)) := by
  refine Subset.antisymm (fun y hy ↦ ?_) (insert_subset_iff.2
    ⟨mem_closure_of_tendsto ha (.of_forall mem_range_self), insert_subset_iff.2
      ⟨mem_closure_of_tendsto hb (.of_forall mem_range_self), subset_closure⟩⟩)
  by_contra h
  simp only [mem_insert_iff, not_or] at h
  obtain ⟨hya, hyb, hyr⟩ := h
  -- closed neighbourhoods of `a` and of `b` that do not contain `y`
  obtain ⟨A, hA, hAc, hAy⟩ :=
    exists_mem_nhds_isClosed_subset (isOpen_compl_singleton.mem_nhds (Ne.symm hya))
  obtain ⟨B, hB, hBc, hBy⟩ :=
    exists_mem_nhds_isClosed_subset (isOpen_compl_singleton.mem_nhds (Ne.symm hyb))
  obtain ⟨s, hs⟩ := eventually_atBot.1 (ha hA)
  obtain ⟨t, ht⟩ := eventually_atTop.1 (hb hB)
  have hsub : range f ⊆ A ∪ B ∪ f '' Icc s t := by
    rintro _ ⟨r, rfl⟩
    rcases le_total r s with hr | hr
    · exact Or.inl (Or.inl (hs r hr))
    rcases le_total t r with hr' | hr'
    · exact Or.inl (Or.inr (ht r hr'))
    · exact Or.inr ⟨r, ⟨hr, hr'⟩, rfl⟩
  rcases closure_minimal hsub ((hAc.union hBc).union (isCompact_Icc.image hf).isClosed) hy with
    (h | h) | ⟨r, -, rfl⟩
  · exact hAy h rfl
  · exact hBy h rfl
  · exact hyr ⟨r, rfl⟩

end
