/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Compact sets in charted spaces

A compact subset `K` of a Hausdorff charted space is a finite union of compact subsets of `K`,
each inside the source of one chart (`IsCompact.exists_finset_isCompact_subset_chartAt_source`).
This is the usual first step of extending a statement about compact sets from one chart to the
whole space. The chart sources cover `K`, so finitely many of them do, and Mathlib's
`IsCompact.finite_compact_cover` splits `K` along them.
-/

public section

open Set

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A compact set `K` of a Hausdorff charted space `M` is the union of compact sets `L x ⊆ K`,
for `x` in a finite set `s`, with each `L x` inside the source of the chart at `x`. -/
theorem IsCompact.exists_finset_isCompact_subset_chartAt_source [T2Space M] {K : Set M}
    (hK : IsCompact K) :
    ∃ (s : Finset M) (L : M → Set M), (∀ x, IsCompact (L x)) ∧ (∀ x, L x ⊆ K) ∧
      (∀ x, L x ⊆ (chartAt H x).source) ∧ K = ⋃ x ∈ s, L x := by
  obtain ⟨s, -, hKs⟩ := hK.elim_nhds_subcover (fun x ↦ (chartAt H x).source)
    fun x _ ↦ chart_source_mem_nhds H x
  obtain ⟨L, hLc, hLs, hKL⟩ := hK.finite_compact_cover s (fun x ↦ (chartAt H x).source)
    (fun x _ ↦ (chartAt H x).open_source) hKs
  refine ⟨s, fun x ↦ L x ∩ K, fun x ↦ (hLc x).inter_right hK.isClosed, fun _ ↦ inter_subset_right,
    fun x ↦ inter_subset_left.trans (hLs x), ?_⟩
  rw [← iUnion₂_inter, ← hKL, inter_self]

end
