/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ultrafilters below a finite supremum

An ultrafilter lies below the supremum of finitely many filters exactly when it lies below one of
them, which extends Mathlib's `Ultrafilter.le_sup_iff` from two filters to a finite family.

## Main results

* `Ultrafilter.le_iSup_iff`: for a finite index type, `↑u ≤ ⨆ i, f i` exactly when `↑u ≤ f i`
  for some `i`.
-/

public section

open Filter

namespace Ultrafilter

variable {α : Type*} {ι : Sort*}

/-- **An ultrafilter below a finite supremum of filters** lies below one of them. For two filters
this is `Ultrafilter.le_sup_iff`. -/
@[simp]
theorem le_iSup_iff [Finite ι] {u : Ultrafilter α} {f : ι → Filter α} :
    ↑u ≤ ⨆ i, f i ↔ ∃ i, ↑u ≤ f i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi.trans (le_iSup f i)⟩
  by_contra! H
  choose s hs hsu using fun i ↦ Filter.not_le.1 (H i)
  have hmem : ⋃₀ Set.range s ∈ u :=
    h (mem_iSup.2 fun i ↦ mem_of_superset (hs i) (Set.subset_sUnion_of_mem ⟨i, rfl⟩))
  obtain ⟨-, ⟨i, rfl⟩, hi⟩ := (finite_sUnion_mem_iff (Set.finite_range s)).1 hmem
  exact hsu i hi

end Ultrafilter
