/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.SupClosed
public import Mathlib.Order.Bounds.Defs

/-!
# Greatest elements of finite sup-closed sets

A nonempty finite set closed under binary joins has a greatest element, the join of its elements
(`SupClosed.exists_isGreatest`). Mathlib's `SupClosed.finsetSup'_mem` gives the membership of that
join.
-/

public section

variable {α : Type*} [SemilatticeSup α] {s : Set α}

/-- **A nonempty finite sup-closed set has a greatest element.** -/
theorem SupClosed.exists_isGreatest (hs : SupClosed s) (hfin : s.Finite) (hne : s.Nonempty) :
    ∃ m, IsGreatest s m := by
  have hne' : hfin.toFinset.Nonempty := by simpa using hne
  refine ⟨hfin.toFinset.sup' hne' id, ?_, fun a ha ↦
    Finset.le_sup' id (hfin.mem_toFinset.2 ha)⟩
  exact hs.finsetSup'_mem hne' fun a ha ↦ hfin.mem_toFinset.1 ha

end
