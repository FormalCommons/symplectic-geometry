/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-!
# Half-orbits of a reversed flow

For a flow `φ` of an ordered additive group `τ`, the reversed flow `φ.reverse` runs `φ` backwards:
`φ.reverse t x = φ (-t) x`. So the forward half-orbit of `x` under `φ.reverse` is the backward
half-orbit of `x` under `φ`, and the reverse. This file states this for the condition that a
half-orbit lies in a set, the form in which stable and unstable sets of a box are described.

## Main results

* `Flow.forall_nonneg_reverse_apply_mem_iff`: the orbit of `x` under `φ.reverse` lies in `s` at
  all times `t ≥ 0` if and only if its orbit under `φ` does at all times `t ≤ 0`.
* `Flow.forall_nonpos_reverse_apply_mem_iff`: the same with the two signs exchanged.
-/

public section

namespace Flow

variable {τ α : Type*} [TopologicalSpace τ] [AddCommGroup τ] [PartialOrder τ]
  [IsOrderedAddMonoid τ] [IsTopologicalAddGroup τ] [TopologicalSpace α]

/-- The forward half-orbit of `x` under the reversed flow `φ.reverse` lies in `s` if and only if
the backward half-orbit of `x` under `φ` does. -/
theorem forall_nonneg_reverse_apply_mem_iff (φ : Flow τ α) (x : α) (s : Set α) :
    (∀ t, 0 ≤ t → φ.reverse t x ∈ s) ↔ ∀ t, t ≤ 0 → φ t x ∈ s := by
  simp only [reverse_apply]
  exact ⟨fun h t ht ↦ by simpa using h (-t) (neg_nonneg.2 ht),
    fun h t ht ↦ h (-t) (neg_nonpos.2 ht)⟩

/-- The backward half-orbit of `x` under the reversed flow `φ.reverse` lies in `s` if and only if
the forward half-orbit of `x` under `φ` does. -/
theorem forall_nonpos_reverse_apply_mem_iff (φ : Flow τ α) (x : α) (s : Set α) :
    (∀ t, t ≤ 0 → φ.reverse t x ∈ s) ↔ ∀ t, 0 ≤ t → φ t x ∈ s := by
  simp only [reverse_apply]
  exact ⟨fun h t ht ↦ by simpa using h (-t) (neg_nonpos.2 ht),
    fun h t ht ↦ h (-t) (neg_nonneg.2 ht)⟩

end Flow

end
