/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Almost-everywhere statements from local ones

In a second-countable space, a property that holds almost everywhere on a neighbourhood of each
point of a set `s` holds almost everywhere on `s`. This is the almost-everywhere form of
Mathlib's `measure_null_of_locally_null`, which it follows.

## Main results

* `MeasureTheory.ae_imp_of_forall_mem_nhds`: if each point of `s` has a neighbourhood `u` with
  `∀ᵐ y, y ∈ u → p y`, then `∀ᵐ y, y ∈ s → p y`.
-/

public section

open Filter Set Topology

namespace MeasureTheory

variable {α F : Type*} [TopologicalSpace α] [SecondCountableTopology α]
  [FunLike F (Set α) ENNReal] [OuterMeasureClass F α] {μ : F}

/-- **Almost-everywhere statements are local.** In a second-countable space, if every point of
`s` has a neighbourhood `u` such that `p` holds at almost every point of `u`, then `p` holds at
almost every point of `s`. -/
theorem ae_imp_of_forall_mem_nhds {s : Set α} {p : α → Prop}
    (h : ∀ x ∈ s, ∃ u ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ u → p y) : ∀ᵐ y ∂μ, y ∈ s → p y := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  obtain ⟨u, hu, hp⟩ := h x (not_imp.1 hx).1
  refine ⟨_, inter_mem_nhdsWithin _ hu,
    measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hp)⟩
  exact fun h' ↦ hy.1 fun _ ↦ h' hy.2

end MeasureTheory

end
