/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower bounds of lower semicontinuous functions near a compact set

A lower semicontinuous function that is strictly greater than `a` at every point of a compact set
`K` is strictly greater than some `b > a` on a neighbourhood of `K`: it attains its minimum on `K`
(`LowerSemicontinuousOn.exists_isMinOn`), any `b` strictly between `a` and that minimum works on
`K`, and the strict superlevel set `{x | b < f x}` is open.

## Main results

* `IsCompact.exists_mem_nhdsSet_forall_lt_of_lowerSemicontinuous`: the bound above.
-/

public section

open Filter Topology Set

variable {X α : Type*} [TopologicalSpace X] [LinearOrder α] [DenselyOrdered α]
  [NoMaxOrder α]

/-- If a lower semicontinuous function `f` is strictly greater than `a` at every point of a
compact set `K`, then there are a neighbourhood `U` of `K` and `b > a` with `b < f x` for every
`x ∈ U`. -/
theorem IsCompact.exists_mem_nhdsSet_forall_lt_of_lowerSemicontinuous {K : Set X} {f : X → α}
    {a : α} (hK : IsCompact K) (hf : LowerSemicontinuous f) (ha : ∀ x ∈ K, a < f x) :
    ∃ U ∈ 𝓝ˢ K, ∃ b > a, ∀ x ∈ U, b < f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨b, hb⟩ := exists_gt a
    exact ⟨∅, by simp, b, hb, by simp⟩
  obtain ⟨x₁, hx₁, hmin⟩ := (hf.lowerSemicontinuousOn K).exists_isMinOn hne hK
  obtain ⟨b, hab, hb⟩ := exists_between (ha x₁ hx₁)
  exact ⟨{x | b < f x}, (hf.isOpen_preimage b).mem_nhdsSet.2 fun x hx ↦ hb.trans_le (hmin hx),
    b, hab, fun _ hx ↦ hx⟩
