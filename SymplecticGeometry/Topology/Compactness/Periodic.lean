/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Field.Periodic

/-!
# Compact range of a family that is periodic in a real parameter

A family `f t x`, periodic in `t ∈ ℝ` with a nonzero period and jointly continuous in `(t, x)`
with `x` in a compact space, has compact range
(`Function.Periodic.isCompact_range_uncurry`): its values are already taken for `t` in one
period. This is the parametrised version of Mathlib's `Function.Periodic.compact_of_continuous`,
whose proof it adapts; Tau Ceti's `Function.Periodic.exists_bound_of_continuous_uncurry` gives
only a bound on the norm.
-/

public section

open Set

namespace Function

/-- A family `f t x`, periodic in `t ∈ ℝ` with a nonzero period and jointly continuous in
`(t, x)` with `x` in a compact space, has compact range. -/
theorem Periodic.isCompact_range_uncurry {X α : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace α] {f : ℝ → X → α} {c : ℝ} (hp : Periodic f c) (hc : c ≠ 0)
    (hf : Continuous (uncurry f)) : IsCompact (range (uncurry f)) := by
  have himage := hp.image_uIcc hc 0
  rw [zero_add] at himage
  have : range (uncurry f) = uncurry f '' (uIcc 0 c ×ˢ univ) := by
    refine (image_subset_range _ _).antisymm' ?_
    rintro _ ⟨⟨t, x⟩, rfl⟩
    obtain ⟨t', ht', hft⟩ : f t ∈ f '' uIcc 0 c := himage.symm ▸ mem_range_self t
    exact ⟨(t', x), ⟨ht', mem_univ x⟩, by simp [hft]⟩
  rw [this]
  exact (isCompact_uIcc.prod isCompact_univ).image hf

end Function
