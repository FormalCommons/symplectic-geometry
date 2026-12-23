/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Continuous

/-!
# Lifting a map into a neighbourhood of one of its values

Let `f : X → Y` be continuous at `x` and `s` a neighbourhood of `f x`. Then `f` maps a
neighbourhood of `x` into `s`, so near `x` it factors through the inclusion of `s`: the map
`g : X → s` equal to `f y` where `f y ∈ s`, and to `f x` elsewhere, sends `x` to `f x` and
agrees with `f`, read in `Y`, near `x` (`ContinuousAt.exists_subtypeVal_comp_eventuallyEq`).

This is the topological step of the lifts of a `C^n` map, of a local diffeomorphism and of a map
with a derivative into an open subset of a manifold, which add the regularity of the lift at `x`.

## Main results

* `ContinuousAt.exists_subtypeVal_comp_eventuallyEq`: a map continuous at `x` lifts, near `x`,
  to a map into a given neighbourhood of `f x`, sending `x` to `f x`.
-/

public section

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Let `f : X → Y` be continuous at `x` and `s` a neighbourhood of `f x`. Then `f` lifts to `s`
near `x`: there is a map `g : X → s` with `g x = f x` whose composite with the inclusion of `s`
agrees with `f` on a neighbourhood of `x`. -/
theorem ContinuousAt.exists_subtypeVal_comp_eventuallyEq {f : X → Y} {x : X}
    (hf : ContinuousAt f x) {s : Set Y} (hs : s ∈ 𝓝 (f x)) :
    ∃ g : X → s, g x = ⟨f x, mem_of_mem_nhds hs⟩ ∧ Subtype.val ∘ g =ᶠ[𝓝 x] f := by
  classical
  -- Take `f y` where it lies in `s`, and `f x` elsewhere.
  refine ⟨fun y ↦ if h : f y ∈ s then ⟨f y, h⟩ else ⟨f x, mem_of_mem_nhds hs⟩,
    by simp [mem_of_mem_nhds hs], ?_⟩
  filter_upwards [hf.preimage_mem_nhds hs] with y hy
  simp [Set.mem_preimage.1 hy]

end
