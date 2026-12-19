/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Locally constant functions and paths

A locally constant function takes the same value at the two ends of a path, and on a locally
path-connected space a function is locally constant as soon as it takes the same value at any two
points that a path joins.

## Main results

* `IsLocallyConstant.apply_eq_of_joined`: a locally constant function is constant along paths.
* `IsLocallyConstant.of_forall_joined`: on a locally path-connected space, a function that is
  constant along paths is locally constant.

These are the path versions of Mathlib's `IsLocallyConstant.apply_eq_of_isPreconnected` and
`IsLocallyConstant.of_constant_on_connected_components`.
-/

public section

namespace IsLocallyConstant

variable {X Y : Type*} [TopologicalSpace X] {f : X → Y}

/-- A locally constant function takes the same value at any two points that a path joins. -/
theorem apply_eq_of_joined (hf : IsLocallyConstant f) {x y : X} (h : Joined x y) : f x = f y := by
  obtain ⟨γ⟩ := h
  simpa using (hf.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace 0 1

/-- On a locally path-connected space, a function that takes the same value at any two points
that a path joins is locally constant. -/
theorem of_forall_joined [LocallyPathConnectedSpace X] (h : ∀ x y : X, Joined x y → f x = f y) :
    IsLocallyConstant f :=
  (iff_eventually_eq f).mpr fun x ↦ by
    filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)] with y hy
    exact (h x y hy).symm

end IsLocallyConstant

end
