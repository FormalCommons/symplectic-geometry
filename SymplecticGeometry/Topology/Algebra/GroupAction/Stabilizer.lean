/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Closedness of stabilizers

When the orbit map `g ↦ g • x` is continuous and points are closed, the identity component of the
stabilizer of `x` is closed, so that in a Lie group it is a Lie group as a closed subgroup.

A discrete stabilizer stays discrete at the other points of its orbit by Tau Ceti's
`TauCeti.discreteTopology_stabilizer_of_mem_orbit`.

## Main results

* `MulAction.isClosed_ambientConnectedComponentOfOne_stabilizer`: the identity component of the
  stabilizer of a point with continuous orbit map in a `T₁` space is closed.
-/

public section

/-- If the orbit map `g ↦ g • x` is continuous and points are closed, then the identity component
of the stabilizer of `x` is closed in `G`. -/
theorem MulAction.isClosed_ambientConnectedComponentOfOne_stabilizer {G α : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G α] [TopologicalSpace α] [T1Space α]
    {x : α} (hx : Continuous fun g : G ↦ g • x) :
    IsClosed ((stabilizer G x).ambientConnectedComponentOfOne : Set G) :=
  Subgroup.isClosed_ambientConnectedComponentOfOne <| TauCeti.isClosed_stabilizer hx

end
