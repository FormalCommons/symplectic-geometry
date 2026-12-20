/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Constructions

/-!
# Continuous division and subtraction on products

A product `Π i, G i` of spaces with continuous division has continuous division, and likewise
for subtraction: `Pi.continuousDiv'` and `Pi.continuousSub`. Mathlib has the analogous instances
for multiplication and inversion (`Pi.continuousMul`, `Pi.continuousInv`), but none for division.

Without this instance, `ContinuousSub (Π i, G i)` is found only through
`IsTopologicalAddGroup.to_continuousSub` or `continuousSub_of_indiscreteTopology`. Both have
priority 100, and the second is tried first. Its search for `IndiscreteTopology` on each factor
can be long and fails, for example on a submodule of a nested product of Sobolev spaces, where it
runs out of time. This instance has the default priority, so Lean tries it first, and it reduces
the search to `ContinuousSub` on each factor.

The proof follows Mathlib's `Pi.continuousMul`.
-/

public section

/-- A product of spaces with continuous division has continuous division. -/
@[to_additive Pi.continuousSub
  /-- A product of spaces with continuous subtraction has continuous subtraction. -/]
instance Pi.continuousDiv' {ι : Type*} {G : ι → Type*} [∀ i, TopologicalSpace (G i)]
    [∀ i, Div (G i)] [∀ i, ContinuousDiv (G i)] : ContinuousDiv (∀ i, G i) where
  continuous_div' :=
    continuous_pi fun i ↦ (continuous_apply i).fst'.div' (continuous_apply i).snd'

end
