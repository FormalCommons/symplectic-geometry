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
for subtraction: `Pi.continuousDiv` and `Pi.continuousSub`. Mathlib has the analogous instances
for multiplication and inversion (`Pi.continuousMul`, `Pi.continuousInv`), but none for division.

Without this instance, `ContinuousSub (Π i, G i)` is found through instances of priority 100,
such as `IsTopologicalAddGroup.to_continuousSub`, `continuousSub_of_discreteTopology` and
`continuousSub_of_indiscreteTopology`, whose searches can be long. This instance has the default
priority, so Lean tries it first, and it reduces the search to `ContinuousSub` on each factor.

The proof follows Mathlib's `Pi.continuousMul`.
-/

public section

/-- A product of spaces with continuous division has continuous division. -/
@[to_additive
  /-- A product of spaces with continuous subtraction has continuous subtraction. -/]
instance Pi.continuousDiv {ι : Type*} {G : ι → Type*} [∀ i, TopologicalSpace (G i)]
    [∀ i, Div (G i)] [∀ i, ContinuousDiv (G i)] : ContinuousDiv (∀ i, G i) where
  continuous_div' :=
    continuous_pi fun i ↦ (continuous_apply i).fst'.div' (continuous_apply i).snd'

end
