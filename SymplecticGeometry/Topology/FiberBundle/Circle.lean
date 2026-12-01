/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.FiberBundle.Basic
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Fibre bundles with fibre the circle

Each fibre of a fibre bundle is homeomorphic to its model fibre, so it is nonempty when the model
fibre is. This file records the case of the unit circle `Circle` as an instance, so that
`Nonempty (P b)` is found by instance search for every fibre bundle `P` with fibre `Circle`, such
as a principal `Circle`-bundle and its pull-backs. It is Tau Ceti's
`TauCeti.nonempty_fiber_of_nonempty` with `F = Circle`.

The instance cannot be stated for an arbitrary nonempty model fibre `F`, since the fibre `P b`
does not determine `F`.
-/

public section

open Bundle

namespace FiberBundle

variable {B : Type*} [TopologicalSpace B] {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle Circle P]

/-- The fibres of a fibre bundle with fibre `Circle` are nonempty. -/
instance instNonemptyCircle (b : B) : Nonempty (P b) :=
  TauCeti.nonempty_fiber_of_nonempty Circle P b

end FiberBundle

end
