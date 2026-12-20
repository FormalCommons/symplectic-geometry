/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction

/-!
# Continuity of the action on an orbit

A monoid `M` acts on each orbit `MulAction.orbit M a`, with the subspace topology, by restricting
its action on the ambient space (Mathlib's instance on the orbit). This file shows that the
restricted action is jointly continuous when the ambient one is
(`MulAction.orbit.continuousSMul`).
-/

public section

namespace MulAction

variable {M α : Type*} [Monoid M] [MulAction M α] [TopologicalSpace M] [TopologicalSpace α]

/-- The action of `M` on an orbit of a jointly continuous action is jointly continuous. -/
@[to_additive /-- The action of `M` on an orbit of a jointly continuous action is jointly
continuous. -/]
instance orbit.continuousSMul [ContinuousSMul M α] (a : α) : ContinuousSMul M (orbit M a) :=
  ⟨(continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩

end MulAction

end
