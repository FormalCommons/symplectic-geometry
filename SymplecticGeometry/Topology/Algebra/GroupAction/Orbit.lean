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
its action on the ambient space (Mathlib's instance on the orbit). Tau Ceti's
`MulAction.continuousSMul_orbit` shows that the restricted action is jointly continuous when the
ambient one is. This file gives the additive form, `AddAction.continuousVAdd_orbit`, which Tau
Ceti does not state.

It also defines the orbit map `MulAction.toOrbit M a : M → orbit M a`, `g ↦ g • a`, with values
in the orbit. It is surjective and equivariant, continuous when the action is, and a quotient map
when moreover `M` is compact and the space is Hausdorff (`MulAction.isQuotientMap_toOrbit`), as a
continuous surjection from a compact space onto a Hausdorff one. These declarations have
additive forms for `AddAction`, such as `AddAction.toOrbit`.
-/

public section

namespace MulAction

variable {M α : Type*} [Monoid M] [MulAction M α]

variable (M) in
/-- The orbit map `g ↦ g • a` of `a`, as a map from `M` onto the orbit of `a`. -/
@[to_additive /-- The orbit map `g ↦ g +ᵥ a` of `a`, as a map from `M` onto the orbit of
`a`. -/]
def toOrbit (a : α) (g : M) : orbit M a :=
  ⟨g • a, mem_orbit a g⟩

@[to_additive (attr := simp)]
theorem coe_toOrbit (a : α) (g : M) : (toOrbit M a g : α) = g • a :=
  (rfl)

@[to_additive]
theorem toOrbit_surjective (a : α) : Function.Surjective (toOrbit M a) :=
  fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩

@[to_additive]
theorem toOrbit_mul (a : α) (g h : M) : toOrbit M a (g * h) = g • toOrbit M a h :=
  Subtype.ext (by simp [mul_smul])

variable [TopologicalSpace M] [TopologicalSpace α]

@[to_additive (attr := fun_prop)]
theorem continuous_toOrbit [ContinuousSMul M α] (a : α) : Continuous (toOrbit M a) :=
  (continuous_id.smul continuous_const).subtype_mk _

/-- For a compact monoid acting continuously on a Hausdorff space, the orbit map onto the orbit of
`a` is a quotient map. -/
@[to_additive /-- For a compact additive monoid acting continuously on a Hausdorff space, the
orbit map onto the orbit of `a` is a quotient map. -/]
theorem isQuotientMap_toOrbit [ContinuousSMul M α] [CompactSpace M] [T2Space α] (a : α) :
    Topology.IsQuotientMap (toOrbit M a) :=
  .of_surjective_continuous (toOrbit_surjective a) (continuous_toOrbit a)

end MulAction

namespace AddAction

variable {M α : Type*} [AddMonoid M] [AddAction M α] [TopologicalSpace M] [TopologicalSpace α]

/-- The action of `M` on an orbit of a jointly continuous additive action is jointly continuous.
Tau Ceti's `MulAction.continuousSMul_orbit` is the multiplicative form. -/
instance continuousVAdd_orbit [ContinuousVAdd M α] (a : α) : ContinuousVAdd M (orbit M a) :=
  ⟨(continuous_fst.vadd (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩

end AddAction

end
