/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Almost free group actions

An action of a group `G` on a type `X` is *almost free* (`MulAction.IsAlmostFree`) when every
stabilizer is finite. Almost free actions of the circle are the setting of Pardon's localization
theorem for circle actions on implicit atlases.

## Main definitions and results

* `MulAction.IsAlmostFree G X`: every stabilizer `stabilizer G x` is finite.
* `MulAction.IsAlmostFree.subtype`: the restriction of an almost free action to an invariant
  subset (a `SubMulAction`) is almost free.
* `MulAction.IsAlmostFree.of_eq_one`: an action in which `g • x = x` forces `g = 1` is almost
  free; `MulAction.IsAlmostFree.of_finite`: every action of a finite group is almost free.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.2
-/

public section

namespace MulAction

variable (G X : Type*) [Group G] [MulAction G X]

/-- An action of a group `G` on `X` is **almost free** if the stabilizer of every point is
finite. -/
def IsAlmostFree : Prop :=
  ∀ x : X, Finite (stabilizer G x)

variable {G X}

theorem isAlmostFree_iff : IsAlmostFree G X ↔ ∀ x : X, Finite (stabilizer G x) :=
  Iff.rfl

/-- The restriction of an almost free action to an invariant subset is almost free. -/
theorem IsAlmostFree.subtype (h : IsAlmostFree G X) (p : SubMulAction G X) :
    IsAlmostFree G p := fun x ↦ by
  rw [SubMulAction.stabilizer_of_subMul]
  exact h x

/-- An action in which only the identity has a fixed point is almost free: all stabilizers are
trivial. -/
theorem IsAlmostFree.of_eq_one (h : ∀ (g : G) (x : X), g • x = x → g = 1) :
    IsAlmostFree G X := fun x ↦ by
  rw [(Subgroup.eq_bot_iff_forall (stabilizer G x)).2 fun g hg ↦ h g x hg]
  infer_instance

/-- Every action of a finite group is almost free. -/
theorem IsAlmostFree.of_finite [Finite G] : IsAlmostFree G X :=
  fun _ ↦ inferInstance

end MulAction

end
