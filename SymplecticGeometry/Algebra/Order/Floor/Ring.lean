/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Precomposition with the fractional part

A supplement to `Mathlib.Algebra.Order.Floor.Ring`: in a linearly ordered ring with a floor,
precomposing any map `g` with `Int.fract` does not change it on `[0, 1)`
(`Int.eqOn_comp_fract_Ico`), since `Int.fract` is the identity there (Mathlib's
`Int.fract_eq_self`).
-/

public section

namespace Int

/-- Precomposing a map `g` with the fractional part leaves it unchanged on `[0, 1)`. -/
theorem eqOn_comp_fract_Ico {R X : Type*} [Ring R] [LinearOrder R] [FloorRing R] (g : R → X) :
    Set.EqOn (g ∘ Int.fract) g (Set.Ico 0 1) := fun _ ht ↦ by
  simp [Int.fract_eq_self.2 ht]

end Int

end
