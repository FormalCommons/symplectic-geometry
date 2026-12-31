/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ComplexShapeSigns

/-!
# The sign of chain complexes over `ℕ` acting by integers

Mathlib gives `ComplexShape.down ℕ` the sign `ε n = (-1) ^ n` in the units `ℤˣ`
(`ComplexShape.ε_down_ℕ`). In the Leibniz rule of the tensor product of chain complexes this sign
acts on morphisms through the coercion to `ℤ`. This file states that action as the action of the
integer `(-1) ^ n` (`ComplexShape.ε_down_ℕ_smul`), so that proofs about tensor products of chain
complexes evaluate the sign in one rewrite.
-/

public section

namespace ComplexShape

/-- The sign `ε n` of `ComplexShape.down ℕ` acts as the integer `(-1) ^ n`. -/
theorem ε_down_ℕ_smul {M : Type*} [SMul ℤ M] (n : ℕ) (x : M) :
    (ComplexShape.down ℕ).ε n • x = ((-1 : ℤ) ^ n) • x := by
  rw [ε_down_ℕ, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

end ComplexShape

end
