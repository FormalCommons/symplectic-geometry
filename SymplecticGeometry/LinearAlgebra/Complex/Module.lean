/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Complex.Basic

/-!
# Multiplication by `I` on a complex module

In a complex module, multiplying twice by `I` is negation.

## Main results

* `Complex.I_smul_I_smul`: `I • I • x = -x`. It is the form, with the sign on the right, of Tau
  Ceti's `Complex.neg_I_smul_I_smul` (`-I • I • x = x`).
-/

public section

namespace Complex

/-- In a complex module, multiplying twice by `I` is negation: `I • I • x = -x`. -/
@[simp]
theorem I_smul_I_smul {X : Type*} [AddCommGroup X] [Module ℂ X] (x : X) : I • I • x = -x := by
  rw [smul_smul, I_mul_I, neg_one_smul]

end Complex

end
