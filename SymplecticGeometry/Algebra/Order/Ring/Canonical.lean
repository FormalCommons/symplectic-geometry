/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Canonical

/-!
# Inequalities in canonically ordered semirings

Supplements to `Mathlib.Algebra.Order.Ring.Canonical`.

* `SymplecticGeometry.add_le_of_add_mul_one_add_le`: `m + ε (1 + S) ≤ a` implies `m + ε ≤ a`.
  In `ℝ≥0` it turns the cone condition `m + ε (1 + S) ≤ ‖B⁻¹‖₊⁻¹` of the box estimates of
  `SymplecticGeometry.Dynamics.LambdaLemma.GraphTransform` into the bound `m + ε ≤ ‖B⁻¹‖₊⁻¹`
  under which the unstable coordinate grows by a factor at least `m`.
-/

public section

namespace SymplecticGeometry

/-- In a canonically ordered semiring, `m + ε * (1 + S) ≤ a` implies `m + ε ≤ a`. -/
theorem add_le_of_add_mul_one_add_le {α : Type*} [NonAssocSemiring α] [PartialOrder α]
    [CanonicallyOrderedAdd α] {m ε S a : α} (h : m + ε * (1 + S) ≤ a) : m + ε ≤ a :=
  h.trans' (add_le_add_right (le_mul_of_one_le_right' le_self_add) m)

end SymplecticGeometry

end
