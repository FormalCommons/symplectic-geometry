/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Path weights: scalar factors and nonvanishing

Two lemmas on Mathlib's path weights `Quiver.Path.weight`, beside those of Tau Ceti's
`TauCeti/Combinatorics/Quiver/Path/Weight.lean`:

* `Quiver.Path.weight_smul`: scaling each arrow weight by a scalar from a commutative monoid that
  acts compatibly scales the weight of a path by the weight of the scalars;
* `Quiver.Path.weight_ne_zero`: in a monoid with zero without zero divisors, a path whose arrow
  weights do not vanish has nonzero weight.
-/

public section

variable {V : Type*} [Quiver V]

namespace Quiver.Path

/-- **Scalar factors of arrow weights come out of path weights.** If each arrow weight is scaled
by a scalar, the weight of a path is scaled by the weight of the scalars along it. -/
theorem weight_smul {S M : Type*} [CommMonoid S] [Monoid M] [MulAction S M]
    [IsScalarTower S M M] [SMulCommClass S M M] (c : ∀ {a b : V}, (a ⟶ b) → S)
    (w : ∀ {a b : V}, (a ⟶ b) → M) {a b : V} (p : Quiver.Path a b) :
    p.weight (fun e ↦ c e • w e) = p.weight c • p.weight w := by
  induction p with
  | nil => simp [weight_nil]
  | cons p e ih => rw [weight_cons, weight_cons, weight_cons, ih, smul_mul_smul_comm]

/-- **Nonvanishing path weights.** In a monoid with zero without zero divisors, a path all of whose
arrow weights are nonzero has nonzero weight. -/
theorem weight_ne_zero {M : Type*} [MonoidWithZero M] [NoZeroDivisors M] [Nontrivial M]
    {w : ∀ {a b : V}, (a ⟶ b) → M} (hw : ∀ {a b : V} (e : a ⟶ b), w e ≠ 0) {a b : V}
    (p : Quiver.Path a b) : p.weight w ≠ 0 := by
  induction p with
  | nil => simp [weight_nil]
  | cons p e ih => rw [weight_cons]; exact mul_ne_zero ih (hw e)

end Quiver.Path

end
