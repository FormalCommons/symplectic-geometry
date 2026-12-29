/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Data.Fin.Tuple.Spacing
public import Mathlib.Algebra.GroupWithZero.Action.Defs

/-!
# Gaps between points of an interval: linearity

Tau Ceti's `TauCeti.tupleSpacings a b x` takes the successive differences of the tuple `x` with
the endpoints `a` and `b` adjoined. This file adds that it is additive and equivariant in the
triple `(a, b, x)` (`TauCeti.tupleSpacings_add`, `TauCeti.tupleSpacings_smul`).
-/

public section

namespace TauCeti

variable {R : Type*} {n : ℕ}

section AddCommGroup

variable [AddCommGroup R]

theorem tupleSpacings_add (a b a' b' : R) (x y : Fin n → R) :
    tupleSpacings (a + a') (b + b') (x + y) = tupleSpacings a b x + tupleSpacings a' b' y := by
  have h : (Fin.cons (a + a') (Fin.snoc (x + y) (b + b')) : Fin (n + 2) → R) =
      Fin.cons a (Fin.snoc x b) + Fin.cons a' (Fin.snoc y b') := by
    ext j
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simp
  ext i
  simp only [tupleSpacings_apply, h, Pi.add_apply]
  exact add_sub_add_comm _ _ _ _

theorem tupleSpacings_smul {S : Type*} [Monoid S] [DistribMulAction S R] (c : S) (a b : R)
    (x : Fin n → R) : tupleSpacings (c • a) (c • b) (c • x) = c • tupleSpacings a b x := by
  have h : (Fin.cons (c • a) (Fin.snoc (c • x) (c • b)) : Fin (n + 2) → R) =
      c • Fin.cons a (Fin.snoc x b) := by
    ext j
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simp
  ext i
  simp only [tupleSpacings_apply, h, Pi.smul_apply, smul_sub]

end AddCommGroup

end TauCeti

end
