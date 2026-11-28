/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Coprimality of polynomials through their roots in an algebraically closed field

Over a field `k`, two polynomials are coprime when, for some set `S` of an algebraically
closed extension `K`, all roots in `K` of the first lie in `S` and no root in `K` of the second
does. This is a direct consequence of Mathlib's
`Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed`.

## Main results

* `Polynomial.isCoprime_of_forall_aeval_eq_zero_mem`: polynomials whose roots in an algebraically
  closed field are separated by a set are coprime.
-/

public section

namespace Polynomial

/-- Two polynomials over a field `k` are coprime if, for some set `S` in an algebraically closed
extension `K`, all roots in `K` of the first lie in `S` and no root in `K` of the second does. -/
theorem isCoprime_of_forall_aeval_eq_zero_mem {k K : Type*} [Field k] [Field K] [IsAlgClosed K]
    [Algebra k K] {S : Set K} {p q : k[X]} (hp : ∀ z : K, aeval z p = 0 → z ∈ S)
    (hq : ∀ z : K, aeval z q = 0 → z ∉ S) : IsCoprime p q :=
  (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := k) K p q).2 fun z =>
    or_iff_not_imp_left.2 fun h hz => hq z hz (hp z (not_not.1 h))

end Polynomial

end
