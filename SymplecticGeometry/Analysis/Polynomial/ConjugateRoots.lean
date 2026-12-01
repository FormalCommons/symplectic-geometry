/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Complex roots of irreducible real polynomials

The complex roots of an irreducible real polynomial are a single root `z` and its conjugate
(`Irreducible.eq_or_eq_conj_of_aeval_eq_zero`), since such a polynomial divides
`X ^ 2 - 2 (re z) X + |z| ^ 2`, the quadratic of Mathlib's
`Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero`.

For the splitting of a monic real polynomial into coprime factors along a conjugation-stable
choice of its complex roots, see Tau Ceti's
`Polynomial.Monic.exists_isCoprime_factors_of_conj_invariant`.
-/

public section

open Polynomial ComplexConjugate

/-- Two complex roots of an irreducible real polynomial are equal or complex conjugate. -/
theorem Irreducible.eq_or_eq_conj_of_aeval_eq_zero {a : ℝ[X]} (ha : Irreducible a) {z w : ℂ}
    (hz : aeval z a = 0) (hw : aeval w a = 0) : w = z ∨ w = conj z := by
  set q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)
  have hq (u : ℂ) : aeval u q = (u - z) * (u - conj z) := by
    have h₁ : ((2 : ℝ) : ℂ) * (z.re : ℂ) = z + conj z := by
      rw [← Complex.ofReal_mul, Complex.add_conj]
    have h₂ : ((Complex.normSq z : ℝ) : ℂ) = z * conj z := (Complex.mul_conj z).symm
    simp only [q, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Complex.coe_algebraMap, h₂]
    linear_combination (-u) * h₁
  obtain ⟨r, hr⟩ := ha.dvd_iff_not_isCoprime.2 fun h =>
    ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℝ) ℂ a q).1 h z).elim (· hz)
      (· (by rw [hq]; ring))
  have := hq w
  rw [hr, map_mul, hw, zero_mul, eq_comm, mul_eq_zero, sub_eq_zero, sub_eq_zero] at this
  exact this

end
