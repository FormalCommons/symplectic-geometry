/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Total degree of multivariate polynomials

Two facts about the total degree of a multivariate polynomial.

* `MvPolynomial.totalDegree_ne_zero_of_eval_eq_zero`: a nonzero polynomial that vanishes at some
  point has positive total degree. A polynomial of total degree zero is a constant `C r`, by
  Mathlib's `MvPolynomial.totalDegree_eq_zero_iff_eq_C`.
* `MvPolynomial.totalDegree_sum_monomial_le`: replacing the coefficients of `P` on its support by
  arbitrary ones, possibly in another semiring, does not raise the total degree.
* `MvPolynomial.totalDegree_addMonoidAlgebra_map_le`: neither does mapping the coefficients along
  an additive monoid homomorphism.
-/

public section

namespace MvPolynomial

/-- A nonzero polynomial that vanishes somewhere is not constant. -/
theorem totalDegree_ne_zero_of_eval_eq_zero {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) {x : σ → R} (hx : eval x P = 0) :
    P.totalDegree ≠ 0 := fun h ↦ by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [h, eval_C] at hx
  exact hP (by rw [h, hx, map_zero])

/-- Replacing the coefficients of `P` on its support by arbitrary ones, possibly in another
semiring, gives a polynomial of total degree at most that of `P`. -/
theorem totalDegree_sum_monomial_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (P : MvPolynomial σ R) (c : (σ →₀ ℕ) → S) :
    (∑ d ∈ P.support, monomial d (c d)).totalDegree ≤ P.totalDegree :=
  totalDegree_finsetSum_le fun d hd ↦ (totalDegree_monomial_le d _).trans (le_totalDegree hd)

/-- Mapping the coefficients of `P` along an additive monoid homomorphism, possibly into another
semiring, gives a polynomial of total degree at most that of `P`. -/
theorem totalDegree_addMonoidAlgebra_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+ S) (P : MvPolynomial σ R) :
    totalDegree (AddMonoidAlgebra.map f P : MvPolynomial σ S) ≤ P.totalDegree := by
  refine Finset.sup_mono fun d hd ↦ ?_
  simp only [mem_support_iff] at hd ⊢
  exact fun h ↦ hd (by simp [AddMonoidAlgebra.coeff_map, h])

end MvPolynomial

end
