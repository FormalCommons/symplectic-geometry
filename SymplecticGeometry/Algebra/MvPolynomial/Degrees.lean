/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Total degree of multivariate polynomials

Some facts about the total degree of a multivariate polynomial.

* `MvPolynomial.totalDegree_ne_zero_of_eval_eq_zero`: a nonzero polynomial that vanishes at some
  point has positive total degree. A polynomial of total degree zero is a constant `C r`, by
  Mathlib's `MvPolynomial.totalDegree_eq_zero_iff_eq_C`.
* `MvPolynomial.totalDegree_sum_monomial_le`: replacing the coefficients of `P` on its support by
  arbitrary ones, possibly in another semiring, does not raise the total degree.
* `MvPolynomial.totalDegree_addMonoidAlgebra_map_le`: neither does mapping the coefficients along
  an additive monoid homomorphism.
* `MvPolynomial.totalDegree_mul_le_of_le`, `MvPolynomial.totalDegree_ite_zero_le`: bounds on the
  total degree of a product and of `if q then P else 0`, from bounds on the factors and on `P`.
* `MvPolynomial.totalDegree_C_mul_le`: multiplying by a constant does not raise the total degree,
  from Mathlib's `MvPolynomial.totalDegree_smul_le`.
* `MvPolynomial.totalDegree_cramer_apply_le`: the entries of `cramer A b` have total degree at
  most the size of `A` times a bound on the degrees of the entries of `A` and `b`, from Tau
  Ceti's `MvPolynomial.totalDegree_det_le`.
* `MvPolynomial.totalDegree_X_add_smul_X_le`, `MvPolynomial.totalDegree_X_sub_smul_X_le`: the
  linear polynomials `X i + c • X j` and `X i - c • X j` have total degree at most one, by Tau
  Ceti's `TauCeti.totalDegree_X_le`.
* `MvPolynomial.exists_totalDegree_le_eval_comp_val_eq`: fixing one variable of a polynomial to a
  constant leaves a polynomial in the other variables of no larger total degree, by Tau Ceti's
  `MvPolynomial.totalDegree_aeval_le`.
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

/-- If `P` and `Q` have total degree at most `i` and `j`, then `P * Q` has total degree at most
`i + j`. -/
theorem totalDegree_mul_le_of_le {σ R : Type*} [CommSemiring R] {P Q : MvPolynomial σ R}
    {i j : ℕ} (hP : P.totalDegree ≤ i) (hQ : Q.totalDegree ≤ j) :
    (P * Q).totalDegree ≤ i + j :=
  (totalDegree_mul _ _).trans (add_le_add hP hQ)

/-- Multiplying a polynomial by a constant `C a` does not raise its total degree. -/
theorem totalDegree_C_mul_le {σ R : Type*} [CommSemiring R] (a : R) (P : MvPolynomial σ R) :
    (C a * P).totalDegree ≤ P.totalDegree := by
  rw [C_mul']
  exact totalDegree_smul_le _ _

/-- If `P` has total degree at most `i`, then so has `if q then P else 0`. -/
theorem totalDegree_ite_zero_le {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {i : ℕ}
    (q : Prop) [Decidable q] (hP : P.totalDegree ≤ i) :
    (if q then P else 0).totalDegree ≤ i := by
  split_ifs
  exacts [hP, by simp]

/-- If the entries of a square matrix `A` and of a vector `b` of polynomials have total degree at
most `d`, then each entry of `cramer A b` has total degree at most `d` times the size of `A`. -/
theorem totalDegree_cramer_apply_le {σ R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A : Matrix n n (MvPolynomial σ R)} {b : n → MvPolynomial σ R} {d : ℕ}
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (hb : ∀ i, (b i).totalDegree ≤ d) (j : n) :
    (Matrix.cramer A b j).totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.cramer_apply]
  refine totalDegree_det_le fun i l ↦ ?_
  rw [Matrix.updateCol_apply]
  split_ifs
  exacts [hb i, hA i l]

/-- The polynomial `X i + c • X j` has total degree at most one. -/
theorem totalDegree_X_add_smul_X_le {σ R : Type*} [CommSemiring R] (i j : σ) (c : R) :
    (X i + c • X j : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans <| max_le (TauCeti.totalDegree_X_le _)
    ((totalDegree_smul_le _ _).trans (TauCeti.totalDegree_X_le _))

/-- The polynomial `X i - c • X j` has total degree at most one. -/
theorem totalDegree_X_sub_smul_X_le {σ R : Type*} [CommRing R] (i j : σ) (c : R) :
    (X i - c • X j : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans <| max_le (TauCeti.totalDegree_X_le _)
    ((totalDegree_smul_le _ _).trans (TauCeti.totalDegree_X_le _))

/-- Fixing the variable `i₀` of `q` to the constant `a` gives a polynomial `q'` in the other
variables, of total degree at most that of `q`: at every point `x` with `x i₀ = a`, `q'` takes at
the other coordinates of `x` the value of `q` at `x`. -/
theorem exists_totalDegree_le_eval_comp_val_eq {ι R : Type*} [CommSemiring R]
    (q : MvPolynomial ι R) (i₀ : ι) (a : R) :
    ∃ q' : MvPolynomial {i // i ≠ i₀} R, q'.totalDegree ≤ q.totalDegree ∧
      ∀ x : ι → R, x i₀ = a → eval (x ∘ Subtype.val) q' = eval x q := by
  classical
  let g (i : ι) : MvPolynomial {i // i ≠ i₀} R := if h : i = i₀ then C a else X ⟨i, h⟩
  refine ⟨aeval g q, (totalDegree_aeval_le q fun i _ ↦ ?_).trans_eq (mul_one _), fun x hx ↦ ?_⟩
  · by_cases h : i = i₀ <;> simp [g, h]
  · have hev : eval (x ∘ Subtype.val) (aeval g q) =
        eval (fun i ↦ eval (x ∘ Subtype.val) (g i)) q := by
      simpa [aeval_eq_eval] using comp_aeval_apply g (aeval (x ∘ Subtype.val)) q
    rw [hev]
    congr 2
    funext i
    by_cases h : i = i₀
    · subst h
      simp [g, hx]
    · simp [g, h]

end MvPolynomial

end
