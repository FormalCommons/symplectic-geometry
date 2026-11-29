/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.Analysis.Complex.Euclidean.Space
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Complex
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Complex polynomials in real coordinates

A complex polynomial in complex coordinates `z : σ → ℂ` and their conjugates `conj z` has real
and imaginary parts that are real polynomials, of no larger total degree, in the real coordinates
`TauCeti.complexToRealEuclidean σ z` of `z`: `Sum.inl i` the real part and `Sum.inr i` the
imaginary part of `z i`. Products such as `conj (z i) * P(z)` are themselves polynomials in
`(z, conj z)`, so they are covered by the first statement.

## Main results

* `MvPolynomial.totalDegree_sum_monomial_le`: replacing the coefficients of `P` by arbitrary ones
  on its support does not raise the total degree.
* `MvPolynomial.exists_re_im_eval_sumElim_conj`: the real and imaginary parts of `q(z, conj z)`,
  for `q : MvPolynomial (σ ⊕ σ) ℂ`, are evaluations at the real coordinates of `z` of real
  polynomials of total degree at most that of `q`.
* `MvPolynomial.exists_re_im_eval` and `MvPolynomial.exists_re_im_eval_conj`: the same for
  `P(z)` and `P(conj z)`, with `P : MvPolynomial σ ℂ`.

The substitution `z = x + y I`, `conj z = x - y I` follows the proof of Tau Ceti's
`TauCeti.isSemialgebraic_setOf_eval_sumElim_star_eq_zero`; the coefficientwise real and imaginary
parts are those of `MvPolynomial.re_eval_ofReal` and `MvPolynomial.im_eval_ofReal`.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
-/

public section

open ComplexConjugate

namespace MvPolynomial

variable {σ : Type*}

/-- Replacing the coefficients of `P` on its support by arbitrary ones, possibly in another
semiring, gives a polynomial of total degree at most that of `P`. -/
theorem totalDegree_sum_monomial_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (P : MvPolynomial σ R) (c : (σ →₀ ℕ) → S) :
    (∑ d ∈ P.support, monomial d (c d)).totalDegree ≤ P.totalDegree :=
  totalDegree_finsetSum_le fun d hd ↦ (totalDegree_monomial_le d _).trans (le_totalDegree hd)

/-- The real and imaginary parts of `q(z, conj z)`, for a complex polynomial `q` in the
coordinates `z : σ → ℂ` and their conjugates, are real polynomials of total degree at most that
of `q` in the real coordinates `TauCeti.complexToRealEuclidean σ z` of `z`. -/
theorem exists_re_im_eval_sumElim_conj [Fintype σ] (q : MvPolynomial (σ ⊕ σ) ℂ) :
    ∃ p₁ p₂ : MvPolynomial (σ ⊕ σ) ℝ,
      p₁.totalDegree ≤ q.totalDegree ∧ p₂.totalDegree ≤ q.totalDegree ∧
      ∀ z : σ → ℂ,
        (eval (Sum.elim z fun i ↦ conj (z i)) q).re =
            eval (TauCeti.complexToRealEuclidean σ z).ofLp p₁ ∧
          (eval (Sum.elim z fun i ↦ conj (z i)) q).im =
            eval (TauCeti.complexToRealEuclidean σ z).ofLp p₂ := by
  -- Substitute `z = x + y I` and `conj z = x - y I`.
  let L : σ ⊕ σ → MvPolynomial (σ ⊕ σ) ℂ :=
    Sum.elim (fun i ↦ X (.inl i) + Complex.I • X (.inr i))
      (fun i ↦ X (.inl i) - Complex.I • X (.inr i))
  have hI (i : σ) : (Complex.I • X (.inr i) : MvPolynomial (σ ⊕ σ) ℂ).totalDegree ≤ 1 :=
    (totalDegree_smul_le _ _).trans (TauCeti.totalDegree_X_le _)
  have hL (t : σ ⊕ σ) : (L t).totalDegree ≤ 1 := by
    cases t with
    | inl i => exact (totalDegree_add _ _).trans (max_le (TauCeti.totalDegree_X_le _) (hI i))
    | inr i => exact (totalDegree_sub _ _).trans (max_le (TauCeti.totalDegree_X_le _) (hI i))
  obtain ⟨Q, hQ_def⟩ : ∃ Q, aeval L q = Q := ⟨_, rfl⟩
  have hQ : Q.totalDegree ≤ q.totalDegree :=
    hQ_def ▸ (totalDegree_aeval_le q fun t _ ↦ hL t).trans_eq (mul_one _)
  have heval (z : σ → ℂ) : eval (Sum.elim z fun i ↦ conj (z i)) q =
      eval (fun s ↦ ((TauCeti.complexToRealEuclidean σ z).ofLp s : ℂ)) Q := by
    have hLz : (fun t ↦ eval (fun s ↦ ((TauCeti.complexToRealEuclidean σ z).ofLp s : ℂ)) (L t)) =
        Sum.elim z fun i ↦ conj (z i) := by
      funext t
      cases t <;> simp [L, TauCeti.complexToRealEuclidean_apply, Complex.ext_iff]
    rw [← hQ_def, ← hLz]
    simp only [← coe_aeval_eq_eval]
    exact (comp_aeval_apply L (aeval _) q).symm
  refine ⟨_, _, totalDegree_sum_monomial_le Q (fun d ↦ (Q.coeff d).re) |>.trans hQ,
    totalDegree_sum_monomial_le Q (fun d ↦ (Q.coeff d).im) |>.trans hQ, fun z ↦ ?_⟩
  rw [heval, re_eval_ofReal, im_eval_ofReal]
  exact ⟨rfl, rfl⟩

/-- The real and imaginary parts of `P(z)`, for a complex polynomial `P` in `z : σ → ℂ`, are real
polynomials of total degree at most that of `P` in the real coordinates
`TauCeti.complexToRealEuclidean σ z` of `z`. -/
theorem exists_re_im_eval [Fintype σ] (P : MvPolynomial σ ℂ) :
    ∃ p₁ p₂ : MvPolynomial (σ ⊕ σ) ℝ,
      p₁.totalDegree ≤ P.totalDegree ∧ p₂.totalDegree ≤ P.totalDegree ∧
      ∀ z : σ → ℂ, (eval z P).re = eval (TauCeti.complexToRealEuclidean σ z).ofLp p₁ ∧
        (eval z P).im = eval (TauCeti.complexToRealEuclidean σ z).ofLp p₂ := by
  obtain ⟨p₁, p₂, h₁, h₂, h⟩ := exists_re_im_eval_sumElim_conj (rename Sum.inl P)
  refine ⟨p₁, p₂, h₁.trans (totalDegree_rename_le _ _), h₂.trans (totalDegree_rename_le _ _),
    fun z ↦ ?_⟩
  simpa [eval_rename, Function.comp_def] using h z

/-- The real and imaginary parts of `P(conj z)`, for a complex polynomial `P` in `z : σ → ℂ`,
are real polynomials of total degree at most that of `P` in the real coordinates
`TauCeti.complexToRealEuclidean σ z` of `z`. -/
theorem exists_re_im_eval_conj [Fintype σ] (P : MvPolynomial σ ℂ) :
    ∃ p₁ p₂ : MvPolynomial (σ ⊕ σ) ℝ,
      p₁.totalDegree ≤ P.totalDegree ∧ p₂.totalDegree ≤ P.totalDegree ∧
      ∀ z : σ → ℂ,
        (eval (fun i ↦ conj (z i)) P).re = eval (TauCeti.complexToRealEuclidean σ z).ofLp p₁ ∧
          (eval (fun i ↦ conj (z i)) P).im =
            eval (TauCeti.complexToRealEuclidean σ z).ofLp p₂ := by
  obtain ⟨p₁, p₂, h₁, h₂, h⟩ := exists_re_im_eval_sumElim_conj (rename Sum.inr P)
  refine ⟨p₁, p₂, h₁.trans (totalDegree_rename_le _ _), h₂.trans (totalDegree_rename_le _ _),
    fun z ↦ ?_⟩
  simpa [eval_rename, Function.comp_def] using h z

end MvPolynomial

end
