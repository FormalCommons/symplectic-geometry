/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Complex.Basic
import TauCeti.Algebra.MvPolynomial.Complex
import SymplecticGeometry.Algebra.MvPolynomial.Degrees

/-!
# Coefficientwise real and imaginary parts of complex polynomials

For a complex polynomial `P : MvPolynomial σ ℂ`, the real polynomials `MvPolynomial.rePart P` and
`MvPolynomial.imPart P` have as coefficients the real and imaginary parts of those of `P`.

## Main results

* `MvPolynomial.coeff_rePart`, `MvPolynomial.coeff_imPart`: their coefficients.
* `MvPolynomial.eval_rePart`, `MvPolynomial.eval_imPart`: at a real point `x`, their values are
  the real and imaginary parts of `P(x)`. These restate Tau Ceti's `MvPolynomial.re_eval_ofReal`
  and `MvPolynomial.im_eval_ofReal` with the named polynomials.
* `MvPolynomial.totalDegree_rePart_le`, `MvPolynomial.totalDegree_imPart_le`: their total degree
  is at most that of `P`.
-/

public section

namespace MvPolynomial

variable {σ : Type*}

/-- The real polynomial whose coefficients are the real parts of the coefficients of the complex
polynomial `P`. -/
noncomputable def rePart (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ P.support, monomial d (P.coeff d).re

/-- The real polynomial whose coefficients are the imaginary parts of the coefficients of the
complex polynomial `P`. -/
noncomputable def imPart (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ P.support, monomial d (P.coeff d).im

theorem rePart_def (P : MvPolynomial σ ℂ) :
    rePart P = ∑ d ∈ P.support, monomial d (P.coeff d).re := (rfl)

theorem imPart_def (P : MvPolynomial σ ℂ) :
    imPart P = ∑ d ∈ P.support, monomial d (P.coeff d).im := (rfl)

@[simp]
theorem coeff_rePart (P : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (rePart P).coeff d = (P.coeff d).re := by
  classical
  rw [rePart_def, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

@[simp]
theorem coeff_imPart (P : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (imPart P).coeff d = (P.coeff d).im := by
  classical
  rw [imPart_def, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

/-- At a real point `x`, the value of `rePart P` is the real part of the value of `P`. -/
@[simp]
theorem eval_rePart (P : MvPolynomial σ ℂ) (x : σ → ℝ) :
    eval x (rePart P) = (eval (fun i ↦ (x i : ℂ)) P).re :=
  (re_eval_ofReal P x).symm

/-- At a real point `x`, the value of `imPart P` is the imaginary part of the value of `P`. -/
@[simp]
theorem eval_imPart (P : MvPolynomial σ ℂ) (x : σ → ℝ) :
    eval x (imPart P) = (eval (fun i ↦ (x i : ℂ)) P).im :=
  (im_eval_ofReal P x).symm

theorem totalDegree_rePart_le (P : MvPolynomial σ ℂ) : (rePart P).totalDegree ≤ P.totalDegree :=
  totalDegree_sum_monomial_le P _

theorem totalDegree_imPart_le (P : MvPolynomial σ ℂ) : (imPart P).totalDegree ≤ P.totalDegree :=
  totalDegree_sum_monomial_le P _

end MvPolynomial

end
