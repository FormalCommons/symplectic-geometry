/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.MvPolynomial.PolynomialSpace

/-!
# The norm of the gradient of a real polynomial function

For a real polynomial `P` in the variables `ι`, read as a function on `EuclideanSpace ℝ ι`, the
norm of the gradient at `x` is the square root of the sum of the squares of the formal partial
derivatives of `P` evaluated at `x` (`MvPolynomial.norm_gradient_eval`). It follows from Tau
Ceti's `MvPolynomial.gradient_polynomialEvalₗ`, which expands the gradient in the standard basis.
-/

public section

namespace MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- The norm of the gradient of a real polynomial function on Euclidean space is the square root
of the sum of the squares of its formal partial derivatives, evaluated at the point. -/
theorem norm_gradient_eval (P : MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖gradient (fun y : EuclideanSpace ℝ ι ↦ eval y P) x‖ = √(∑ i, eval x (pderiv i P) ^ 2) := by
  classical
  have h : (fun y : EuclideanSpace ℝ ι ↦ eval y P) = TauCeti.polynomialEvalₗ ι P := by
    ext y; exact (TauCeti.polynomialEvalₗ_apply ι P y).symm
  rw [h, gradient_polynomialEvalₗ, EuclideanSpace.norm_eq]
  simp [Pi.single_apply]

end MvPolynomial

end
