/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Algebra.MvPolynomial.Complex
import SymplecticGeometry.Algebra.MvPolynomial.Degrees

/-!
# Coefficientwise real and imaginary parts of complex polynomials

For a complex polynomial `P : MvPolynomial σ ℂ`, the real polynomials `MvPolynomial.rePart P` and
`MvPolynomial.imPart P` have as coefficients the real and imaginary parts of those of `P`. They
are Mathlib's `AddMonoidAlgebra.map` along `Complex.reAddGroupHom` and `Complex.imAddGroupHom`.

## Main results

* `MvPolynomial.coeff_rePart`, `MvPolynomial.coeff_imPart`: their coefficients.
* `MvPolynomial.rePart_add`, `MvPolynomial.imPart_add` and their `zero`, `neg`, `sub` and real
  `smul` forms: both maps are additive and `ℝ`-homogeneous.
* `MvPolynomial.rePart_map_ofReal`, `MvPolynomial.imPart_map_ofReal`: on a real polynomial viewed
  as a complex one, they give back the polynomial and `0`.
* `MvPolynomial.map_ofReal_rePart_add_C_I_mul`: `P = rePart P + i imPart P`.
* `MvPolynomial.eval_rePart`, `MvPolynomial.eval_imPart`: at a real point `x`, their values are
  the real and imaginary parts of `P(x)`. These restate Tau Ceti's `MvPolynomial.re_eval_ofReal`
  and `MvPolynomial.im_eval_ofReal`, through `MvPolynomial.rePart_eq_sum` and
  `MvPolynomial.imPart_eq_sum`, with the named polynomials.
* `MvPolynomial.totalDegree_rePart_le`, `MvPolynomial.totalDegree_imPart_le`: their total degree
  is at most that of `P`, by `MvPolynomial.totalDegree_addMonoidAlgebra_map_le`.
-/

public section

namespace MvPolynomial

variable {σ : Type*}

/-- The real polynomial whose coefficients are the real parts of the coefficients of the complex
polynomial `P`. -/
noncomputable def rePart (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  AddMonoidAlgebra.map Complex.reAddGroupHom P

/-- The real polynomial whose coefficients are the imaginary parts of the coefficients of the
complex polynomial `P`. -/
noncomputable def imPart (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  AddMonoidAlgebra.map Complex.imAddGroupHom P

theorem rePart_def (P : MvPolynomial σ ℂ) :
    rePart P = AddMonoidAlgebra.map Complex.reAddGroupHom P := (rfl)

theorem imPart_def (P : MvPolynomial σ ℂ) :
    imPart P = AddMonoidAlgebra.map Complex.imAddGroupHom P := (rfl)

@[simp]
theorem coeff_rePart (P : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (rePart P).coeff d = (P.coeff d).re := by
  simp [rePart_def, AddMonoidAlgebra.coeff_map]

@[simp]
theorem coeff_imPart (P : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (imPart P).coeff d = (P.coeff d).im := by
  simp [imPart_def, AddMonoidAlgebra.coeff_map]

@[simp]
theorem rePart_zero : rePart (0 : MvPolynomial σ ℂ) = 0 :=
  AddMonoidAlgebra.map_zero _

@[simp]
theorem imPart_zero : imPart (0 : MvPolynomial σ ℂ) = 0 :=
  AddMonoidAlgebra.map_zero _

@[simp]
theorem rePart_add (P Q : MvPolynomial σ ℂ) : rePart (P + Q) = rePart P + rePart Q :=
  AddMonoidAlgebra.map_add _ _ _

@[simp]
theorem imPart_add (P Q : MvPolynomial σ ℂ) : imPart (P + Q) = imPart P + imPart Q :=
  AddMonoidAlgebra.map_add _ _ _

@[simp]
theorem rePart_neg (P : MvPolynomial σ ℂ) : rePart (-P) = -rePart P := by
  ext; simp

@[simp]
theorem imPart_neg (P : MvPolynomial σ ℂ) : imPart (-P) = -imPart P := by
  ext; simp

@[simp]
theorem rePart_sub (P Q : MvPolynomial σ ℂ) : rePart (P - Q) = rePart P - rePart Q := by
  ext; simp

@[simp]
theorem imPart_sub (P Q : MvPolynomial σ ℂ) : imPart (P - Q) = imPart P - imPart Q := by
  ext; simp

@[simp]
theorem rePart_smul (r : ℝ) (P : MvPolynomial σ ℂ) : rePart (r • P) = r • rePart P := by
  ext; simp

@[simp]
theorem imPart_smul (r : ℝ) (P : MvPolynomial σ ℂ) : imPart (r • P) = r • imPart P := by
  ext; simp

/-- The real part of a real polynomial, viewed as a complex one, is the polynomial itself. -/
@[simp]
theorem rePart_map_ofReal (p : MvPolynomial σ ℝ) : rePart (map Complex.ofRealHom p) = p := by
  ext; simp [coeff_map]

/-- The imaginary part of a real polynomial, viewed as a complex one, is zero. -/
@[simp]
theorem imPart_map_ofReal (p : MvPolynomial σ ℝ) : imPart (map Complex.ofRealHom p) = 0 := by
  ext; simp [coeff_map]

/-- A complex polynomial is the sum of its real part and `i` times its imaginary part. -/
theorem map_ofReal_rePart_add_C_I_mul (P : MvPolynomial σ ℂ) :
    map Complex.ofRealHom (rePart P) + C Complex.I * map Complex.ofRealHom (imPart P) = P := by
  ext d; apply Complex.ext <;> simp [coeff_map, coeff_C_mul]

/-- `rePart P` as the sum of the monomials of `P` with their coefficients' real parts. -/
theorem rePart_eq_sum (P : MvPolynomial σ ℂ) :
    rePart P = ∑ d ∈ P.support, monomial d (P.coeff d).re := by
  classical
  ext d
  simp only [coeff_rePart, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h <;> simp_all

/-- `imPart P` as the sum of the monomials of `P` with their coefficients' imaginary parts. -/
theorem imPart_eq_sum (P : MvPolynomial σ ℂ) :
    imPart P = ∑ d ∈ P.support, monomial d (P.coeff d).im := by
  classical
  ext d
  simp only [coeff_imPart, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h <;> simp_all

/-- At a real point `x`, the value of `rePart P` is the real part of the value of `P`. -/
@[simp]
theorem eval_rePart (P : MvPolynomial σ ℂ) (x : σ → ℝ) :
    eval x (rePart P) = (eval (fun i ↦ (x i : ℂ)) P).re := by
  rw [rePart_eq_sum]
  exact (re_eval_ofReal P x).symm

/-- At a real point `x`, the value of `imPart P` is the imaginary part of the value of `P`. -/
@[simp]
theorem eval_imPart (P : MvPolynomial σ ℂ) (x : σ → ℝ) :
    eval x (imPart P) = (eval (fun i ↦ (x i : ℂ)) P).im := by
  rw [imPart_eq_sum]
  exact (im_eval_ofReal P x).symm

theorem totalDegree_rePart_le (P : MvPolynomial σ ℂ) : (rePart P).totalDegree ≤ P.totalDegree :=
  totalDegree_addMonoidAlgebra_map_le _ P

theorem totalDegree_imPart_le (P : MvPolynomial σ ℂ) : (imPart P).totalDegree ≤ P.totalDegree :=
  totalDegree_addMonoidAlgebra_map_le _ P

end MvPolynomial

end
