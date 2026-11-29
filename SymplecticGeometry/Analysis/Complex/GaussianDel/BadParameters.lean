/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.GaussianDel.Basic
public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import SymplecticGeometry.Analysis.InnerProductSpace.LinearMap
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import SymplecticGeometry.LinearAlgebra.Matrix.Cramer
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The equations of bad parameters

For `w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)`, with linear coefficients `b = w ∘ .inl` and holomorphic
Hessian `A = quadraticPerturbationMatrix w`, this file writes out the map
`W_w = gaussianDel c (quadraticPerturbation w)` and its real derivative, whose values at a point
`z` are the two sides of the equations that make a parameter `w` bad at `z` in the local step of
Giroux's Lemma 14 [Giroux2017, Section B]. Both are complex linear in `w`. In `b`, the value
`W_w z` is the rank-one update `1 - c • rankOne ℂ z̄ z̄` of the identity applied to `b`, plus
terms in `A`, where `z̄` is the vector of the conjugates of the coordinates of `z`.

Since `⟪z̄, z̄⟫ = ‖z‖ ^ 2`, the Sherman–Morrison lemmas of
`SymplecticGeometry/Analysis/InnerProductSpace/LinearMap.lean` show that this update is
invertible when `c ‖z‖ ^ 2 ≠ 1`, with the inverse `1 + (c / (1 - c ‖z‖ ^ 2)) • rankOne ℂ z̄ z̄`,
which stretches vectors by at most `1 + |c| ‖z‖ ^ 2 / |1 - c ‖z‖ ^ 2|`, and by at most `2` when
`|c| ‖z‖ ^ 2 ≤ 1 / 2`. So the first equation determines `b` from `A`.

The second equation is about the derivative of `W_w` at `z` in a direction `u` normalized by
`u k = 1`, with its antilinear part multiplied by a scalar `μ` (`badParameterDeriv`): for
`v = λ • u` and `μ = conj λ / λ`, the derivative `DW_w(z) v` is `λ` times it. Once the first
equation holds, it is affine in the `k`-th column `xⱼ = w (.inr s(k, j))` of the Hessian: it is
`M x` plus a term that depends on the target `p` of the first equation, on `z`, `u`, `μ`, and on
the entries of `A` outside its `k`-th row and column. The matrix `M = badParameterMatrix c z u μ k`
is the identity plus a matrix of rank at most two, so `Matrix.det_one_add_mul_comm` reduces its
determinant to that of a `2 × 2` matrix, which is `2` at `z = 0`. When
`4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, `‖uⱼ‖ ≤ 1` and `‖μ‖ ≤ 1`, the determinant has modulus at
least `1` and the entries of `M` are at most `3`, so Cramer's rule solves `M x = y` with
`‖x‖ ≤ n! 3 ^ n ‖y‖`, `n = card σ`.

Together, the two steps give a right inverse (`badParameterSolution`): given `w` and targets
`p`, `q`, it replaces the `k`-th column of the Hessian by the solution of Cramer's rule and then
the linear coefficients by the inverse of the rank-one update, so that both equations hold. The
new coordinates are rational in `z`, `u`, `μ`, `p`, `q` and the coordinates of `w` that are kept.
The equations are complex linear in `w`, and their solution among the parameters that agree
with `w` outside the changed coordinates is unique, so the change from `w` is the solution from
`0` with the defects of `w` as targets, which is bounded by a constant depending on `card σ`
times these defects.

## Main results

* `SymplecticGeometry.gaussianDel_quadraticPerturbation_apply`:
  `W_w z i = bᵢ + ∑ⱼ Aᵢⱼ zⱼ - c z̄ᵢ Q_w(z)`, with `Q_w = quadraticPerturbation w`.
* `SymplecticGeometry.gaussianDel_quadraticPerturbation_apply_eq_rankOne`: the same with the
  terms in `b` collected as `(1 - c • rankOne ℂ z̄ z̄) b`.
* `SymplecticGeometry.one_sub_smul_rankOne_conj_mul_one_add_smul_rankOne_conj_div` and
  `SymplecticGeometry.one_add_smul_rankOne_conj_div_mul_one_sub_smul_rankOne_conj`: for
  `c ‖z‖ ^ 2 ≠ 1`, the inverse of `1 - c • rankOne ℂ z̄ z̄` is
  `1 + (c / (1 - c ‖z‖ ^ 2)) • rankOne ℂ z̄ z̄`.
* `SymplecticGeometry.norm_one_add_smul_rankOne_conj_div_apply_le` and
  `SymplecticGeometry.norm_one_add_smul_rankOne_conj_div_apply_le_two_mul`: the bounds on this
  inverse.
* `SymplecticGeometry.fderiv_gaussianDel_quadraticPerturbation_apply` and
  `SymplecticGeometry.fderiv_gaussianDel_quadraticPerturbation_apply_eq_add`: the real
  derivative `DW_w(z) v`, and its splitting into a part that is complex linear in `v` and the
  antilinear part `-c v̄ᵢ Q_w(z)`.
* `SymplecticGeometry.gaussianDel_quadraticPerturbation_add`, `…_smul`,
  `SymplecticGeometry.fderiv_gaussianDel_quadraticPerturbation_add`, `…_smul`: both are complex
  linear in `w`.
* `SymplecticGeometry.badParameterDeriv_add`, `SymplecticGeometry.badParameterDeriv_smul`: the left
  side of the second equation is complex linear in `w`.
* `SymplecticGeometry.fderiv_gaussianDel_quadraticPerturbation_apply_smul`: `DW_w(z) (λ • u)` is
  `λ` times `badParameterDeriv c (conj λ / λ) w z u`.
* `SymplecticGeometry.quadraticPerturbation_mul_one_sub_eq_of_gaussianDel_eq`: the first
  equation determines `Q_w(z) (1 - c ‖z‖ ^ 2)` from its target and `A`.
* `SymplecticGeometry.badParameterDeriv_eq_badParameterMatrix_mulVec_add`: once the first
  equation holds, the second is `M x + badParameterConst c z u μ p B`.
* `SymplecticGeometry.det_badParameterMatrix`, `SymplecticGeometry.det_badParameterMatrix_zero`:
  the determinant of `M` in closed form, and its value `2` at `z = 0`.
* `SymplecticGeometry.one_le_norm_det_badParameterMatrix`,
  `SymplecticGeometry.exists_pos_one_le_norm_det_badParameterMatrix`: the lower bound `1` on
  `‖det M‖` near `z = 0`, uniformly in `u` and `μ`.
* `SymplecticGeometry.badParameterMatrix_mulVec_inv_det_smul_cramer`: the solution
  `(det M)⁻¹ • cramer M y` of `M x = y`, and its bound.
* `SymplecticGeometry.badParameterSolution`, with `badParameterSolution_apply_inl`,
  `badParameterSolution_apply_inr_mk_left`, `badParameterSolution_apply_inr_of_notMem`: the
  explicit parameter that solves both equations by changing the linear coefficients and the
  `k`-th column of the Hessian.
* `SymplecticGeometry.gaussianDel_badParameterSolution`,
  `SymplecticGeometry.badParameterDeriv_badParameterSolution`: it solves them.
* `SymplecticGeometry.eq_badParameterSolution`: it is the only parameter that does so and agrees
  with `w` outside these coordinates.
  These, and `SymplecticGeometry.badParameterSolution_eq_add`, need only `c ‖z‖ ^ 2 ≠ 1`,
  `det M ≠ 0` and `u k = 1`.
* `SymplecticGeometry.norm_badParameterColumn_zero_le`,
  `SymplecticGeometry.norm_quadraticPerturbationMatrix_badParameterSolution_zero_apply_le`,
  `SymplecticGeometry.norm_toLp_badParameterSolution_zero_inl_le`,
  `SymplecticGeometry.norm_badParameterSolution_zero_le`: the bounds on the solution from `0`.
* `SymplecticGeometry.norm_badParameterSolution_sub_le`,
  `SymplecticGeometry.exists_forall_exists_gaussianDel_eq_badParameterDeriv_eq`: its distance to
  `w` is at most a constant depending on `card σ` times the defects of `w`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open ComplexConjugate

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### The value of `gaussianDel` of a quadratic perturbation -/

/-- The value of `W_w = gaussianDel c (quadraticPerturbation w)`:
`W_w z i = w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ - c z̄ᵢ Q_w(z)`, with `A = quadraticPerturbationMatrix w` and
`Q_w = quadraticPerturbation w`. -/
theorem gaussianDel_quadraticPerturbation_apply (c : ℝ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z : EuclideanSpace ℂ σ) (i : σ) :
    gaussianDel c (quadraticPerturbation w) z i =
      w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j -
        c * conj (z i) * quadraticPerturbation w z := by
  rw [gaussianDel_apply, wirtingerDeriv_quadraticPerturbation_apply_single]

/-- The value of `W_w = gaussianDel c (quadraticPerturbation w)` with the terms in the linear
coefficients `b = w ∘ .inl` collected: `W_w z i` is the `i`-th coordinate of
`(1 - c • rankOne ℂ z̄ z̄) b`, where `z̄` has the coordinates `conj (z j)`, plus
`∑ⱼ Aᵢⱼ zⱼ - c z̄ᵢ ½ ∑ⱼₖ Aⱼₖ zⱼ zₖ`, with `A = quadraticPerturbationMatrix w`. -/
theorem gaussianDel_quadraticPerturbation_apply_eq_rankOne (c : ℝ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) (i : σ) :
    gaussianDel c (quadraticPerturbation w) z i =
      (1 - (c : ℂ) • InnerProductSpace.rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j))
          (WithLp.toLp 2 fun j ↦ conj (z j))) (WithLp.toLp 2 fun j ↦ w (.inl j)) i +
        (∑ j, quadraticPerturbationMatrix w i j * z j - c * conj (z i) *
          (2⁻¹ * ∑ j, ∑ k, quadraticPerturbationMatrix w j k * z j * z k)) := by
  rw [gaussianDel_quadraticPerturbation_apply,
    quadraticPerturbation_apply_eq_sum_quadraticPerturbationMatrix]
  simp only [sub_apply, one_apply_eq_self,
    smul_apply, InnerProductSpace.rankOne_apply, PiLp.inner_apply,
    RCLike.inner_apply, Complex.conj_conj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### The inverse for the linear coefficients -/

section Inverse

open InnerProductSpace

omit [DecidableEq σ]

variable {c : ℝ} {z : EuclideanSpace ℂ σ}

/-- The inner product of `z̄ = (conj (z j))ⱼ` with itself, as a complex number, is `‖z‖ ^ 2`. -/
private theorem inner_toLp_conj_self (z : EuclideanSpace ℂ σ) :
    inner ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
      (WithLp.toLp 2 fun j ↦ conj (z j)) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp

/-- The coefficient `c / (1 - c ‖z‖ ^ 2)` of the inverse, written as in the general
Sherman–Morrison lemmas. -/
private theorem ofReal_div_one_sub_mul_norm_sq (c : ℝ) (z : EuclideanSpace ℂ σ) :
    ((c / (1 - c * ‖z‖ ^ 2) : ℝ) : ℂ) = (c : ℂ) / (1 - (c : ℂ) *
      inner ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
        (WithLp.toLp 2 fun j ↦ conj (z j))) := by
  rw [inner_toLp_conj_self]
  norm_cast

/-- The hypothesis `c ‖z‖ ^ 2 ≠ 1`, written as in the general Sherman–Morrison lemmas. -/
private theorem ofReal_mul_inner_toLp_conj_self_ne_one (h : c * ‖z‖ ^ 2 ≠ 1) :
    (c : ℂ) * inner ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
      (WithLp.toLp 2 fun j ↦ conj (z j)) ≠ 1 := by
  rw [inner_toLp_conj_self]
  exact_mod_cast h

/-- For real `c` with `c ‖z‖ ^ 2 ≠ 1`, `1 + (c / (1 - c ‖z‖ ^ 2)) • rankOne ℂ z̄ z̄` is a right
inverse of `1 - c • rankOne ℂ z̄ z̄`, where `z̄` has the coordinates `conj (z j)`. -/
theorem one_sub_smul_rankOne_conj_mul_one_add_smul_rankOne_conj_div (h : c * ‖z‖ ^ 2 ≠ 1) :
    (1 - (c : ℂ) • rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
        (WithLp.toLp 2 fun j ↦ conj (z j))) *
      (1 + ((c / (1 - c * ‖z‖ ^ 2) : ℝ) : ℂ) •
        rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
          (WithLp.toLp 2 fun j ↦ conj (z j))) = 1 := by
  rw [ofReal_div_one_sub_mul_norm_sq]
  exact one_sub_smul_rankOne_mul_one_add_smul_rankOne_div
    (ofReal_mul_inner_toLp_conj_self_ne_one h)

/-- For real `c` with `c ‖z‖ ^ 2 ≠ 1`, `1 + (c / (1 - c ‖z‖ ^ 2)) • rankOne ℂ z̄ z̄` is a left
inverse of `1 - c • rankOne ℂ z̄ z̄`, where `z̄` has the coordinates `conj (z j)`. -/
theorem one_add_smul_rankOne_conj_div_mul_one_sub_smul_rankOne_conj (h : c * ‖z‖ ^ 2 ≠ 1) :
    (1 + ((c / (1 - c * ‖z‖ ^ 2) : ℝ) : ℂ) •
        rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
          (WithLp.toLp 2 fun j ↦ conj (z j))) *
      (1 - (c : ℂ) • rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
        (WithLp.toLp 2 fun j ↦ conj (z j))) = 1 := by
  rw [ofReal_div_one_sub_mul_norm_sq]
  exact one_add_smul_rankOne_div_mul_one_sub_smul_rankOne
    (ofReal_mul_inner_toLp_conj_self_ne_one h)

/-- For real `c`, the map `1 + (c / (1 - c ‖z‖ ^ 2)) • rankOne ℂ z̄ z̄`, where `z̄` has the
coordinates `conj (z j)`, multiplies norms by at most `1 + |c| ‖z‖ ^ 2 / |1 - c ‖z‖ ^ 2|`. -/
theorem norm_one_add_smul_rankOne_conj_div_apply_le (c : ℝ) (z y : EuclideanSpace ℂ σ) :
    ‖(1 + ((c / (1 - c * ‖z‖ ^ 2) : ℝ) : ℂ) •
        rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
          (WithLp.toLp 2 fun j ↦ conj (z j))) y‖ ≤
      (1 + |c| * ‖z‖ ^ 2 / |1 - c * ‖z‖ ^ 2|) * ‖y‖ := by
  refine (norm_one_add_smul_rankOne_apply_le _ _ _ y).trans_eq ?_
  rw [PiLp.norm_toLp_conj, Complex.norm_real, Real.norm_eq_abs, abs_div, sq]
  ring

/-- For real `c` with `|c| ‖z‖ ^ 2 ≤ 1 / 2`, the inverse
`1 + (c / (1 - c ‖z‖ ^ 2)) • rankOne ℂ z̄ z̄` of `1 - c • rankOne ℂ z̄ z̄`, where `z̄` has the
coordinates `conj (z j)`, multiplies norms by at most `2`. -/
theorem norm_one_add_smul_rankOne_conj_div_apply_le_two_mul (h : |c| * ‖z‖ ^ 2 ≤ 1 / 2)
    (y : EuclideanSpace ℂ σ) :
    ‖(1 + ((c / (1 - c * ‖z‖ ^ 2) : ℝ) : ℂ) •
        rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
          (WithLp.toLp 2 fun j ↦ conj (z j))) y‖ ≤ 2 * ‖y‖ := by
  rw [ofReal_div_one_sub_mul_norm_sq]
  refine norm_one_add_smul_rankOne_div_apply_le_two_mul ?_ y
  rwa [PiLp.norm_toLp_conj, Complex.norm_real, Real.norm_eq_abs, ← sq]

end Inverse

/-! ### The real derivative of `gaussianDel` of a quadratic perturbation -/

/-- The real derivative of `W_w = gaussianDel c (quadraticPerturbation w)`:
`DW_w(z) v i = ∑ⱼ Aᵢⱼ vⱼ - c (v̄ᵢ Q_w(z) + z̄ᵢ ∑ⱼ (w (.inl j) + ∑ₗ Aⱼₗ zₗ) vⱼ)`, with
`A = quadraticPerturbationMatrix w` and `Q_w = quadraticPerturbation w`. -/
theorem fderiv_gaussianDel_quadraticPerturbation_apply (c : ℝ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z v : EuclideanSpace ℂ σ) (i : σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z v i =
      ∑ j, quadraticPerturbationMatrix w i j * v j -
        c * (conj (v i) * quadraticPerturbation w z + conj (z i) *
          ∑ j, (w (.inl j) + ∑ l, quadraticPerturbationMatrix w j l * z l) * v j) := by
  rw [fderiv_gaussianDel_apply c
    ((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt,
    wirtingerDeriv_quadraticPerturbation_apply_single_eq,
    ((hasFDerivAt_quadraticPerturbation w z).restrictScalars ℝ).fderiv]
  have hL : HasFDerivAt (fun y : EuclideanSpace ℂ σ ↦
      w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * y j)
      ((∑ j, quadraticPerturbationMatrix w i j • EuclideanSpace.proj j :
        EuclideanSpace ℂ σ →L[ℂ] ℂ).restrictScalars ℝ) z :=
    ((HasFDerivAt.fun_sum fun j _ ↦
      (PiLp.hasFDerivAt_apply 2 z j).const_mul _).const_add _).restrictScalars ℝ
  rw [hL.fderiv]
  simp [smul_eq_mul]

/-- The real derivative of `W_w = gaussianDel c (quadraticPerturbation w)`, split into the part
`∑ⱼ Aᵢⱼ vⱼ - c z̄ᵢ ∑ⱼ (w (.inl j) + ∑ₗ Aⱼₗ zₗ) vⱼ`, which is complex linear in `v`, and the
antilinear part `-c v̄ᵢ Q_w(z)`. -/
theorem fderiv_gaussianDel_quadraticPerturbation_apply_eq_add (c : ℝ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z v : EuclideanSpace ℂ σ) (i : σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z v i =
      (∑ j, quadraticPerturbationMatrix w i j * v j - c * conj (z i) *
          ∑ j, (w (.inl j) + ∑ l, quadraticPerturbationMatrix w j l * z l) * v j) +
        -(c * conj (v i) * quadraticPerturbation w z) := by
  rw [fderiv_gaussianDel_quadraticPerturbation_apply]
  ring

/-! ### Linearity in the parameter -/

/-- The map `w ↦ gaussianDel c (quadraticPerturbation w)` is additive. -/
theorem gaussianDel_quadraticPerturbation_add (c : ℝ) (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    gaussianDel c (quadraticPerturbation (w + w')) =
      gaussianDel c (quadraticPerturbation w) + gaussianDel c (quadraticPerturbation w') := by
  funext z
  rw [quadraticPerturbation_add, Pi.add_apply,
    gaussianDel_add c ((differentiable_quadraticPerturbation w z).restrictScalars ℝ)
      ((differentiable_quadraticPerturbation w' z).restrictScalars ℝ)]

/-- The map `w ↦ gaussianDel c (quadraticPerturbation w)` commutes with multiplication by a
complex scalar. -/
theorem gaussianDel_quadraticPerturbation_smul (c : ℝ) (a : ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    gaussianDel c (quadraticPerturbation (a • w)) =
      a • gaussianDel c (quadraticPerturbation w) := by
  funext z
  rw [quadraticPerturbation_smul, Pi.smul_apply, gaussianDel_smul]

/-- `gaussianDel c (quadraticPerturbation w)` is real differentiable. -/
theorem differentiable_gaussianDel_quadraticPerturbation (c : ℝ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    Differentiable ℝ (gaussianDel c (quadraticPerturbation w)) := fun _ ↦
  (contDiffAt_gaussianDel c (n := 1)
    ((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt)
    |>.differentiableAt one_ne_zero

/-- The real derivative of `gaussianDel c (quadraticPerturbation w)` at `z` is additive in `w`. -/
theorem fderiv_gaussianDel_quadraticPerturbation_add (c : ℝ)
    (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation (w + w'))) z =
      fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z +
        fderiv ℝ (gaussianDel c (quadraticPerturbation w')) z := by
  rw [gaussianDel_quadraticPerturbation_add,
    fderiv_add (differentiable_gaussianDel_quadraticPerturbation c w z)
      (differentiable_gaussianDel_quadraticPerturbation c w' z)]

/-- The real derivative of `gaussianDel c (quadraticPerturbation w)` at `z` commutes with
multiplication of `w` by a complex scalar. -/
theorem fderiv_gaussianDel_quadraticPerturbation_smul (c : ℝ) (a : ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation (a • w))) z =
      a • fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z := by
  rw [gaussianDel_quadraticPerturbation_smul,
    fderiv_const_smul (differentiable_gaussianDel_quadraticPerturbation c w z)]

/-! ### The second equation solved for a column of the Hessian -/

section Column

open Matrix

variable {c : ℝ} {z u : EuclideanSpace ℂ σ} {μ : ℂ} {k : σ}

/-- The vector `γ` with `γᵢ = c² z̄ᵢ ⟪z, u⟫ + μ c ūᵢ`, where `⟪z, u⟫ = ∑ₗ z̄ₗ uₗ`. Once the first
equation of bad parameters is solved for the linear coefficients, the value `Q_w(z)` of the
quadratic perturbation enters the second equation, in the direction `u` and with its antilinear
part multiplied by `μ`, through the term `-γᵢ Q_w(z)`. -/
noncomputable def badParameterVector (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ) : σ → ℂ :=
  fun i ↦ c ^ 2 * conj (z i) * ∑ l, conj (z l) * u l + μ * c * conj (u i)

omit [DecidableEq σ] in
theorem badParameterVector_apply (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ) (i : σ) :
    badParameterVector c z u μ i =
      c ^ 2 * conj (z i) * ∑ l, conj (z l) * u l + μ * c * conj (u i) := (rfl)

/-- The matrix of the second equation of bad parameters in the unknowns
`xⱼ = w (.inr s(k, j))`, the coordinates of `w` in the `k`-th column of its holomorphic Hessian:
`Mᵢⱼ = δᵢⱼ + δᵢₖ uⱼ + γᵢ zₖ zⱼ / (1 - c ‖z‖ ^ 2)`, with `γ = badParameterVector c z u μ`. -/
noncomputable def badParameterMatrix (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ) (k : σ) :
    Matrix σ σ ℂ :=
  of fun i j ↦ (if i = j then 1 else 0) + (if i = k then u j else 0) +
    badParameterVector c z u μ i * z k * z j / (1 - c * ‖z‖ ^ 2)

theorem badParameterMatrix_apply (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ) (k i j : σ) :
    badParameterMatrix c z u μ k i j = (if i = j then 1 else 0) + (if i = k then u j else 0) +
      badParameterVector c z u μ i * z k * z j / (1 - c * ‖z‖ ^ 2) := (rfl)

omit [Fintype σ] in
/-- The holomorphic Hessian `quadraticPerturbationMatrix w` with its `k`-th row and column
replaced by zero. -/
noncomputable def quadraticPerturbationMatrixErase (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (k : σ) :
    Matrix σ σ ℂ :=
  of fun i j ↦ if i = k ∨ j = k then 0 else quadraticPerturbationMatrix w i j

omit [Fintype σ] in
theorem quadraticPerturbationMatrixErase_apply (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (k i j : σ) :
    quadraticPerturbationMatrixErase w k i j =
      if i = k ∨ j = k then 0 else quadraticPerturbationMatrix w i j := (rfl)

omit [Fintype σ] in
@[simp]
theorem quadraticPerturbationMatrixErase_zero (k : σ) :
    quadraticPerturbationMatrixErase (0 : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) k = 0 := by
  ext i j
  simp [quadraticPerturbationMatrixErase_apply]

omit [Fintype σ] in
/-- The holomorphic Hessian with its `k`-th row and column replaced by zero depends only on the
coordinates `w (.inr e)` with `k ∉ e`. -/
theorem quadraticPerturbationMatrixErase_congr {v w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)}
    (h : ∀ e, k ∉ e → v (.inr e) = w (.inr e)) :
    quadraticPerturbationMatrixErase v k = quadraticPerturbationMatrixErase w k := by
  ext i j
  rw [quadraticPerturbationMatrixErase_apply, quadraticPerturbationMatrixErase_apply]
  split_ifs with hij
  · rfl
  · push Not at hij
    rw [quadraticPerturbationMatrix_apply, quadraticPerturbationMatrix_apply,
      h _ (by simp [Sym2.mem_iff, Ne.symm hij.1, Ne.symm hij.2])]

/-- The constant term of the second equation of bad parameters, for the target `p` of the first
equation and a matrix `B`, which `badParameterDeriv_eq_badParameterMatrix_mulVec_add` takes to
be `quadraticPerturbationMatrixErase w k`, the holomorphic Hessian with its `k`-th row and column
replaced by zero:
`∑ⱼ Bᵢⱼ uⱼ - c z̄ᵢ ∑ⱼ pⱼ uⱼ - γᵢ (∑ⱼ pⱼ zⱼ - ½ ∑ⱼₗ Bⱼₗ zⱼ zₗ) / (1 - c ‖z‖ ^ 2)`, with
`γ = badParameterVector c z u μ`. -/
noncomputable def badParameterConst (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ)
    (p : EuclideanSpace ℂ σ) (B : Matrix σ σ ℂ) : σ → ℂ :=
  fun i ↦ ∑ j, B i j * u j - c * conj (z i) * ∑ j, p j * u j -
    badParameterVector c z u μ i * (∑ j, p j * z j - 2⁻¹ * ∑ j, ∑ l, B j l * z j * z l) /
      (1 - c * ‖z‖ ^ 2)

omit [DecidableEq σ] in
theorem badParameterConst_apply (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ)
    (p : EuclideanSpace ℂ σ) (B : Matrix σ σ ℂ) (i : σ) :
    badParameterConst c z u μ p B i = ∑ j, B i j * u j - c * conj (z i) * ∑ j, p j * u j -
      badParameterVector c z u μ i * (∑ j, p j * z j - 2⁻¹ * ∑ j, ∑ l, B j l * z j * z l) /
        (1 - c * ‖z‖ ^ 2) := (rfl)

/-- If `W_w z = p` for `W_w = gaussianDel c (quadraticPerturbation w)`, then
`Q_w(z) (1 - c ‖z‖ ^ 2) = ∑ⱼ pⱼ zⱼ - ½ ∑ⱼₗ Aⱼₗ zⱼ zₗ`, with `Q_w = quadraticPerturbation w` and
`A = quadraticPerturbationMatrix w`. -/
theorem quadraticPerturbation_mul_one_sub_eq_of_gaussianDel_eq
    {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)} {p : EuclideanSpace ℂ σ}
    (hw : gaussianDel c (quadraticPerturbation w) z = p) :
    quadraticPerturbation w z * (1 - c * ‖z‖ ^ 2) = ∑ j, p j * z j -
      2⁻¹ * ∑ j, ∑ l, quadraticPerturbationMatrix w j l * z j * z l := by
  have hp : ∑ j, p j * z j = ∑ j, w (.inl j) * z j +
      ∑ j, ∑ l, quadraticPerturbationMatrix w j l * z j * z l -
        c * quadraticPerturbation w z * ∑ j, conj (z j) * z j := by
    simp only [← hw, gaussianDel_quadraticPerturbation_apply, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · congr 1
      refine Fintype.sum_congr _ _ fun j ↦ Fintype.sum_congr _ _ fun l ↦ ?_
      ring
    · refine Fintype.sum_congr _ _ fun j ↦ ?_
      ring
  have hn : ∑ j, conj (z j) * z j = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.conj_mul', EuclideanSpace.norm_sq_eq]
  rw [hp, hn, quadraticPerturbation_apply_eq_sum_quadraticPerturbationMatrix]
  push_cast
  ring

/-- The left side of the second equation of bad parameters: the derivative of
`W_w = gaussianDel c (quadraticPerturbation w)` at `z` in the direction `u`, with its antilinear
part multiplied by `μ`, that is
`∑ⱼ Aᵢⱼ uⱼ - c z̄ᵢ ∑ⱼ (w (.inl j) + ∑ₗ Aⱼₗ zₗ) uⱼ - μ c ūᵢ Q_w(z)`, with
`A = quadraticPerturbationMatrix w` and `Q_w = quadraticPerturbation w`. For `v = λ • u` with
`λ ≠ 0` and `μ = conj λ / λ`, the derivative `DW_w(z) v` is `λ` times it. -/
noncomputable def badParameterDeriv (c : ℝ) (μ : ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z u : EuclideanSpace ℂ σ) : σ → ℂ :=
  fun i ↦ (∑ j, quadraticPerturbationMatrix w i j * u j - c * conj (z i) *
      ∑ j, (w (.inl j) + ∑ l, quadraticPerturbationMatrix w j l * z l) * u j) +
    μ * -(c * conj (u i) * quadraticPerturbation w z)

theorem badParameterDeriv_apply (c : ℝ) (μ : ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z u : EuclideanSpace ℂ σ) (i : σ) :
    badParameterDeriv c μ w z u i = (∑ j, quadraticPerturbationMatrix w i j * u j -
      c * conj (z i) * ∑ j, (w (.inl j) + ∑ l, quadraticPerturbationMatrix w j l * z l) * u j) +
        μ * -(c * conj (u i) * quadraticPerturbation w z) := (rfl)

/-- For `l ≠ 0`, the real derivative of `W_w = gaussianDel c (quadraticPerturbation w)` at `z`
in the direction `l • u` is `l` times `badParameterDeriv c (conj l / l) w z u`. -/
theorem fderiv_gaussianDel_quadraticPerturbation_apply_smul {l : ℂ} (hl : l ≠ 0)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z u : EuclideanSpace ℂ σ) (i : σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z (l • u) i =
      l * badParameterDeriv c (conj l / l) w z u i := by
  rw [fderiv_gaussianDel_quadraticPerturbation_apply_eq_add, badParameterDeriv_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
  have h₁ : ∑ j, quadraticPerturbationMatrix w i j * (l * u j) =
      l * ∑ j, quadraticPerturbationMatrix w i j * u j := by
    rw [Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun j ↦ by ring
  have h₂ : ∑ j, (w (.inl j) + ∑ m, quadraticPerturbationMatrix w j m * z m) * (l * u j) =
      l * ∑ j, (w (.inl j) + ∑ m, quadraticPerturbationMatrix w j m * z m) * u j := by
    rw [Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun j ↦ by ring
  rw [h₁, h₂]
  field_simp

/-- Once the first equation `W_w z = p` holds, the left side of the second equation of bad
parameters is `∑ⱼ Aᵢⱼ uⱼ - c z̄ᵢ ∑ⱼ pⱼ uⱼ - γᵢ Q_w(z)`, with `A = quadraticPerturbationMatrix w`,
`Q_w = quadraticPerturbation w` and `γ = badParameterVector c z u μ`. -/
theorem badParameterDeriv_eq_of_gaussianDel_eq {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)}
    {p : EuclideanSpace ℂ σ} (hw : gaussianDel c (quadraticPerturbation w) z = p)
    (i : σ) :
    badParameterDeriv c μ w z u i =
      ∑ j, quadraticPerturbationMatrix w i j * u j - c * conj (z i) * ∑ j, p j * u j -
        badParameterVector c z u μ i * quadraticPerturbation w z := by
  rw [badParameterDeriv_apply]
  have hb (j : σ) : w (.inl j) + ∑ l, quadraticPerturbationMatrix w j l * z l =
      p j + c * conj (z j) * quadraticPerturbation w z := by
    rw [← hw, gaussianDel_quadraticPerturbation_apply]
    ring
  simp only [hb, add_mul, Finset.sum_add_distrib, badParameterVector_apply]
  have : ∑ j, c * conj (z j) * quadraticPerturbation w z * u j =
      c * quadraticPerturbation w z * ∑ j, conj (z j) * u j := by
    rw [Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun j ↦ by ring
  rw [this]
  ring


/-- **The second equation of bad parameters is affine in a column of the Hessian.** If
`c ‖z‖ ^ 2 ≠ 1`, `u k = 1` and the first equation `W_w z = p` holds, then the left side of the
second equation is `M x + badParameterConst c z u μ p B`, where `M = badParameterMatrix c z u μ k`,
`xⱼ = w (.inr s(k, j))` are the coordinates of `w` in the `k`-th column of its holomorphic Hessian
`A`, and `B = quadraticPerturbationMatrixErase w k` is `A` with its `k`-th row and column replaced
by zero. -/
theorem badParameterDeriv_eq_badParameterMatrix_mulVec_add (hz : c * ‖z‖ ^ 2 ≠ 1)
    (hu : u k = 1) {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)} {p : EuclideanSpace ℂ σ}
    (hw : gaussianDel c (quadraticPerturbation w) z = p) (i : σ) :
    badParameterDeriv c μ w z u i =
      (badParameterMatrix c z u μ k *ᵥ fun j ↦ w (.inr s(k, j))) i +
        badParameterConst c z u μ p (quadraticPerturbationMatrixErase w k) i := by
  set x : σ → ℂ := fun j ↦ w (.inr s(k, j))
  have hA (i j : σ) : quadraticPerturbationMatrix w i j =
      quadraticPerturbationMatrixErase w k i j +
        ((if j = k then x i else 0) + (if i = k then x j else 0)) := by
    rw [quadraticPerturbationMatrixErase_apply]
    exact quadraticPerturbationMatrix_apply_eq_ite_add w k i j
  set A := quadraticPerturbationMatrix w
  set B := quadraticPerturbationMatrixErase w k
  have hD : (1 - c * ‖z‖ ^ 2 : ℂ) ≠ 0 := by
    rw [sub_ne_zero, ne_comm]; exact_mod_cast hz
  have h₁ : ∑ j, A i j * u j = ∑ j, B i j * u j + x i + if i = k then ∑ j, x j * u j else 0 := by
    simp only [hA, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hu, mul_one]
    split_ifs <;> simp [add_assoc]
  have h₂ : ∑ j, ∑ l, A j l * z j * z l =
      ∑ j, ∑ l, B j l * z j * z l + 2 * z k * ∑ j, x j * z j := by
    simp only [hA, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have h : ∑ j, ∑ l, (if j = k then x l * z j * z l else 0) = ∑ l, x l * z k * z l := by
      rw [Finset.sum_comm]
      simp
    rw [h]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Fintype.sum_congr _ _ fun j ↦ by ring
  have h₃ : (badParameterMatrix c z u μ k *ᵥ x) i = x i + (if i = k then ∑ j, x j * u j else 0) +
      badParameterVector c z u μ i * z k * (∑ j, x j * z j) / (1 - c * ‖z‖ ^ 2) := by
    simp only [mulVec, dotProduct, badParameterMatrix_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · split_ifs <;> simp [mul_comm]
    · rw [Finset.mul_sum, Finset.sum_div]
      exact Fintype.sum_congr _ _ fun j ↦ by ring
  have hQ := quadraticPerturbation_mul_one_sub_eq_of_gaussianDel_eq hw
  rw [h₂] at hQ
  rw [badParameterDeriv_eq_of_gaussianDel_eq hw, h₁, h₃, badParameterConst_apply,
    eq_div_of_mul_eq hD hQ]
  field_simp
  split_ifs <;> ring

/-! #### The determinant -/

/-- With `γ = badParameterVector c z u μ` and `u k = 1`, the determinant of
`badParameterMatrix c z u μ k` is `2 + zₖ (2 ∑ⱼ zⱼ γⱼ - zₖ ∑ⱼ uⱼ γⱼ) / (1 - c ‖z‖ ^ 2)`. -/
theorem det_badParameterMatrix (hu : u k = 1) :
    (badParameterMatrix c z u μ k).det =
      2 + z k * (2 * ∑ j, z j * badParameterVector c z u μ j -
        z k * ∑ j, u j * badParameterVector c z u μ j) / (1 - c * ‖z‖ ^ 2) := by
  set γ := badParameterVector c z u μ
  set D : ℂ := 1 - c * ‖z‖ ^ 2
  -- `M = 1 + U V` for a `σ × 2` matrix `U` and a `2 × σ` matrix `V`
  have hM : badParameterMatrix c z u μ k =
      1 + (of fun i (l : Fin 2) ↦ ![if i = k then 1 else 0, γ i * z k / D] l) *
        of fun (l : Fin 2) j ↦ ![u j, z j] l := by
    ext i j
    simp only [badParameterMatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ite_mul, one_mul, zero_mul]
    ring
  rw [hM, det_one_add_mul_comm, det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hu, Fin.isValue, zero_ne_one, one_ne_zero, ite_false, zero_add]
  have h₁ : ∑ j, u j * (γ j * z k / D) = z k * (∑ j, u j * γ j) / D := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Fintype.sum_congr _ _ fun j ↦ by ring
  have h₂ : ∑ j, z j * (γ j * z k / D) = z k * (∑ j, z j * γ j) / D := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Fintype.sum_congr _ _ fun j ↦ by ring
  rw [h₁, h₂]
  ring

/-- At `z = 0`, `badParameterMatrix c 0 u μ k` is the identity matrix plus the row `u` in the
`k`-th row. -/
theorem badParameterMatrix_zero (c : ℝ) (u : EuclideanSpace ℂ σ) (μ : ℂ) (k : σ) :
    badParameterMatrix c 0 u μ k =
      of fun i j ↦ (if i = j then 1 else 0) + if i = k then u j else 0 := by
  ext i j
  simp [badParameterMatrix_apply]

/-- If `u k = 1`, the determinant of `badParameterMatrix c 0 u μ k` is `2`. -/
theorem det_badParameterMatrix_zero (c : ℝ) (μ : ℂ) (hu : u k = 1) :
    (badParameterMatrix c 0 u μ k).det = 2 := by
  rw [det_badParameterMatrix hu]
  simp

/-! #### Bounds near `z = 0` -/

omit [DecidableEq σ] in
/-- If `|c| ‖z‖ ^ 2 ≤ 1 / 2`, then `1 - c ‖z‖ ^ 2` has modulus at least `1 / 2`. -/
theorem two_inv_le_norm_one_sub_mul_norm_sq (h : |c| * ‖z‖ ^ 2 ≤ 1 / 2) :
    2⁻¹ ≤ ‖(1 - c * ‖z‖ ^ 2 : ℂ)‖ := by
  have : ((1 - c * ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - c * ‖z‖ ^ 2 := by push_cast; ring
  rw [← this, Complex.norm_real, Real.norm_eq_abs]
  have : c * ‖z‖ ^ 2 ≤ |c| * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)
  rw [abs_of_pos (by linarith)]
  linarith

omit [DecidableEq σ] in
/-- If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, then `(|c| + 1) ‖z‖ ≤ 1 / 4`. -/
theorem add_one_mul_norm_le_of_four_mul_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) : (|c| + 1) * ‖z‖ ≤ 1 / 4 := by
  have hn : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hAr : 0 ≤ (|c| + 1) * ‖z‖ := by positivity
  nlinarith [mul_nonneg hn hAr]

omit [DecidableEq σ] in
/-- If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, then `card σ (|c| + 1) ‖z‖ ≤ 1 / 4`. -/
theorem card_mul_add_one_mul_norm_le_of_four_mul_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) :
    Fintype.card σ * (|c| + 1) * ‖z‖ ≤ 1 / 4 := by
  have hAr : 0 ≤ (|c| + 1) * ‖z‖ := by positivity
  nlinarith

omit [DecidableEq σ] in
/-- If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, then `‖z‖ ≤ 1 / 4`. -/
theorem norm_le_of_four_mul_le (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) :
    ‖z‖ ≤ 1 / 4 := by
  nlinarith [add_one_mul_norm_le_of_four_mul_le hz, abs_nonneg c, norm_nonneg z]

omit [DecidableEq σ] in
/-- If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, then `|c| ‖z‖ ≤ 1 / 4`. -/
theorem abs_mul_norm_le_of_four_mul_le (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) :
    |c| * ‖z‖ ≤ 1 / 4 := by
  nlinarith [add_one_mul_norm_le_of_four_mul_le hz, norm_nonneg z]

omit [DecidableEq σ] in
/-- If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, then `|c| ‖z‖ ^ 2 ≤ 1 / 2`. -/
theorem abs_mul_norm_sq_le_of_four_mul_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) : |c| * ‖z‖ ^ 2 ≤ 1 / 2 := by
  nlinarith [mul_le_mul (abs_mul_norm_le_of_four_mul_le hz) (norm_le_of_four_mul_le hz)
    (norm_nonneg z) (by norm_num)]

omit [DecidableEq σ] in
/-- If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, then `c ‖z‖ ^ 2 ≠ 1`. -/
theorem mul_norm_sq_ne_one_of_four_mul_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) : c * ‖z‖ ^ 2 ≠ 1 := by
  have h := abs_mul_norm_sq_le_of_four_mul_le hz
  have : c * ‖z‖ ^ 2 ≤ |c| * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)
  intro h'
  linarith

omit [DecidableEq σ] in
/-- If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, `‖uⱼ‖ ≤ 1` for all `j` and `‖μ‖ ≤ 1`, then each
coordinate of `badParameterVector c z u μ` has norm at most `2 (|c| + 1)`. -/
theorem norm_badParameterVector_apply_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) (hμ : ‖μ‖ ≤ 1)
    (i : σ) : ‖badParameterVector c z u μ i‖ ≤ 2 * (|c| + 1) := by
  have hA := abs_mul_norm_le_of_four_mul_le hz
  have hNA := card_mul_add_one_mul_norm_le_of_four_mul_le hz
  set n : ℝ := (Fintype.card σ : ℝ)
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hc := abs_nonneg c
  have hzj (j : σ) : ‖z j‖ ≤ r := PiLp.norm_apply_le z j
  have hS : ‖∑ l, conj (z l) * u l‖ ≤ n * r := by
    simpa using norm_sum_le_of_le Finset.univ fun l _ ↦
      norm_mul_le_of_le ((Complex.norm_conj _).trans_le (hzj l)) (hu l)
  rw [badParameterVector_apply]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, sq_abs]
  have h₁ : c ^ 2 * ‖z i‖ * ‖∑ l, conj (z l) * u l‖ ≤ c ^ 2 * r * (n * r) := by
    gcongr
    exact hzj i
  have h₂ : ‖μ‖ * |c| * ‖u i‖ ≤ |c| := by
    calc ‖μ‖ * |c| * ‖u i‖ ≤ 1 * |c| * 1 := by gcongr; exact hu i
      _ = |c| := by ring
  -- `c ^ 2 n r ^ 2 ≤ 1` since `(|c| + 1) (n + 1) r ≤ 1 / 4`
  have h₃ : c ^ 2 * r * (n * r) ≤ 1 := by
    have hB : n * |c| * r ≤ 1 / 4 := by nlinarith [mul_nonneg hn hr]
    have : c ^ 2 * r * (n * r) = (|c| * r) * (n * |c| * r) := by rw [← sq_abs c]; ring
    rw [this]
    nlinarith [mul_le_mul hA hB (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  linarith

/-- **The determinant of the second equation of bad parameters is bounded below near `0`.** If
`4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, `u k = 1`, `‖uⱼ‖ ≤ 1` for all `j` and `‖μ‖ ≤ 1`, then
`1 ≤ ‖det (badParameterMatrix c z u μ k)‖`. -/
theorem one_le_norm_det_badParameterMatrix
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (hk : u k = 1) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hμ : ‖μ‖ ≤ 1) : 1 ≤ ‖(badParameterMatrix c z u μ k).det‖ := by
  have hr4 := norm_le_of_four_mul_le hz
  have hNA := card_mul_add_one_mul_norm_le_of_four_mul_le hz
  have hcr := abs_mul_norm_sq_le_of_four_mul_le hz
  set n : ℝ := (Fintype.card σ : ℝ)
  set r := ‖z‖
  set γ := badParameterVector c z u μ
  have hr : 0 ≤ r := norm_nonneg z
  have hzj (j : σ) : ‖z j‖ ≤ r := PiLp.norm_apply_le z j
  have hγ := norm_badParameterVector_apply_le hz hu hμ
  have hD := two_inv_le_norm_one_sub_mul_norm_sq hcr
  have hD₀ : (0 : ℝ) < ‖(1 - c * ‖z‖ ^ 2 : ℂ)‖ := lt_of_lt_of_le (by norm_num) hD
  have key : ‖(badParameterMatrix c z u μ k).det - 2‖ ≤ 3 / 4 := by
    rw [det_badParameterMatrix hk, add_sub_cancel_left, norm_div, norm_mul,
      div_le_iff₀ hD₀]
    have h₁ : ‖∑ j, z j * γ j‖ ≤ n * (r * (2 * (|c| + 1))) := by
      simpa using norm_sum_le_of_le Finset.univ fun j _ ↦ norm_mul_le_of_le (hzj j) (hγ j)
    have h₂ : ‖∑ j, u j * γ j‖ ≤ n * (1 * (2 * (|c| + 1))) := by
      simpa using norm_sum_le_of_le Finset.univ fun j _ ↦ norm_mul_le_of_le (hu j) (hγ j)
    have h₃ : ‖2 * ∑ j, z j * γ j - z k * ∑ j, u j * γ j‖ ≤ 6 * n * r * (|c| + 1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have := mul_le_mul (hzj k) h₂ (norm_nonneg _) hr
      nlinarith
    calc ‖z k‖ * ‖2 * ∑ j, z j * γ j - z k * ∑ j, u j * γ j‖
        ≤ r * (6 * n * r * (|c| + 1)) := mul_le_mul (hzj k) h₃ (norm_nonneg _) hr
      _ ≤ 3 / 4 * 2⁻¹ := by nlinarith [mul_le_mul hNA hr4 hr (by norm_num)]
      _ ≤ 3 / 4 * ‖(1 - c * ‖z‖ ^ 2 : ℂ)‖ := by gcongr
  have := norm_sub_norm_le (2 : ℂ) ((badParameterMatrix c z u μ k).det)
  rw [norm_sub_rev] at this
  norm_num at this
  linarith

/-- There is `r₀ > 0` with `|c| r₀ ^ 2 ≤ 1 / 2` such that `1 ≤ ‖det (badParameterMatrix c z u μ k)‖`
for all `z` in `closedBall 0 r₀`, all `k`, all `u` with `u k = 1` and `‖uⱼ‖ ≤ 1` for all `j`, and
all `μ` with `‖μ‖ ≤ 1`. -/
theorem exists_pos_one_le_norm_det_badParameterMatrix (c : ℝ) :
    ∃ r₀ > 0, |c| * r₀ ^ 2 ≤ 1 / 2 ∧ ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ σ) r₀,
      ∀ (k : σ) (u : EuclideanSpace ℂ σ) (μ : ℂ), u k = 1 → (∀ j, ‖u j‖ ≤ 1) → ‖μ‖ ≤ 1 →
        1 ≤ ‖(badParameterMatrix c z u μ k).det‖ := by
  have hK : 0 < 4 * ((Fintype.card σ : ℝ) + 1) * (|c| + 1) := by positivity
  refine ⟨(4 * (Fintype.card σ + 1) * (|c| + 1))⁻¹, inv_pos.2 hK, ?_, ?_⟩
  · have h₁ : 4 * (|c| + 1) ≤ 4 * ((Fintype.card σ : ℝ) + 1) * (|c| + 1) := by nlinarith
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul h₁ h₁ (by positivity) hK.le]
  · intro z hz k u μ hk hu hμ
    refine one_le_norm_det_badParameterMatrix ?_ hk hu hμ
    calc _ ≤ 4 * ((Fintype.card σ : ℝ) + 1) * (|c| + 1) *
          (4 * ((Fintype.card σ : ℝ) + 1) * (|c| + 1))⁻¹ := by
          gcongr; exact mem_closedBall_zero_iff.1 hz
      _ = 1 := mul_inv_cancel₀ hK.ne'

/-! #### Solving the second equation by Cramer's rule -/

/-- If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, `‖uⱼ‖ ≤ 1` for all `j` and `‖μ‖ ≤ 1`, then each entry
of `badParameterMatrix c z u μ k` has norm at most `3`. -/
theorem norm_badParameterMatrix_apply_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) (hμ : ‖μ‖ ≤ 1)
    (i j : σ) : ‖badParameterMatrix c z u μ k i j‖ ≤ 3 := by
  have hA := add_one_mul_norm_le_of_four_mul_le hz
  have hr4 := norm_le_of_four_mul_le hz
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hzj (j : σ) : ‖z j‖ ≤ r := PiLp.norm_apply_le z j
  have hD := two_inv_le_norm_one_sub_mul_norm_sq (abs_mul_norm_sq_le_of_four_mul_le hz)
  have hD₀ : (0 : ℝ) < ‖(1 - c * ‖z‖ ^ 2 : ℂ)‖ := lt_of_lt_of_le (by norm_num) hD
  have h₁ : ‖(if i = j then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
  have h₂ : ‖(if i = k then u j else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp [hu j]
  have h₃ : ‖badParameterVector c z u μ i * z k * z j / (1 - c * ‖z‖ ^ 2)‖ ≤ 1 := by
    rw [norm_div, div_le_one hD₀, norm_mul, norm_mul]
    have := mul_le_mul (mul_le_mul (norm_badParameterVector_apply_le hz hu hμ i) (hzj k)
      (norm_nonneg _) (by positivity)) (hzj j) (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul hA hr4 hr (by norm_num)]
  rw [badParameterMatrix_apply]
  linarith [norm_add₃_le (a := (if i = j then 1 else 0 : ℂ)) (b := if i = k then u j else 0)
    (c := badParameterVector c z u μ i * z k * z j / (1 - c * ‖z‖ ^ 2))]

/-- **Cramer's rule for the second equation of bad parameters.** If
`4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, `u k = 1`, `‖uⱼ‖ ≤ 1` for all `j` and `‖μ‖ ≤ 1`, then for
every right side `y`, the vector `x = (det M)⁻¹ • cramer M y` with
`M = badParameterMatrix c z u μ k` solves `M x = y`, and `‖x‖ ≤ n! 3 ^ n ‖y‖` in the sup norm, where
`n = card σ`. -/
theorem badParameterMatrix_mulVec_inv_det_smul_cramer
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (hk : u k = 1) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hμ : ‖μ‖ ≤ 1) (y : σ → ℂ) :
    badParameterMatrix c z u μ k *ᵥ
        ((badParameterMatrix c z u μ k).det⁻¹ • cramer (badParameterMatrix c z u μ k) y) = y ∧
      ‖(badParameterMatrix c z u μ k).det⁻¹ • cramer (badParameterMatrix c z u μ k) y‖ ≤
        (Fintype.card σ).factorial * 3 ^ Fintype.card σ * ‖y‖ := by
  set M := badParameterMatrix c z u μ k
  have hdet := one_le_norm_det_badParameterMatrix hz hk hu hμ
  have hdet₀ : M.det ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hdet)
  refine ⟨mulVec_inv_det_smul_cramer M y hdet₀, ?_⟩
  rw [norm_smul, norm_inv]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hdet)).trans ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  refine (norm_cramer_apply_le (norm_badParameterMatrix_apply_le hz hu hμ)
    (norm_le_pi_norm y) i).trans ?_
  rw [mul_comm (‖y‖), ← mul_assoc]
  gcongr
  exacts [by norm_num, Nat.sub_le _ _]

end Column

/-! ### A right inverse for the equations of bad parameters -/

section Solution

open Matrix InnerProductSpace

variable {c : ℝ} {z u : EuclideanSpace ℂ σ} {μ : ℂ} {k : σ}

/-- The left side of the second equation of bad parameters is additive in the parameter `w`. -/
theorem badParameterDeriv_add (c : ℝ) (μ : ℂ) (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z u : EuclideanSpace ℂ σ) :
    badParameterDeriv c μ (w + w') z u =
      badParameterDeriv c μ w z u + badParameterDeriv c μ w' z u := by
  funext i
  simp only [badParameterDeriv_apply, Pi.add_apply, quadraticPerturbationMatrix_add,
    quadraticPerturbation_add, Matrix.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- The left side of the second equation of bad parameters is complex homogeneous in the
parameter `w`. -/
theorem badParameterDeriv_smul (c : ℝ) (μ a : ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z u : EuclideanSpace ℂ σ) :
    badParameterDeriv c μ (a • w) z u = a • badParameterDeriv c μ w z u := by
  funext i
  have h₁ (j : σ) : ∑ l, quadraticPerturbationMatrix (a • w) j l * z l =
      a * ∑ l, quadraticPerturbationMatrix w j l * z l := by
    simp only [quadraticPerturbationMatrix_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc]
  have h₂ : ∑ j, ((a • w) (.inl j) + ∑ l, quadraticPerturbationMatrix (a • w) j l * z l) * u j =
      a * ∑ j, (w (.inl j) + ∑ l, quadraticPerturbationMatrix w j l * z l) * u j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h₁, PiLp.smul_apply, smul_eq_mul]
    ring
  have h₃ : ∑ j, quadraticPerturbationMatrix (a • w) i j * u j =
      a * ∑ j, quadraticPerturbationMatrix w i j * u j := by
    simp only [quadraticPerturbationMatrix_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc]
  rw [Pi.smul_apply, badParameterDeriv_apply, badParameterDeriv_apply, smul_eq_mul]
  simp only [h₂, h₃, quadraticPerturbation_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The solution of the second equation of bad parameters, with target `q`, for the coordinates
`xⱼ = w (.inr s(k, j))` of the `k`-th column of the holomorphic Hessian, once the first equation,
with target `p`, holds: `x = (det M)⁻¹ • cramer M (q - badParameterConst c z u μ p B)`, with
`M = badParameterMatrix c z u μ k` and `B = quadraticPerturbationMatrixErase w k` the holomorphic
Hessian of `w` with its `k`-th row and column replaced by zero. -/
noncomputable def badParameterColumn (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ) (k : σ)
    (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) : σ → ℂ :=
  (badParameterMatrix c z u μ k).det⁻¹ • cramer (badParameterMatrix c z u μ k)
    (q - badParameterConst c z u μ p (quadraticPerturbationMatrixErase w k))

theorem badParameterColumn_def (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ) (k : σ)
    (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    badParameterColumn c z u μ k p q w =
      (badParameterMatrix c z u μ k).det⁻¹ • cramer (badParameterMatrix c z u μ k)
        (q - badParameterConst c z u μ p (quadraticPerturbationMatrixErase w k)) := (rfl)

/-- The parameter that solves the equations of bad parameters at `z`, in the direction `u` and
with the scalar `μ`, with targets `p` and `q`, by changing only the linear coefficients
`w (.inl i)` and the coordinates `w (.inr s(k, j))` of the `k`-th column of the holomorphic
Hessian. The column is `x = badParameterColumn c z u μ k p q w`; the holomorphic Hessian is then
`A = B + (x in the k-th column and row)`, with `B = quadraticPerturbationMatrixErase w k` that of
`w` with its `k`-th row and column replaced by zero; and the linear coefficients are
`b = (1 + (c / (1 - c ‖z‖ ^ 2)) • rankOne ℂ z̄ z̄) (p - A z + c z̄ ½ zᵀ A z)`, where `z̄` has the
coordinates `conj (z j)`. So the new coordinates are rational functions of `z`, `u`, `μ`, `p`,
`q` and the coordinates `w (.inr e)` with `k ∉ e`, with denominators `1 - c ‖z‖ ^ 2` and
`det M`. -/
noncomputable def badParameterSolution (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ) (k : σ)
    (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    EuclideanSpace ℂ (σ ⊕ Sym2 σ) :=
  let x := badParameterColumn c z u μ k p q w
  let A : Matrix σ σ ℂ := of fun i j ↦
    quadraticPerturbationMatrixErase w k i j +
      ((if j = k then x i else 0) + (if i = k then x j else 0))
  let b := (1 + ((c / (1 - c * ‖z‖ ^ 2) : ℝ) : ℂ) •
      rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
        (WithLp.toLp 2 fun j ↦ conj (z j)))
    (WithLp.toLp 2 fun i ↦ p i - (∑ j, A i j * z j - c * conj (z i) *
      (2⁻¹ * ∑ j, ∑ l, A j l * z j * z l)))
  WithLp.toLp 2 fun
    | .inl i => b i
    | .inr e => if h : k ∈ e then x (Sym2.Mem.other h) else w (.inr e)

/-- The coordinates of `badParameterSolution` in the `k`-th column of the holomorphic Hessian are
those of `badParameterColumn`. -/
theorem badParameterSolution_apply_inr_mk_left (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ)
    (k : σ) (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (j : σ) :
    badParameterSolution c z u μ k p q w (.inr s(k, j)) =
      badParameterColumn c z u μ k p q w j := by
  have h : k ∈ s(k, j) := Sym2.mem_mk_left k j
  simp only [badParameterSolution, h, dite_true]
  congr 1
  exact Sym2.congr_right.1 (Sym2.other_spec h)

/-- `badParameterSolution` keeps the coordinates `w (.inr e)` of the holomorphic Hessian outside
its `k`-th row and column. -/
theorem badParameterSolution_apply_inr_of_notMem (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ)
    (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) {e : Sym2 σ}
    (he : k ∉ e) : badParameterSolution c z u μ k p q w (.inr e) = w (.inr e) := by
  simp only [badParameterSolution, he, dite_false]

/-- The holomorphic Hessian of `badParameterSolution`: that of `w` outside the `k`-th row and
column, and `badParameterColumn` in them. -/
theorem quadraticPerturbationMatrix_badParameterSolution_apply (c : ℝ)
    (z u : EuclideanSpace ℂ σ) (μ : ℂ) (k : σ) (p : EuclideanSpace ℂ σ) (q : σ → ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i j : σ) :
    quadraticPerturbationMatrix (badParameterSolution c z u μ k p q w) i j =
      quadraticPerturbationMatrixErase w k i j +
        ((if j = k then badParameterColumn c z u μ k p q w i else 0) +
          (if i = k then badParameterColumn c z u μ k p q w j else 0)) := by
  rw [quadraticPerturbationMatrix_apply_eq_ite_add _ k, ← quadraticPerturbationMatrixErase_apply,
    quadraticPerturbationMatrixErase_congr
      fun e he ↦ badParameterSolution_apply_inr_of_notMem c z u μ p q w he,
    badParameterSolution_apply_inr_mk_left, badParameterSolution_apply_inr_mk_left]

/-- The linear coefficients of `badParameterSolution`: with `A` its holomorphic Hessian, they are
the coordinates of `(1 + (c / (1 - c ‖z‖ ^ 2)) • rankOne ℂ z̄ z̄) (p - A z + c z̄ ½ zᵀ A z)`, where
`z̄` has the coordinates `conj (z j)`. -/
theorem badParameterSolution_apply_inl (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ) (k : σ)
    (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i : σ) :
    badParameterSolution c z u μ k p q w (.inl i) =
      (1 + ((c / (1 - c * ‖z‖ ^ 2) : ℝ) : ℂ) •
        rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
          (WithLp.toLp 2 fun j ↦ conj (z j)))
      (WithLp.toLp 2 fun i ↦ p i -
        (∑ j, quadraticPerturbationMatrix (badParameterSolution c z u μ k p q w) i j * z j -
          c * conj (z i) * (2⁻¹ * ∑ j, ∑ l,
            quadraticPerturbationMatrix (badParameterSolution c z u μ k p q w) j l *
              z j * z l))) i := by
  simp only [quadraticPerturbationMatrix_badParameterSolution_apply]
  rfl

/-- The linear coefficients of `badParameterSolution`, as a vector. -/
theorem toLp_badParameterSolution_inl (c : ℝ) (z u : EuclideanSpace ℂ σ) (μ : ℂ) (k : σ)
    (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    (WithLp.toLp 2 fun i ↦ badParameterSolution c z u μ k p q w (.inl i) :
        EuclideanSpace ℂ σ) =
      (1 + ((c / (1 - c * ‖z‖ ^ 2) : ℝ) : ℂ) •
        rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
          (WithLp.toLp 2 fun j ↦ conj (z j)))
      (WithLp.toLp 2 fun i ↦ p i -
        (∑ j, quadraticPerturbationMatrix (badParameterSolution c z u μ k p q w) i j * z j -
          c * conj (z i) * (2⁻¹ * ∑ j, ∑ l,
            quadraticPerturbationMatrix (badParameterSolution c z u μ k p q w) j l *
              z j * z l))) := by
  ext i
  exact badParameterSolution_apply_inl c z u μ k p q w i

/-- **The first equation of bad parameters holds at `badParameterSolution`.** If
`c ‖z‖ ^ 2 ≠ 1`, then `W_{w'} z = p` for `w' = badParameterSolution c z u μ k p q w` and
`W_{w'} = gaussianDel c (quadraticPerturbation w')`. -/
theorem gaussianDel_badParameterSolution (hz : c * ‖z‖ ^ 2 ≠ 1) (u : EuclideanSpace ℂ σ)
    (μ : ℂ) (k : σ) (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    gaussianDel c (quadraticPerturbation (badParameterSolution c z u μ k p q w)) z = p := by
  ext i
  rw [gaussianDel_quadraticPerturbation_apply_eq_rankOne, toLp_badParameterSolution_inl,
    ← mul_apply_eq_comp,
    one_sub_smul_rankOne_conj_mul_one_add_smul_rankOne_conj_div hz,
    one_apply_eq_self]
  simp

/-- If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, `u k = 1`, `‖uⱼ‖ ≤ 1` for all `j` and `‖μ‖ ≤ 1`, then
`badParameterMatrix c z u μ k` has nonzero determinant. -/
theorem det_badParameterMatrix_ne_zero
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (hk : u k = 1) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hμ : ‖μ‖ ≤ 1) : (badParameterMatrix c z u μ k).det ≠ 0 :=
  norm_pos_iff.1 (zero_lt_one.trans_le (one_le_norm_det_badParameterMatrix hz hk hu hμ))

/-- **The second equation of bad parameters holds at `badParameterSolution`.** If
`c ‖z‖ ^ 2 ≠ 1`, `det (badParameterMatrix c z u μ k) ≠ 0` and `u k = 1`, then
`badParameterDeriv c μ w' z u = q` for `w' = badParameterSolution c z u μ k p q w`. -/
theorem badParameterDeriv_badParameterSolution (hz : c * ‖z‖ ^ 2 ≠ 1)
    (hdet : (badParameterMatrix c z u μ k).det ≠ 0) (hk : u k = 1) (p : EuclideanSpace ℂ σ)
    (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    badParameterDeriv c μ (badParameterSolution c z u μ k p q w) z u = q := by
  funext i
  rw [badParameterDeriv_eq_badParameterMatrix_mulVec_add hz hk
      (gaussianDel_badParameterSolution hz u μ k p q w) i,
    funext (badParameterSolution_apply_inr_mk_left c z u μ k p q w),
    quadraticPerturbationMatrixErase_congr
      fun e he ↦ badParameterSolution_apply_inr_of_notMem c z u μ p q w he,
    badParameterColumn_def, mulVec_inv_det_smul_cramer _ _ hdet]
  simp

/-- **The equations of bad parameters determine the changed coordinates.** If
`c ‖z‖ ^ 2 ≠ 1`, `det (badParameterMatrix c z u μ k) ≠ 0` and `u k = 1`, then every `v` that
agrees with `w` at the coordinates `.inr e` with `k ∉ e` and solves the equations of bad
parameters with targets `p` and `q` is `badParameterSolution c z u μ k p q w`. -/
theorem eq_badParameterSolution (hz : c * ‖z‖ ^ 2 ≠ 1)
    (hdet : (badParameterMatrix c z u μ k).det ≠ 0) (hk : u k = 1)
    {v w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)} {p : EuclideanSpace ℂ σ} {q : σ → ℂ}
    (hvw : ∀ e, k ∉ e → v (.inr e) = w (.inr e))
    (hp : gaussianDel c (quadraticPerturbation v) z = p) (hq : badParameterDeriv c μ v z u = q) :
    v = badParameterSolution c z u μ k p q w := by
  have hcol : (fun j ↦ v (.inr s(k, j))) = badParameterColumn c z u μ k p q w := by
    refine mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)) ?_
    rw [badParameterColumn_def, mulVec_inv_det_smul_cramer _ _ hdet,
      ← quadraticPerturbationMatrixErase_congr hvw]
    funext i
    rw [Pi.sub_apply, ← hq, badParameterDeriv_eq_badParameterMatrix_mulVec_add hz hk hp i]
    ring
  have hinr (e : Sym2 σ) : v (.inr e) = badParameterSolution c z u μ k p q w (.inr e) := by
    by_cases he : k ∈ e
    · rw [← Sym2.other_spec he, badParameterSolution_apply_inr_mk_left, ← hcol]
    · rw [hvw e he, badParameterSolution_apply_inr_of_notMem c z u μ p q w he]
  have hA : quadraticPerturbationMatrix v =
      quadraticPerturbationMatrix (badParameterSolution c z u μ k p q w) := by
    ext i j
    simp only [quadraticPerturbationMatrix_apply, hinr]
  have hb : (WithLp.toLp 2 fun i ↦ v (.inl i) : EuclideanSpace ℂ σ) =
      WithLp.toLp 2 fun i ↦ badParameterSolution c z u μ k p q w (.inl i) := by
    rw [toLp_badParameterSolution_inl, ← hA]
    have h₁ : (1 - (c : ℂ) • rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j) : EuclideanSpace ℂ σ)
        (WithLp.toLp 2 fun j ↦ conj (z j))) (WithLp.toLp 2 fun j ↦ v (.inl j)) =
        WithLp.toLp 2 fun i ↦ p i - (∑ j, quadraticPerturbationMatrix v i j * z j -
          c * conj (z i) * (2⁻¹ * ∑ j, ∑ l, quadraticPerturbationMatrix v j l * z j * z l)) := by
      ext i
      have h := gaussianDel_quadraticPerturbation_apply_eq_rankOne c v z i
      rw [hp] at h
      linear_combination -h
    rw [← h₁, ← mul_apply_eq_comp,
      one_add_smul_rankOne_conj_div_mul_one_sub_smul_rankOne_conj hz,
      one_apply_eq_self]
  ext (i | e)
  · exact congrFun (congrArg WithLp.ofLp hb) i
  · exact hinr e

/-- The parameter `badParameterSolution c z u μ k p q w` is `w` plus the solution, from `0`, of
the equations of bad parameters whose targets are the defects `p - W_w z` and
`q - badParameterDeriv c μ w z u` of `w`, if `c ‖z‖ ^ 2 ≠ 1`,
`det (badParameterMatrix c z u μ k) ≠ 0` and `u k = 1`. -/
theorem badParameterSolution_eq_add (hz : c * ‖z‖ ^ 2 ≠ 1)
    (hdet : (badParameterMatrix c z u μ k).det ≠ 0) (hk : u k = 1) (p : EuclideanSpace ℂ σ)
    (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    badParameterSolution c z u μ k p q w = w + badParameterSolution c z u μ k
      (p - gaussianDel c (quadraticPerturbation w) z) (q - badParameterDeriv c μ w z u) 0 := by
  refine (eq_badParameterSolution hz hdet hk (fun e he ↦ ?_) ?_ ?_).symm
  · rw [PiLp.add_apply, badParameterSolution_apply_inr_of_notMem _ _ _ _ _ _ _ he,
      PiLp.zero_apply, add_zero]
  · rw [gaussianDel_quadraticPerturbation_add, Pi.add_apply,
      gaussianDel_badParameterSolution hz, add_sub_cancel]
  · rw [badParameterDeriv_add, badParameterDeriv_badParameterSolution hz hdet hk,
      add_sub_cancel]

omit [DecidableEq σ] in
/-- If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, `‖uⱼ‖ ≤ 1` for all `j` and `‖μ‖ ≤ 1`, then each
coordinate of `badParameterConst c z u μ p 0` has norm at most `(card σ + 1) ‖p‖`. -/
theorem norm_badParameterConst_zero_apply_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) (hμ : ‖μ‖ ≤ 1)
    (p : EuclideanSpace ℂ σ) (i : σ) :
    ‖badParameterConst c z u μ p 0 i‖ ≤ (Fintype.card σ + 1) * ‖p‖ := by
  have hcz := abs_mul_norm_sq_le_of_four_mul_le hz
  have hcr := abs_mul_norm_le_of_four_mul_le hz
  have hnr := card_mul_add_one_mul_norm_le_of_four_mul_le hz
  set n : ℝ := (Fintype.card σ : ℝ)
  set r := ‖z‖
  have hc := abs_nonneg c
  have hzj (j : σ) : ‖z j‖ ≤ r := PiLp.norm_apply_le z j
  have hpj (j : σ) : ‖p j‖ ≤ ‖p‖ := PiLp.norm_apply_le p j
  have hD := two_inv_le_norm_one_sub_mul_norm_sq hcz
  have hD₀ : (0 : ℝ) < ‖(1 - c * ‖z‖ ^ 2 : ℂ)‖ := lt_of_lt_of_le (by norm_num) hD
  have h₁ : ‖∑ j, p j * u j‖ ≤ n * ‖p‖ := by
    simpa using norm_sum_le_of_le Finset.univ fun j _ ↦
      (norm_mul_le_of_le (hpj j) (hu j)).trans_eq (mul_one _)
  have h₂ : ‖∑ j, p j * z j‖ ≤ n * (‖p‖ * r) := by
    simpa using norm_sum_le_of_le Finset.univ fun j _ ↦ norm_mul_le_of_le (hpj j) (hzj j)
  have hγ := norm_badParameterVector_apply_le hz hu hμ i
  have h₃ : ‖c * conj (z i) * ∑ j, p j * u j‖ ≤ n * ‖p‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    have : |c| * ‖z i‖ ≤ 1 := by linarith [mul_le_mul_of_nonneg_left (hzj i) hc]
    nlinarith [norm_nonneg (∑ j, p j * u j), norm_nonneg (z i)]
  have h₄ : ‖badParameterVector c z u μ i * (∑ j, p j * z j) / (1 - c * ‖z‖ ^ 2)‖ ≤ ‖p‖ := by
    rw [norm_div, div_le_iff₀ hD₀, norm_mul]
    have h₅ : ‖badParameterVector c z u μ i‖ * ‖∑ j, p j * z j‖ ≤
        2 * (|c| + 1) * (n * (‖p‖ * r)) := mul_le_mul hγ h₂ (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg p, mul_le_mul_of_nonneg_left hD (norm_nonneg p)]
  rw [badParameterConst_apply]
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  linarith

/-- If `4 (n + 1) (|c| + 1) ‖z‖ ≤ 1`, with `n = card σ`, `u k = 1`, `‖uⱼ‖ ≤ 1` for all `j` and
`‖μ‖ ≤ 1`, then the column `badParameterColumn c z u μ k p q 0` has sup norm at most
`n! 3 ^ n (‖q‖ + (n + 1) ‖p‖)`, with the sup norm on `q`. -/
theorem norm_badParameterColumn_zero_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (hk : u k = 1) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hμ : ‖μ‖ ≤ 1) (p : EuclideanSpace ℂ σ) (q : σ → ℂ) :
    ‖badParameterColumn c z u μ k p q 0‖ ≤ (Fintype.card σ).factorial * 3 ^ Fintype.card σ *
      (‖q‖ + (Fintype.card σ + 1) * ‖p‖) := by
  have hy : ‖q - badParameterConst c z u μ p 0‖ ≤ ‖q‖ + (Fintype.card σ + 1) * ‖p‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [Pi.sub_apply]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_le_pi_norm q i) (norm_badParameterConst_zero_apply_le hz hu hμ p i))
  rw [badParameterColumn_def, quadraticPerturbationMatrixErase_zero]
  exact (badParameterMatrix_mulVec_inv_det_smul_cramer hz hk hu hμ _).2.trans
    (mul_le_mul_of_nonneg_left hy (by positivity))

/-- Each entry of the holomorphic Hessian of `badParameterSolution c z u μ k p q 0` has norm at
most twice the sup norm of the column `badParameterColumn c z u μ k p q 0`. -/
theorem norm_quadraticPerturbationMatrix_badParameterSolution_zero_apply_le (c : ℝ)
    (z u : EuclideanSpace ℂ σ) (μ : ℂ) (k : σ) (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (i j : σ) :
    ‖quadraticPerturbationMatrix (badParameterSolution c z u μ k p q 0) i j‖ ≤
      2 * ‖badParameterColumn c z u μ k p q 0‖ := by
  set x := badParameterColumn c z u μ k p q 0
  simp only [quadraticPerturbationMatrix_badParameterSolution_apply,
    quadraticPerturbationMatrixErase_zero, Matrix.zero_apply, zero_add]
  have h₁ : ‖(if j = k then x i else 0)‖ ≤ ‖x‖ := by
    split_ifs <;> simp [norm_le_pi_norm x i]
  have h₂ : ‖(if i = k then x j else 0)‖ ≤ ‖x‖ := by
    split_ifs <;> simp [norm_le_pi_norm x j]
  linarith [norm_add_le (if j = k then x i else 0) (if i = k then x j else 0)]

omit [DecidableEq σ] in
/-- If `4 (n + 1) (|c| + 1) ‖z‖ ≤ 1`, with `n = card σ`, and every entry of `A` has norm at most
`2 a`, then each coordinate of `p - A z + c z̄ ½ zᵀ A z` has norm at most `‖p‖ + (n + n ^ 2) a`,
where `z̄` has the coordinates `conj (z j)`. -/
theorem norm_sub_sum_mul_sub_mul_conj_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) {A : Matrix σ σ ℂ} {a : ℝ}
    (ha : 0 ≤ a) (hA : ∀ i j, ‖A i j‖ ≤ 2 * a) (p : EuclideanSpace ℂ σ) (i : σ) :
    ‖p i - (∑ j, A i j * z j - c * conj (z i) * (2⁻¹ * ∑ j, ∑ l, A j l * z j * z l))‖ ≤
      ‖p‖ + (Fintype.card σ + Fintype.card σ ^ 2) * a := by
  have hr4 := norm_le_of_four_mul_le hz
  have hcr := abs_mul_norm_le_of_four_mul_le hz
  set n : ℝ := (Fintype.card σ : ℝ)
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hc := abs_nonneg c
  have hzj (j : σ) : ‖z j‖ ≤ r := PiLp.norm_apply_le z j
  -- the bounds on `A z` and on `zᵀ A z`
  have h₁ : ‖∑ j, A i j * z j‖ ≤ n * (2 * a * r) := by
    simpa using norm_sum_le_of_le Finset.univ fun j _ ↦ norm_mul_le_of_le (hA i j) (hzj j)
  have h₂ : ‖∑ j, ∑ l, A j l * z j * z l‖ ≤ n * (n * (2 * a * r * r)) := by
    simpa using norm_sum_le_of_le Finset.univ fun j _ ↦ norm_sum_le_of_le Finset.univ
      fun l _ ↦ norm_mul_le_of_le (norm_mul_le_of_le (hA j l) (hzj j)) (hzj l)
  have h₃ : n * (2 * a * r) ≤ n * a := mul_le_mul_of_nonneg_left (by nlinarith) hn
  have h₄ : n * (n * (2 * a * r * r)) ≤ n * (n * a) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hr4 hr4 hr (by norm_num)) ha]) hn) hn
  -- the term `c z̄ᵢ ½ zᵀ A z`, using `|c| ‖zᵢ‖ ≤ 1`
  have h₅ : ‖c * conj (z i) * (2⁻¹ * ∑ j, ∑ l, A j l * z j * z l)‖ ≤ n ^ 2 * a := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
      norm_inv, Complex.norm_ofNat]
    have h₆ : |c| * ‖z i‖ ≤ 1 := by linarith [mul_le_mul_of_nonneg_left (hzj i) hc]
    have h₇ : 2⁻¹ * ‖∑ j, ∑ l, A j l * z j * z l‖ ≤ n ^ 2 * a := by nlinarith
    calc |c| * ‖z i‖ * (2⁻¹ * ‖∑ j, ∑ l, A j l * z j * z l‖) ≤ 1 * (n ^ 2 * a) :=
          mul_le_mul h₆ h₇ (by positivity) zero_le_one
      _ = n ^ 2 * a := one_mul _
  refine (norm_sub_le _ _).trans ?_
  refine add_le_add (PiLp.norm_apply_le p i) ((norm_sub_le _ _).trans ?_)
  nlinarith

/-- If `4 (n + 1) (|c| + 1) ‖z‖ ≤ 1`, with `n = card σ`, then the linear coefficients of
`badParameterSolution c z u μ k p q 0` have norm at most `2 n (‖p‖ + (n + n ^ 2) ‖x‖)`, where
`x = badParameterColumn c z u μ k p q 0`. -/
theorem norm_toLp_badParameterSolution_zero_inl_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (p : EuclideanSpace ℂ σ) (q : σ → ℂ) :
    ‖(WithLp.toLp 2 fun i ↦ badParameterSolution c z u μ k p q 0 (.inl i) :
        EuclideanSpace ℂ σ)‖ ≤
      2 * (Fintype.card σ * (‖p‖ + (Fintype.card σ + Fintype.card σ ^ 2) *
        ‖badParameterColumn c z u μ k p q 0‖)) := by
  rw [toLp_badParameterSolution_inl]
  exact (norm_one_add_smul_rankOne_conj_div_apply_le_two_mul
    (abs_mul_norm_sq_le_of_four_mul_le hz) _).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_le_card_mul_of_norm_apply_le fun i ↦
        norm_sub_sum_mul_sub_mul_conj_le hz (norm_nonneg _)
          (norm_quadraticPerturbationMatrix_badParameterSolution_zero_apply_le c z u μ k p q)
          p i) zero_le_two)

/-- **A bound on the solution from `0` of the equations of bad parameters.** If
`4 (n + 1) (|c| + 1) ‖z‖ ≤ 1`, with `n = card σ`, `u k = 1`, `‖uⱼ‖ ≤ 1` for all `j` and
`‖μ‖ ≤ 1`, then the parameter `badParameterSolution c z u μ k p q 0` has norm at most
`card (σ ⊕ Sym2 σ) (2 n + (2 n (n + n ^ 2) + 2) n! 3 ^ n (n + 1)) (‖p‖ + ‖q‖)`, with the sup norm
on `q`. -/
theorem norm_badParameterSolution_zero_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (hk : u k = 1) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hμ : ‖μ‖ ≤ 1) (p : EuclideanSpace ℂ σ) (q : σ → ℂ) :
    ‖badParameterSolution c z u μ k p q 0‖ ≤ Fintype.card (σ ⊕ Sym2 σ) *
      (2 * Fintype.card σ + (2 * Fintype.card σ * (Fintype.card σ + Fintype.card σ ^ 2) + 2) *
        ((Fintype.card σ).factorial * 3 ^ Fintype.card σ * (Fintype.card σ + 1))) *
      (‖p‖ + ‖q‖) := by
  set n : ℝ := (Fintype.card σ : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set K : ℝ := (Fintype.card σ).factorial * 3 ^ Fintype.card σ
  have hK : 0 ≤ K := by positivity
  set x := badParameterColumn c z u μ k p q 0
  have hX : ‖x‖ ≤ K * (‖q‖ + (n + 1) * ‖p‖) := norm_badParameterColumn_zero_le hz hk hu hμ p q
  have hA := norm_quadraticPerturbationMatrix_badParameterSolution_zero_apply_le c z u μ k p q
  have hb := norm_toLp_badParameterSolution_zero_inl_le (u := u) (μ := μ) (k := k) hz p q
  -- every coordinate of the solution is at most `a`
  set a := 2 * n * ‖p‖ + (2 * n * (n + n ^ 2) + 2) * ‖x‖
  have hinl (i : σ) : ‖badParameterSolution c z u μ k p q 0 (.inl i)‖ ≤ a := by
    refine (PiLp.norm_apply_le (WithLp.toLp 2 fun i ↦
      badParameterSolution c z u μ k p q 0 (.inl i) : EuclideanSpace ℂ σ) i).trans ?_
    nlinarith [norm_nonneg x]
  have hA' (i j : σ) :
      ‖quadraticPerturbationMatrix (badParameterSolution c z u μ k p q 0) i j‖ ≤ a := by
    nlinarith [hA i j, norm_nonneg p, norm_nonneg x, mul_nonneg hn (add_nonneg hn (sq_nonneg n))]
  refine (norm_le_of_forall_norm_quadraticPerturbationMatrix_apply_le hinl hA').trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hq := norm_nonneg q
  have hm : 0 ≤ 2 * n * (n + n ^ 2) + 2 := by positivity
  have := mul_le_mul_of_nonneg_left hX hm
  nlinarith [mul_nonneg (mul_nonneg hm hK) (mul_nonneg hn hq)]

/-- **A bounded right inverse for the equations of bad parameters.** If
`4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, `u k = 1`, `‖uⱼ‖ ≤ 1` for all `j` and `‖μ‖ ≤ 1`, then
`w' = badParameterSolution c z u μ k p q w` differs from `w` by at most `C` times the defects
`‖p - W_w z‖` and `‖q - badParameterDeriv c μ w z u‖` (sup norm) of `w`, where
`W_w = gaussianDel c (quadraticPerturbation w)` and `C` depends only on `card σ`. -/
theorem norm_badParameterSolution_sub_le
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (hk : u k = 1) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hμ : ‖μ‖ ≤ 1) (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    ‖badParameterSolution c z u μ k p q w - w‖ ≤ Fintype.card (σ ⊕ Sym2 σ) *
      (2 * Fintype.card σ + (2 * Fintype.card σ * (Fintype.card σ + Fintype.card σ ^ 2) + 2) *
        ((Fintype.card σ).factorial * 3 ^ Fintype.card σ * (Fintype.card σ + 1))) *
      (‖p - gaussianDel c (quadraticPerturbation w) z‖ + ‖q - badParameterDeriv c μ w z u‖) := by
  rw [badParameterSolution_eq_add (mul_norm_sq_ne_one_of_four_mul_le hz)
    (det_badParameterMatrix_ne_zero hz hk hu hμ) hk, add_sub_cancel_left]
  exact norm_badParameterSolution_zero_le hz hk hu hμ _ _

/-- **The equations of bad parameters have a bounded right inverse.** There is `C` such that,
whenever `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`, `u k = 1`, `‖uⱼ‖ ≤ 1` for all `j` and `‖μ‖ ≤ 1`, every
`w` and all targets `p`, `q` have a `w'` that differs from `w` only in the coordinates
`w' (.inl i)` and `w' (.inr s(k, j))`, solves `W_{w'} z = p` and
`badParameterDeriv c μ w' z u = q`, where `W_{w'} = gaussianDel c (quadraticPerturbation w')`, and
has `‖w' - w‖ ≤ C (‖p - W_w z‖ + ‖q - badParameterDeriv c μ w z u‖)`. -/
theorem exists_forall_exists_gaussianDel_eq_badParameterDeriv_eq (c : ℝ) :
    ∃ C, ∀ z : EuclideanSpace ℂ σ, 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1 →
      ∀ (k : σ) (u : EuclideanSpace ℂ σ) (μ : ℂ), u k = 1 → (∀ j, ‖u j‖ ≤ 1) → ‖μ‖ ≤ 1 →
      ∀ (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (p : EuclideanSpace ℂ σ) (q : σ → ℂ),
        ∃ w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ), (∀ e, k ∉ e → w' (.inr e) = w (.inr e)) ∧
          gaussianDel c (quadraticPerturbation w') z = p ∧ badParameterDeriv c μ w' z u = q ∧
          ‖w' - w‖ ≤ C * (‖p - gaussianDel c (quadraticPerturbation w) z‖ +
            ‖q - badParameterDeriv c μ w z u‖) :=
  ⟨_, fun _ hz _ _ _ hk hu hμ w p q ↦ ⟨badParameterSolution c _ _ _ _ p q w,
    fun _ he ↦ badParameterSolution_apply_inr_of_notMem c _ _ _ p q w he,
    gaussianDel_badParameterSolution (mul_norm_sq_ne_one_of_four_mul_le hz) _ _ _ p q w,
    badParameterDeriv_badParameterSolution (mul_norm_sq_ne_one_of_four_mul_le hz)
      (det_badParameterMatrix_ne_zero hz hk hu hμ) hk p q w,
    norm_badParameterSolution_sub_le hz hk hu hμ p q w⟩⟩

end Solution

end SymplecticGeometry

end
