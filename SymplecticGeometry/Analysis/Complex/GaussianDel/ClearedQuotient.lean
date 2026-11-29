/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.GaussianDel.BadParameters
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import SymplecticGeometry.LinearAlgebra.Matrix.Cramer

/-!
# The right inverse of the equations of bad parameters with its denominators cleared

The right inverse `badParameterSolution` of the equations of bad parameters
(`GaussianDel/BadParameters.lean`) has coordinates that are rational in the data, with the
denominators `D = 1 - c ‖z‖ ^ 2` and `det M`, `M = badParameterMatrix c z u μ k`. This file
writes each coordinate as a single quotient `N e' / Q` whose numerator is a sum of products of
the data, with no inverse left in it. It multiplies `M` and the right side `y` of Cramer's rule
by an arbitrary nonzero `r : ℂ`: this changes neither the solution
`(det M)⁻¹ • cramer M y = (det (r • M))⁻¹ • cramer (r • M) (r • y)`, nor, up to the factor
`‖r‖ ^ card σ`, the lower bound on the denominator `Q = D * det (r • M)`. A suitable `r`, such as
a power of `D` times other denominators, makes `r • M` and `r • y` polynomial in coordinates of
the data.

The numerators are written over any commutative `ℂ`-algebra, from the scalars `D` and
`d = det (r • M)`, the vectors `z`, `z̄`, `p`, the matrix `B` of the kept Hessian coordinates and
the column `X = cramer (r • M) (r • y)`, so that `ℂ`-algebra maps, such as evaluations of
polynomials, commute with them (`map_badParameterNumerator`). With
`A' = d • B + (X in the k-th column and row)` (`clearedBadParameterHessian`), which is `d` times
the holomorphic Hessian of the solution, and
`Vᵢ = d pᵢ - (∑ⱼ A'ᵢⱼ zⱼ - c z̄ᵢ ½ ∑ⱼₗ A'ⱼₗ zⱼ zₗ)` (`clearedBadParameterTarget`), the numerators
are `D Vᵢ + c z̄ᵢ ∑ⱼ zⱼ Vⱼ` for the linear coefficients (this is where the inverse
`1 + (c / D) • rankOne ℂ z̄ z̄` of the first equation goes), `D Xⱼ` for the coordinates
`s(k, j)` of the `k`-th column of the Hessian, and `D d wₑ` for the kept coordinates `e`.

## Main results

* `SymplecticGeometry.badParameterColumn_eq_inv_det_smul_cramer_smul`: for `r ≠ 0`, the column
  of the solution is `(det (r • M))⁻¹ • cramer (r • M) (r • y)`.
* `SymplecticGeometry.badParameterSolution_eq_badParameterNumerator_div`: if `D ≠ 0`,
  `det M ≠ 0` and `r ≠ 0`, each coordinate of `badParameterSolution` is
  `badParameterNumerator … e' / (D * det (r • M))`.
* `SymplecticGeometry.two_inv_mul_norm_pow_le_norm_mul_det_smul_badParameterMatrix`: near
  `z = 0`, `2⁻¹ ‖r‖ ^ card σ ≤ ‖D * det (r • M)‖`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open ComplexConjugate Matrix InnerProductSpace

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### The numerators over a `ℂ`-algebra -/

section Numerator

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- `d` times the holomorphic Hessian of the solution of the equations of bad parameters:
`d • B` plus the column `X` in the `k`-th column and the `k`-th row, where `X` is `d` times the
new `k`-th column. -/
noncomputable def clearedBadParameterHessian (k : σ) (d : R) (B : Matrix σ σ R) (X : σ → R) :
    Matrix σ σ R :=
  of fun i j ↦ d * B i j + ((if j = k then X i else 0) + (if i = k then X j else 0))

omit [Fintype σ] [Algebra ℂ R] in
theorem clearedBadParameterHessian_apply (k : σ) (d : R) (B : Matrix σ σ R) (X : σ → R)
    (i j : σ) :
    clearedBadParameterHessian k d B X i j =
      d * B i j + ((if j = k then X i else 0) + (if i = k then X j else 0)) := (rfl)

/-- `d` times the vector `p - A z + c z̄ ½ zᵀ A z` to which the inverse of the first equation of
bad parameters is applied, with `A' = d • A` the matrix `clearedBadParameterHessian k d B X`:
`Vᵢ = d pᵢ - (∑ⱼ A'ᵢⱼ zⱼ - c z̄ᵢ ½ ∑ⱼₗ A'ⱼₗ zⱼ zₗ)`. -/
noncomputable def clearedBadParameterTarget (c : ℂ) (k : σ) (d : R) (z zbar p : σ → R)
    (B : Matrix σ σ R) (X : σ → R) : σ → R :=
  fun i ↦ d * p i - (∑ j, clearedBadParameterHessian k d B X i j * z j -
    c • (zbar i * (2⁻¹ : ℂ) • ∑ j, ∑ l, clearedBadParameterHessian k d B X j l * z j * z l))

theorem clearedBadParameterTarget_apply (c : ℂ) (k : σ) (d : R) (z zbar p : σ → R)
    (B : Matrix σ σ R) (X : σ → R) (i : σ) :
    clearedBadParameterTarget c k d z zbar p B X i =
      d * p i - (∑ j, clearedBadParameterHessian k d B X i j * z j -
        c • (zbar i * (2⁻¹ : ℂ) • ∑ j, ∑ l,
          clearedBadParameterHessian k d B X j l * z j * z l)) := (rfl)

/-- The numerators of the coordinates of the solution of the equations of bad parameters, for
the common denominator `D * d`: with `V = clearedBadParameterTarget c k d z zbar p B X`, they are
`D Vᵢ + c z̄ᵢ ∑ⱼ zⱼ Vⱼ` for the linear coefficients, `D` times the coordinate of `X` for the
coordinates `e` of the Hessian with `k ∈ e`, and `D d wₑ` for those with `k ∉ e`. -/
noncomputable def badParameterNumerator (c : ℂ) (k : σ) (D d : R) (z zbar p : σ → R)
    (B : Matrix σ σ R) (X : σ → R) (w : Sym2 σ → R) : σ ⊕ Sym2 σ → R
  | .inl i => D * clearedBadParameterTarget c k d z zbar p B X i +
      c • (zbar i * ∑ j, z j * clearedBadParameterTarget c k d z zbar p B X j)
  | .inr e => if h : k ∈ e then D * X (Sym2.Mem.other h) else D * d * w e

theorem badParameterNumerator_inl (c : ℂ) (k : σ) (D d : R) (z zbar p : σ → R)
    (B : Matrix σ σ R) (X : σ → R) (w : Sym2 σ → R) (i : σ) :
    badParameterNumerator c k D d z zbar p B X w (.inl i) =
      D * clearedBadParameterTarget c k d z zbar p B X i +
        c • (zbar i * ∑ j, z j * clearedBadParameterTarget c k d z zbar p B X j) := (rfl)

theorem badParameterNumerator_inr_of_mem (c : ℂ) {k : σ} (D d : R) (z zbar p : σ → R)
    (B : Matrix σ σ R) (X : σ → R) (w : Sym2 σ → R) {e : Sym2 σ} (h : k ∈ e) :
    badParameterNumerator c k D d z zbar p B X w (.inr e) = D * X (Sym2.Mem.other h) := by
  simp only [badParameterNumerator, h, dite_true]

theorem badParameterNumerator_inr_of_notMem (c : ℂ) {k : σ} (D d : R) (z zbar p : σ → R)
    (B : Matrix σ σ R) (X : σ → R) (w : Sym2 σ → R) {e : Sym2 σ} (h : k ∉ e) :
    badParameterNumerator c k D d z zbar p B X w (.inr e) = D * d * w e := by
  simp only [badParameterNumerator, h, dite_false]

omit [Fintype σ] in
/-- A `ℂ`-algebra map commutes with `clearedBadParameterHessian`. -/
theorem map_clearedBadParameterHessian (f : R →ₐ[ℂ] S) (k : σ) (d : R)
    (B : Matrix σ σ R) (X : σ → R) (i j : σ) :
    f (clearedBadParameterHessian k d B X i j) =
      clearedBadParameterHessian k (f d) (B.map f) (f ∘ X) i j := by
  simp only [clearedBadParameterHessian_apply, map_add, map_mul, Matrix.map_apply,
    Function.comp_apply]
  split_ifs <;> simp

/-- A `ℂ`-algebra map commutes with `clearedBadParameterTarget`. -/
theorem map_clearedBadParameterTarget (f : R →ₐ[ℂ] S) (c : ℂ) (k : σ) (d : R)
    (z zbar p : σ → R) (B : Matrix σ σ R) (X : σ → R) (i : σ) :
    f (clearedBadParameterTarget c k d z zbar p B X i) =
      clearedBadParameterTarget c k (f d) (f ∘ z) (f ∘ zbar) (f ∘ p) (B.map f) (f ∘ X) i := by
  simp only [clearedBadParameterTarget_apply, map_sub, map_mul, map_sum, map_smul,
    map_clearedBadParameterHessian, Function.comp_apply]

/-- A `ℂ`-algebra map commutes with `badParameterNumerator`. -/
theorem map_badParameterNumerator (f : R →ₐ[ℂ] S) (c : ℂ) (k : σ) (D d : R)
    (z zbar p : σ → R) (B : Matrix σ σ R) (X : σ → R) (w : Sym2 σ → R) (e' : σ ⊕ Sym2 σ) :
    f (badParameterNumerator c k D d z zbar p B X w e') =
      badParameterNumerator c k (f D) (f d) (f ∘ z) (f ∘ zbar) (f ∘ p) (B.map f) (f ∘ X)
        (f ∘ w) e' := by
  rcases e' with i | e
  · simp only [badParameterNumerator_inl, map_add, map_mul, map_sum, map_smul,
      map_clearedBadParameterTarget, Function.comp_apply]
  · by_cases h : k ∈ e
    · simp [badParameterNumerator_inr_of_mem _ _ _ _ _ _ _ _ _ h]
    · simp [badParameterNumerator_inr_of_notMem _ _ _ _ _ _ _ _ _ h]

end Numerator

/-! ### The solution as a quotient -/

section Quotient

variable {c : ℝ} {z u : EuclideanSpace ℂ σ} {μ : ℂ} {k : σ}

/-- **The column of the solution with its denominators cleared.** For every nonzero `r : ℂ`, the
solution `badParameterColumn` of the second equation of bad parameters is
`(det (r • M))⁻¹ • cramer (r • M) (r • y)`, with `M = badParameterMatrix c z u μ k` and
`y = q - badParameterConst c z u μ p B` its right side, where `B` is the holomorphic Hessian of
`w` with its `k`-th row and column replaced by zero. -/
theorem badParameterColumn_eq_inv_det_smul_cramer_smul {r : ℂ} (hr : r ≠ 0)
    (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    badParameterColumn c z u μ k p q w =
      (r • badParameterMatrix c z u μ k).det⁻¹ • cramer (r • badParameterMatrix c z u μ k)
        (r • (q - badParameterConst c z u μ p
          (of fun i j ↦ if i = k ∨ j = k then 0 else quadraticPerturbationMatrix w i j))) := by
  rw [badParameterColumn_def, inv_det_smul_cramer_smul_smul _ _ hr]

/-- **The solution of the equations of bad parameters as a quotient.** If `D = 1 - c ‖z‖ ^ 2`
and `det M`, `M = badParameterMatrix c z u μ k`, are nonzero, then for every nonzero `r : ℂ`,
each coordinate of `badParameterSolution c z u μ k p q w` is the quotient of
`badParameterNumerator` by `D * det (r • M)`, the numerator being taken at `D`, `det (r • M)`,
`z`, `z̄`, `p`, the Hessian `B` of `w` with its `k`-th row and column replaced by zero, the
column `cramer (r • M) (r • (q - badParameterConst c z u μ p B))` and the coordinates of `w` in
the Hessian. -/
theorem badParameterSolution_eq_badParameterNumerator_div (hz : c * ‖z‖ ^ 2 ≠ 1)
    (hdet : (badParameterMatrix c z u μ k).det ≠ 0) {r : ℂ} (hr : r ≠ 0)
    (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (e' : σ ⊕ Sym2 σ) :
    badParameterSolution c z u μ k p q w e' =
      badParameterNumerator (c : ℂ) k (1 - c * ‖z‖ ^ 2 : ℂ) (r • badParameterMatrix c z u μ k).det
          (fun j ↦ z j) (fun j ↦ conj (z j)) (fun j ↦ p j)
          (of fun i j ↦ if i = k ∨ j = k then 0 else quadraticPerturbationMatrix w i j)
          (cramer (r • badParameterMatrix c z u μ k)
            (r • (q - badParameterConst c z u μ p
              (of fun i j ↦ if i = k ∨ j = k then 0 else quadraticPerturbationMatrix w i j))))
          (fun e ↦ w (.inr e)) e' /
        ((1 - c * ‖z‖ ^ 2 : ℂ) * (r • badParameterMatrix c z u μ k).det) := by
  set M := badParameterMatrix c z u μ k
  set B : Matrix σ σ ℂ :=
    of fun i j ↦ if i = k ∨ j = k then 0 else quadraticPerturbationMatrix w i j
  set D : ℂ := 1 - c * ‖z‖ ^ 2 with hD_def
  set d := (r • M).det with hd_def
  set X := cramer (r • M) (r • (q - badParameterConst c z u μ p B))
  have hD : D ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hz.symm)
  have hd : d ≠ 0 := by rw [hd_def, det_smul]; exact mul_ne_zero (pow_ne_zero _ hr) hdet
  have hx : badParameterColumn c z u μ k p q w = d⁻¹ • X :=
    badParameterColumn_eq_inv_det_smul_cramer_smul hr p q w
  rcases e' with i | e
  · rw [badParameterNumerator_inl]
    have hA (i j : σ) : (if i = k ∨ j = k then 0 else quadraticPerturbationMatrix w i j) +
        ((if j = k then d⁻¹ * X i else 0) + if i = k then d⁻¹ * X j else 0) =
          d⁻¹ * clearedBadParameterHessian k d B X i j := by
      rw [clearedBadParameterHessian_apply]
      simp only [B, of_apply]
      split_ifs <;> field_simp <;> ring
    have hv (i : σ) : p i - (∑ j, d⁻¹ * clearedBadParameterHessian k d B X i j * z j -
        c * conj (z i) * (2⁻¹ * ∑ j, ∑ l, d⁻¹ * clearedBadParameterHessian k d B X j l *
          z j * z l)) =
        d⁻¹ * clearedBadParameterTarget c k d (fun j ↦ z j) (fun j ↦ conj (z j))
          (fun j ↦ p j) B X i := by
      rw [clearedBadParameterTarget_apply]
      simp only [mul_assoc, ← Finset.mul_sum, smul_eq_mul]
      field_simp
    rw [badParameterSolution_apply_inl]
    simp only [quadraticPerturbationMatrix_badParameterSolution_apply, hx, Pi.smul_apply,
      smul_eq_mul, hA, hv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, rankOne_apply,
      PiLp.inner_apply]
    set V := clearedBadParameterTarget c k d (fun j ↦ z j) (fun j ↦ conj (z j)) (fun j ↦ p j) B X
    have hs : ∑ x, d⁻¹ * V x * z x = d⁻¹ * ∑ x, z x * V x := by
      rw [Finset.mul_sum]
      exact Fintype.sum_congr _ _ fun x ↦ by ring
    simp only [PiLp.add_apply, PiLp.smul_apply, one_apply_eq_self,
      RCLike.inner_apply, Complex.conj_conj, smul_eq_mul, hs]
    push_cast
    rw [← hD_def]
    field_simp
  · by_cases h : k ∈ e
    · rw [badParameterNumerator_inr_of_mem _ _ _ _ _ _ _ _ _ h]
      have := badParameterSolution_apply_inr_mk_left c z u μ k p q w (Sym2.Mem.other h)
      rw [Sym2.other_spec h, hx] at this
      rw [this, Pi.smul_apply, smul_eq_mul]
      field_simp
    · rw [badParameterSolution_apply_inr_of_notMem _ _ _ _ _ _ _ h,
        badParameterNumerator_inr_of_notMem _ _ _ _ _ _ _ _ _ h]
      field_simp

/-- **The denominator is bounded below near `0`.** If `4 (card σ + 1) (|c| + 1) ‖z‖ ≤ 1`,
`u k = 1`, `‖uⱼ‖ ≤ 1` for all `j` and `‖μ‖ ≤ 1`, then for every `r : ℂ`,
`2⁻¹ ‖r‖ ^ card σ ≤ ‖(1 - c ‖z‖ ^ 2) det (r • badParameterMatrix c z u μ k)‖`. -/
theorem two_inv_mul_norm_pow_le_norm_mul_det_smul_badParameterMatrix
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1) (hk : u k = 1) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hμ : ‖μ‖ ≤ 1) (r : ℂ) :
    2⁻¹ * ‖r‖ ^ Fintype.card σ ≤
      ‖(1 - c * ‖z‖ ^ 2 : ℂ) * (r • badParameterMatrix c z u μ k).det‖ := by
  have hD :=
    two_inv_le_norm_one_sub_mul_norm_sq (abs_mul_norm_sq_le_and_norm_le_of_four_mul_le hz).1
  have hM := one_le_norm_det_badParameterMatrix hz hk hu hμ
  rw [det_smul, norm_mul, norm_mul, norm_pow]
  calc 2⁻¹ * ‖r‖ ^ Fintype.card σ = 2⁻¹ * (‖r‖ ^ Fintype.card σ * 1) := by rw [mul_one]
    _ ≤ _ := by gcongr

end Quotient

end SymplecticGeometry

end
