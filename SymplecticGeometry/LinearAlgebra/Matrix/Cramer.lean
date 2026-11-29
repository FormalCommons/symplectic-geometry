/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Entrywise bounds for Cramer's rule

If the entries of a square matrix `A` of size `n` have absolute value at most `x` and those of a
vector `b` at most `y`, then each entry of `cramer A b` has absolute value at most
`n! * (y * x ^ (n - 1))`. The entry `cramer A b i` is the determinant of `A` with its `i`-th
column replaced by `b`, so this is the column form of the factorial determinant bound
`Matrix.abv_det_le_factorial_prod'` of Tau Ceti, with the bound `y` on one column and `x` on the
others.

For a field, `Matrix.mulVec_cramer` then shows that `(det A)⁻¹ • cramer A b` solves `A x = b`
when `det A ≠ 0`; multiplying `A` and `b` by the same nonzero scalar does not change it.

## Main results

* `Matrix.abv_cramer_apply_le`: the bound above.
* `Matrix.norm_cramer_apply_le`: the same bound for the norm of a normed field.
* `Matrix.mulVec_inv_det_smul_cramer`: Cramer's rule in the form `A ((det A)⁻¹ • cramer A b) = b`.
* `Matrix.cramer_smul_smul`: over any commutative ring, scaling `A` and `b` by `r` scales
  `cramer A b` by `r ^ n`.
* `Matrix.inv_det_smul_cramer_smul_smul`: over a field, this solution does not change when `A`
  and `b` are both multiplied by the same nonzero scalar.
* `RingHom.map_cramer`, `AlgHom.map_cramer`: ring and algebra homomorphisms commute with
  `cramer`.
-/

public section

namespace Matrix

variable {R S : Type*} [CommRing R] [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If the entries of `A` have absolute value at most `x` and those of `b` at most `y`, then
each entry of `cramer A b` has absolute value at most `n! * (y * x ^ (n - 1))`, where `n` is the
size of `A`. -/
theorem abv_cramer_apply_le {A : Matrix n n R} {b : n → R} {abv : AbsoluteValue R S} {x y : S}
    (hA : ∀ i j, abv (A i j) ≤ x) (hb : ∀ j, abv (b j) ≤ y) (i : n) :
    abv (cramer A b i) ≤ (Fintype.card n).factorial * (y * x ^ (Fintype.card n - 1)) := by
  rw [cramer_apply]
  refine (abv_det_le_factorial_prod' _ abv (b := Function.update (fun _ ↦ x) i y)
    fun l j ↦ ?_).trans_eq ?_
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hb l
    · simpa [updateCol_ne hj, hj] using hA l j
  · rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const,
      Finset.card_sdiff_of_subset (by simp), Finset.card_singleton, Finset.card_univ]

/-- If the entries of `A` have norm at most `x` and those of `b` at most `y`, then each entry of
`cramer A b` has norm at most `n! * (y * x ^ (n - 1))`, where `n` is the size of `A`. -/
theorem norm_cramer_apply_le {K : Type*} [NormedField K] {A : Matrix n n K} {b : n → K} {x y : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ x) (hb : ∀ j, ‖b j‖ ≤ y) (i : n) :
    ‖cramer A b i‖ ≤ (Fintype.card n).factorial * (y * x ^ (Fintype.card n - 1)) := by
  simpa [NormedField.toAbsoluteValue_apply] using
    abv_cramer_apply_le (abv := NormedField.toAbsoluteValue K) hA hb i

/-- **Cramer's rule.** If `det A ≠ 0`, then `x = (det A)⁻¹ • cramer A b` solves `A x = b`. -/
theorem mulVec_inv_det_smul_cramer {K : Type*} [Field K] (A : Matrix n n K) (b : n → K)
    (h : A.det ≠ 0) : A *ᵥ (A.det⁻¹ • cramer A b) = b := by
  rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- Multiplying both `A` and `b` by the same scalar `r` multiplies `cramer A b` by `r ^ n`,
where `n` is the size of `A`. -/
theorem cramer_smul_smul (A : Matrix n n R) (b : n → R) (r : R) :
    cramer (r • A) (r • b) = r ^ Fintype.card n • cramer A b := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  rw [cramer_smul, LinearMap.smul_apply, map_smul, smul_smul, ← pow_succ,
    Nat.sub_add_cancel Fintype.card_pos]

/-- Multiplying both `A` and `b` by the same nonzero scalar `r` does not change
`(det A)⁻¹ • cramer A b`. -/
theorem inv_det_smul_cramer_smul_smul {K : Type*} [Field K] (A : Matrix n n K) (b : n → K)
    {r : K} (hr : r ≠ 0) : (r • A).det⁻¹ • cramer (r • A) (r • b) = A.det⁻¹ • cramer A b := by
  rw [cramer_smul_smul, det_smul, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero _ hr), one_mul]

/-- A ring homomorphism commutes with `cramer`. -/
theorem _root_.RingHom.map_cramer {T : Type*} [CommRing T] (f : R →+* T) (A : Matrix n n R)
    (b : n → R) (i : n) : f (cramer A b i) = cramer (f.mapMatrix A) (f ∘ b) i := by
  rw [cramer_apply, cramer_apply, f.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    map_updateCol]

/-- An algebra homomorphism commutes with `cramer`. -/
theorem _root_.AlgHom.map_cramer {A₀ T : Type*} [CommSemiring A₀] [Algebra A₀ R] [CommRing T]
    [Algebra A₀ T] (f : R →ₐ[A₀] T) (A : Matrix n n R) (b : n → R) (i : n) :
    f (cramer A b i) = cramer (f.mapMatrix A) (f ∘ b) i :=
  f.toRingHom.map_cramer A b i

end Matrix

end
