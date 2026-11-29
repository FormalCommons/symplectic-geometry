/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# Matrices acting on vectors

* `Matrix.mulVec_injective_of_mul_eq_one`: a (possibly rectangular) matrix `A` with a left
  inverse, `B * A = 1`, acts injectively on vectors. Mathlib's
  `Matrix.mulVec_injective_of_isUnit`, in `Mathlib/Data/Matrix/Mul.lean`, is the case of a
  square invertible matrix.
* `Matrix.mulVec_surjective_iff_of_mul_eq_mul`: scaling the rows and the
  columns of a (possibly rectangular) matrix by units, `B i j * a j = b i * A i j`, does
  not change whether it acts surjectively on vectors.
* `Matrix.one_sub_vecMulVec_single_apply_self`, `Matrix.one_sub_vecMulVec_single_mulVec`,
  `Matrix.transpose_one_sub_vecMulVec_single_mul_mul_congr`: for `P = 1 - u eₐᵀ` with `u a = 1`,
  row `a` of `P` vanishes, `P u = 0`, and so `Pᵀ X P` only depends on the entries of `X` off row
  and column `a`.
-/

public section

open Function

namespace Matrix

variable {l m R : Type*} [Fintype l] [Fintype m]

/-- A matrix with a left inverse acts injectively on vectors: `A.mulVec` is injective. -/
theorem mulVec_injective_of_mul_eq_one [Semiring R] [DecidableEq m] {A : Matrix l m R}
    {B : Matrix m l R} (h : B * A = 1) : Injective A.mulVec := fun z w hzw ↦ by
  simpa [mulVec_mulVec, h] using congrArg (B *ᵥ ·) hzw

omit [Fintype l] in
/-- If `B i j * a j = b i * A i j` for all entries, with `a` and `b` units, that is, if `B` is
`A` with row `i` multiplied by `b i` and column `j` by the inverse of `a j`, then `B` acts
surjectively on vectors if and only if `A` does. -/
theorem mulVec_surjective_iff_of_mul_eq_mul [Semiring R] {A B : Matrix l m R} {a : m → R}
    {b : l → R} (ha : IsUnit a) (hb : IsUnit b) (h : ∀ i j, B i j * a j = b i * A i j) :
    Surjective B.mulVec ↔ Surjective A.mulVec := by
  have e : B.mulVec ∘ (a * ·) = (b * ·) ∘ A.mulVec := funext fun x ↦ funext fun i ↦ by
    simp [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, h]
  rw [← Surjective.of_comp_iff _ (IsUnit.isUnit_iff_mulLeft_bijective.mp ha).surjective, e,
    Surjective.of_comp_iff' (IsUnit.isUnit_iff_mulLeft_bijective.mp hb)]

section OneSubVecMulVecSingle

variable {n R : Type*} [CommRing R] [DecidableEq n] {a : n} {u : n → R}

/-- Row `a` of `1 - u eₐᵀ` vanishes when `u a = 1`. -/
theorem one_sub_vecMulVec_single_apply_self (hu : u a = 1) (j : n) :
    (1 - vecMulVec u (Pi.single a 1) : Matrix n n R) a j = 0 := by
  by_cases h : j = a
  · subst h; simp [vecMulVec_apply, hu]
  · simp [vecMulVec_apply, hu, h, Ne.symm h]

variable [Fintype n]

/-- `u` lies in the kernel of `1 - u eₐᵀ` when `u a = 1`. -/
theorem one_sub_vecMulVec_single_mulVec (hu : u a = 1) :
    (1 - vecMulVec u (Pi.single a 1) : Matrix n n R) *ᵥ u = 0 := by
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, single_dotProduct, one_mul, hu,
    MulOpposite.op_one, one_smul, sub_self]

/-- For `P = 1 - u eₐᵀ` with `u a = 1`, the matrix `Pᵀ X P` only depends on the entries of `X` off
row and column `a`. -/
theorem transpose_one_sub_vecMulVec_single_mul_mul_congr (hu : u a = 1) {X Y : Matrix n n R}
    (h : ∀ i j, i ≠ a → j ≠ a → X i j = Y i j) :
    (1 - vecMulVec u (Pi.single a 1))ᵀ * X * (1 - vecMulVec u (Pi.single a 1)) =
      (1 - vecMulVec u (Pi.single a 1))ᵀ * Y * (1 - vecMulVec u (Pi.single a 1)) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, transpose_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l = a
  · rw [hl, one_sub_vecMulVec_single_apply_self hu, mul_zero, mul_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = a
  · rw [hk, one_sub_vecMulVec_single_apply_self hu, zero_mul, zero_mul]
  rw [h k l hk hl]

end OneSubVecMulVecSingle

end Matrix

end
