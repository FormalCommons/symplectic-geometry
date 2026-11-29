/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Sum
import TauCeti.Algebra.Lie.Symplectic.Basic

/-!
# Symplectic direct sums and the symplectic Lie algebra

Tau Ceti's `Matrix.symplecticSum A B` is the block-diagonal matrix with blocks `A` and `B`, read
in the coordinates `(n ⊕ m) ⊕ (n ⊕ m)`. This file shows that it is additive and compatible with
scalars, and that it maps the product of the symplectic Lie algebras
`LieAlgebra.Symplectic.sp n R` and `LieAlgebra.Symplectic.sp m R` into
`LieAlgebra.Symplectic.sp (n ⊕ m) R`. It also gives the simplest elements of `sp n R`: the
block-diagonal matrices `fromBlocks D 0 0 (-Dᵀ)`.

## Main results

* `Matrix.symplecticSum_add`, `Matrix.symplecticSum_neg`, `Matrix.symplecticSum_sub`,
  `Matrix.symplecticSum_smul`: `symplecticSum` is linear in the pair of blocks.
* `Matrix.symplecticSum_mem_sp`: the symplectic direct sum of elements of `sp` lies in `sp`.
* `Matrix.fromBlocks_neg_transpose_mem_sp`: `fromBlocks D 0 0 (-Dᵀ)` lies in `sp`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.1.
-/

public section

namespace Matrix

variable {n m R : Type*}

/-- The symplectic direct sum is additive in the pair of blocks. -/
@[simp]
theorem symplecticSum_add [AddZeroClass R] (A A' : Matrix (n ⊕ n) (n ⊕ n) R)
    (B B' : Matrix (m ⊕ m) (m ⊕ m) R) :
    symplecticSum (A + A') (B + B') = symplecticSum A B + symplecticSum A' B' := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [symplecticSum_def, Equiv.sumSumSumComm]

/-- The symplectic direct sum commutes with negation. -/
@[simp]
theorem symplecticSum_neg [SubtractionMonoid R] (A : Matrix (n ⊕ n) (n ⊕ n) R)
    (B : Matrix (m ⊕ m) (m ⊕ m) R) : symplecticSum (-A) (-B) = -symplecticSum A B := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [symplecticSum_def, Equiv.sumSumSumComm]

/-- The symplectic direct sum commutes with subtraction. -/
@[simp]
theorem symplecticSum_sub [SubtractionMonoid R] (A A' : Matrix (n ⊕ n) (n ⊕ n) R)
    (B B' : Matrix (m ⊕ m) (m ⊕ m) R) :
    symplecticSum (A - A') (B - B') = symplecticSum A B - symplecticSum A' B' := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [symplecticSum_def, Equiv.sumSumSumComm]

/-- The symplectic direct sum commutes with scalar multiplication. -/
@[simp]
theorem symplecticSum_smul {S : Type*} [Zero R] [SMulZeroClass S R] (c : S)
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    symplecticSum (c • A) (c • B) = c • symplecticSum A B := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [symplecticSum_def, Equiv.sumSumSumComm]

variable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]

/-- The symplectic direct sum of an element of `sp n R` and an element of `sp m R` lies in
`sp (n ⊕ m) R`. -/
theorem symplecticSum_mem_sp {A : Matrix (n ⊕ n) (n ⊕ n) R} {B : Matrix (m ⊕ m) (m ⊕ m) R}
    (hA : A ∈ LieAlgebra.Symplectic.sp n R) (hB : B ∈ LieAlgebra.Symplectic.sp m R) :
    symplecticSum A B ∈ LieAlgebra.Symplectic.sp (n ⊕ m) R := by
  rw [LieAlgebra.Symplectic.mem_sp] at hA hB ⊢
  rw [← symplecticSum_J, symplecticSum_transpose, ← symplecticSum_mul, hA, hB, symplecticSum_neg,
    symplecticSum_mul]

/-- For every square matrix `D`, the block-diagonal matrix `fromBlocks D 0 0 (-Dᵀ)` lies in the
symplectic Lie algebra `sp n R`. -/
theorem fromBlocks_neg_transpose_mem_sp (D : Matrix n n R) :
    fromBlocks D 0 0 (-Dᵀ) ∈ LieAlgebra.Symplectic.sp n R := by
  simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]

end Matrix

end
