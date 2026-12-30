/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Transvections preserve orientations

For a linear form `f` and a vector `v` with `f v = 0`, Mathlib's `LinearEquiv.transvection` is the
linear equivalence `x ↦ x + f x • v`, whose determinant is one
(`LinearEquiv.transvection.det_eq_one`). This file states the consequence for orientations: on a
finite-dimensional space over an ordered field, a transvection carries every orientation, indexed
by a type with as many elements as the dimension, to itself (`Orientation.map_transvection`).

In particular, subtracting from every vector `B j` of a basis but one, `B i`, the multiple
`(φ (B j) / φ (B i)) • B i` that puts it in the kernel of a linear form `φ` with `φ (B i) ≠ 0`
gives a basis with the same orientation
(`Module.Basis.exists_coe_eq_sub_div_smul_and_orientation_eq`): this is the transvection
`x ↦ x + f x • B i` for `f = B.coord i - (φ (B i))⁻¹ • φ`.
-/

public section

namespace Orientation

open Module

variable {R M : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [FiniteDimensional R M] {ι : Type*} [Fintype ι]

/-- A transvection `x ↦ x + f x • v`, with `f v = 0`, carries each orientation of a
finite-dimensional space to itself, for an index type with as many elements as the
dimension. -/
theorem map_transvection (h : Fintype.card ι = finrank R M) {f : Dual R M} {v : M}
    (hfv : f v = 0) (o : Orientation R M ι) :
    map ι (LinearEquiv.transvection hfv) o = o := by
  rw [map_eq_iff_det_pos _ _ h, LinearEquiv.transvection.coe_toLinearMap,
    LinearMap.transvection.det, hfv, add_zero]
  exact one_pos

end Orientation

namespace Module.Basis

variable {R M : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Projecting a basis along one of its vectors.** Let `φ` be a linear form and `B i` a vector
of the basis `B` with `φ (B i) ≠ 0`. Keeping `B i` and replacing every other `B j` by
`B j - (φ (B j) / φ (B i)) • B i`, its projection onto the kernel of `φ` along `B i`, gives a
basis with the same orientation as `B`. -/
theorem exists_coe_eq_sub_div_smul_and_orientation_eq (B : Basis ι R M) (φ : Dual R M) {i : ι}
    (hi : φ (B i) ≠ 0) :
    ∃ B' : Basis ι R M, B' i = B i ∧ (∀ j, j ≠ i → B' j = B j - (φ (B j) / φ (B i)) • B i) ∧
      B'.orientation = B.orientation := by
  have := B.finiteDimensional_of_finite
  have hf : (B.coord i - (φ (B i))⁻¹ • φ) (B i) = 0 := by simp [hi]
  refine ⟨B.map (LinearEquiv.transvection hf), ?_, fun j hj ↦ ?_, ?_⟩
  · rw [map_apply, LinearEquiv.transvection.apply, hf, zero_smul, add_zero]
  · rw [map_apply, LinearEquiv.transvection.apply, sub_eq_add_neg (B j), ← neg_smul]
    congr 2
    simp [hj, div_eq_inv_mul]
  · rw [orientation_map, Orientation.map_transvection (finrank_eq_card_basis B).symm]

end Module.Basis

end
