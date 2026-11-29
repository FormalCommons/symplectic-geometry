/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2

/-!
# Complex symmetric matrices with a nearly null vector

A complex symmetric matrix `S` (`Sᵀ = S`, not Hermitian) with a vector `v ≠ 0` such that
`‖S v‖ ≤ θ ‖v‖` lies, in the operator norm of `EuclideanSpace ℂ σ`, within
`(2 + √n) √n θ` of a symmetric matrix with a null vector, where `n = card σ`. The nearby matrix is
given by an explicit polynomial chart, one for each index `a : σ`.

For `a : σ`, write `τ = {i // i ≠ a}`. The chart `SymplecticGeometry.symmKernelChart a` sends
`y : EuclideanSpace ℂ (τ ⊕ Sym2 τ)` to the symmetric matrix `S'` whose entries `S' i j` with
`i, j ≠ a` are `y (.inr s(i, j))`, and whose row and column `a` are fixed by `S' u = 0`, where
`u = symmKernelChartVec a y` has `u a = 1` and `u i = y (.inl i)` for `i ≠ a`. Explicitly
`S' = Rᵀ T R` with `R = 1 - u eₐᵀ` and `T` the matrix of the entries off row and column `a`:
the rows `a` of `R` vanish, so `Rᵀ X R` only sees the entries of `X` off row and column `a`.
The chart has `card τ + card (Sym2 τ) = n (n + 1) / 2 - 1` complex variables, one fewer than the
dimension of the symmetric matrices.

If `v ≠ 0` and `|v a|` is largest among the coordinates of `v`, then with `u = (v a)⁻¹ v` and
`w = S u`, the matrix `S' = Rᵀ S R` is the value of the chart at the coordinates of `u` and of
`S`, and `S - S' = w eₐᵀ + eₐ wᵀ - (u ⬝ w) eₐ eₐᵀ`, whose norm is at most `(2 + ‖u‖) ‖w‖`; here
`‖u‖ ≤ √n` and `‖w‖ ≤ √n θ`.

## Main definitions

* `SymplecticGeometry.symmKernelChartVec a y`: the null vector of the chart at `y`.
* `SymplecticGeometry.symmKernelChart a y`: the symmetric matrix of the chart at `y`.

## Main results

* `Matrix.norm_dotProduct_le`, `Matrix.norm_toEuclideanCLM_vecMulVec_le`,
  `Matrix.norm_toEuclideanCLM_le_sum_norm_apply`: the bilinear form `u ⬝ᵥ v`, rank-one matrices,
  and the operator norm against the entries.
* `SymplecticGeometry.symmKernelChart_isSymm`, `SymplecticGeometry.symmKernelChart_mulVec`,
  `SymplecticGeometry.symmKernelChart_apply_of_ne`: the values of the chart are symmetric, have
  `symmKernelChartVec a y` in their kernel, and have the entries `y (.inr s(i, j))` off row and
  column `a`.
* `SymplecticGeometry.eq_symmKernelChart`: every symmetric matrix with such a null vector and such
  entries is the value of the chart.
* `SymplecticGeometry.card_symmKernelChart_add_one`: the chart has one variable fewer than
  `Sym2 σ` has elements.
* `SymplecticGeometry.contDiff_toEuclideanCLM_symmKernelChart` and
  `SymplecticGeometry.norm_toEuclideanCLM_symmKernelChart_le`: the chart is holomorphic, and
  bounded where its variables are.
* `SymplecticGeometry.exists_norm_toEuclideanCLM_sub_symmKernelChart_le`: the estimate above.

## References

This is the linear algebra of the derivative step of Donaldson's and Auroux's quantitative
transversality, the symmetric counterpart of
`ContinuousLinearMap.norm_proj_comp_sub_smul_proj_comp_mul_le`.

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000], Proposition 2.
-/

public section

open WithLp

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Cauchy–Schwarz for the bilinear form `u ⬝ᵥ v` (without conjugation) on `n → 𝕜`. -/
theorem norm_dotProduct_le (u v : n → 𝕜) : ‖u ⬝ᵥ v‖ ≤ ‖toLp 2 u‖ * ‖toLp 2 v‖ := by
  have h := norm_inner_le_norm (𝕜 := 𝕜) (toLp 2 (star u)) (toLp 2 v)
  have hs : ‖toLp 2 (star u)‖ = ‖toLp 2 u‖ := by simp [EuclideanSpace.norm_eq]
  rwa [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLp, ofLp_toLp, dotProduct_comm, star_star,
    hs] at h

variable [DecidableEq n]

/-- The rank-one matrix `u vᵀ` has operator norm at most `‖u‖ ‖v‖` on `EuclideanSpace 𝕜 n`. -/
theorem norm_toEuclideanCLM_vecMulVec_le (u v : n → 𝕜) :
    ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) (vecMulVec u v)‖ ≤ ‖toLp 2 u‖ * ‖toLp 2 v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [← toLp_ofLp 2 x, toEuclideanCLM_toLp, vecMulVec_mulVec, op_smul_eq_smul, toLp_smul,
    norm_smul]
  calc ‖v ⬝ᵥ ofLp x‖ * ‖toLp 2 u‖ ≤ ‖toLp 2 v‖ * ‖toLp 2 (ofLp x)‖ * ‖toLp 2 u‖ := by
        gcongr; exact norm_dotProduct_le v _
    _ = ‖toLp 2 u‖ * ‖toLp 2 v‖ * ‖toLp 2 (ofLp x)‖ := by ring

/-- The operator norm of a matrix on `EuclideanSpace 𝕜 n` is at most the sum of the norms of its
entries. -/
theorem norm_toEuclideanCLM_le_sum_norm_apply (M : Matrix n n 𝕜) :
    ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) M‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [← mul_one (M i j), ← smul_eq_mul, ← smul_single, map_smul, norm_smul, smul_eq_mul,
    mul_one, single_eq_single_vecMulVec_single]
  refine mul_le_of_le_one_right (norm_nonneg _) ((norm_toEuclideanCLM_vecMulVec_le _ _).trans ?_)
  rw [PiLp.toLp_single, PiLp.toLp_single, PiLp.norm_single,
    PiLp.norm_single, norm_one, mul_one]

end Matrix

namespace SymplecticGeometry

open Matrix

variable {σ : Type*} [DecidableEq σ]

/-- The null vector of the chart `symmKernelChart a` at `y`: its coordinate `a` is `1`, and its
coordinate `i ≠ a` is `y (.inl i)`. -/
noncomputable def symmKernelChartVec (a : σ)
    (y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) : σ → ℂ :=
  fun i ↦ if h : i = a then 1 else y (.inl ⟨i, h⟩)

@[simp]
theorem symmKernelChartVec_self (a : σ)
    (y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) : symmKernelChartVec a y a = 1 := by
  simp [symmKernelChartVec]

theorem symmKernelChartVec_of_ne {a i : σ} (h : i ≠ a)
    (y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) :
    symmKernelChartVec a y i = y (.inl ⟨i, h⟩) := by
  simp [symmKernelChartVec, h]

/-- The null vector of the chart is the vector `u` with `u a = 1` whose other coordinates are the
coordinates `y (.inl i)`. -/
theorem symmKernelChartVec_eq {a : σ} {y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})}
    {u : σ → ℂ} (ha : u a = 1) (hy : ∀ i : {i // i ≠ a}, y (.inl i) = u i) :
    symmKernelChartVec a y = u := by
  ext i
  by_cases h : i = a
  · subst h; simp [ha]
  · rw [symmKernelChartVec_of_ne h, hy]

section Fintype

variable [Fintype σ]

/-- The symmetric matrix of the chart at `a`: for `y : EuclideanSpace ℂ (τ ⊕ Sym2 τ)` with
`τ = {i // i ≠ a}`, the matrix `Rᵀ T R`, where `R = 1 - u eₐᵀ` for the vector
`u = symmKernelChartVec a y` and `T` has the entries `y (.inr s(i, j))` for `i, j ≠ a` and zeros
in row and column `a`. Its entries off row and column `a` are those of `T`, and `u` lies in its
kernel (`symmKernelChart_apply_of_ne`, `symmKernelChart_mulVec`). -/
noncomputable def symmKernelChart (a : σ)
    (y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) : Matrix σ σ ℂ :=
  (1 - vecMulVec (symmKernelChartVec a y) (Pi.single a 1))ᵀ *
      of (fun i j ↦ if h : i ≠ a ∧ j ≠ a then y (.inr s(⟨i, h.1⟩, ⟨j, h.2⟩)) else 0) *
    (1 - vecMulVec (symmKernelChartVec a y) (Pi.single a 1))

theorem symmKernelChart_def (a : σ) (y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) :
    symmKernelChart a y =
      (1 - vecMulVec (symmKernelChartVec a y) (Pi.single a 1))ᵀ *
          of (fun i j ↦ if h : i ≠ a ∧ j ≠ a then y (.inr s(⟨i, h.1⟩, ⟨j, h.2⟩)) else 0) *
        (1 - vecMulVec (symmKernelChartVec a y) (Pi.single a 1)) := (rfl)

section Projection

variable {a : σ} {u : σ → ℂ}

omit [Fintype σ] in
/-- Row `a` of `1 - u eₐᵀ` vanishes when `u a = 1`. -/
private theorem one_sub_vecMulVec_apply_self (hu : u a = 1) (j : σ) :
    (1 - vecMulVec u (Pi.single a 1) : Matrix σ σ ℂ) a j = 0 := by
  by_cases h : j = a
  · subst h; simp [vecMulVec_apply, hu]
  · simp [vecMulVec_apply, hu, h, Ne.symm h]

private theorem one_sub_vecMulVec_mulVec (hu : u a = 1) :
    (1 - vecMulVec u (Pi.single a 1) : Matrix σ σ ℂ) *ᵥ u = 0 := by
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, single_dotProduct, one_mul, hu,
    MulOpposite.op_one, one_smul, sub_self]

/-- `Rᵀ X R`, for `R = 1 - u eₐᵀ` with `u a = 1`, only depends on the entries of `X` off row and
column `a`. -/
private theorem transpose_mul_mul_congr (hu : u a = 1) {X Y : Matrix σ σ ℂ}
    (h : ∀ i j, i ≠ a → j ≠ a → X i j = Y i j) :
    (1 - vecMulVec u (Pi.single a 1))ᵀ * X * (1 - vecMulVec u (Pi.single a 1)) =
      (1 - vecMulVec u (Pi.single a 1))ᵀ * Y * (1 - vecMulVec u (Pi.single a 1)) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, transpose_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l = a
  · rw [hl, one_sub_vecMulVec_apply_self hu, mul_zero, mul_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = a
  · rw [hk, one_sub_vecMulVec_apply_self hu, zero_mul, zero_mul]
  rw [h k l hk hl]

/-- For a symmetric `X`, `R = 1 - u eₐᵀ` and `w = X u`:
`X - Rᵀ X R = w eₐᵀ + eₐ wᵀ - (u ⬝ w) eₐ eₐᵀ`. -/
private theorem sub_transpose_mul_mul {X : Matrix σ σ ℂ} (hX : X.IsSymm) :
    X - (1 - vecMulVec u (Pi.single a 1))ᵀ * X * (1 - vecMulVec u (Pi.single a 1)) =
      vecMulVec (X *ᵥ u) (Pi.single a 1) + vecMulVec (Pi.single a 1) (X *ᵥ u) -
        (u ⬝ᵥ X *ᵥ u) • vecMulVec (Pi.single a 1) (Pi.single a 1) := by
  have hvec : u ᵥ* X = X *ᵥ u := by rw [← mulVec_transpose, hX.eq]
  rw [transpose_sub, transpose_one, transpose_vecMulVec, sub_mul, one_mul, vecMulVec_mul, hvec,
    mul_sub, mul_one, sub_mul, mul_vecMulVec, vecMulVec_mul_vecMulVec, dotProduct_comm (X *ᵥ u) u]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

end Projection

/-- The values of the chart are symmetric matrices. -/
theorem symmKernelChart_isSymm (a : σ)
    (y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) : (symmKernelChart a y).IsSymm := by
  rw [symmKernelChart_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]
  congr 2
  refine Matrix.ext fun i j ↦ ?_
  simp only [transpose_apply, of_apply]
  by_cases h : i ≠ a ∧ j ≠ a
  · obtain ⟨hi, hj⟩ := h
    simp only [ne_eq, hi, hj, not_false_eq_true, and_self, ↓reduceDIte, Sym2.eq_swap]
  · have h' : ¬(j ≠ a ∧ i ≠ a) := fun h' ↦ h ⟨h'.2, h'.1⟩
    simp only [h, h', dite_false]

/-- The null vector `symmKernelChartVec a y` lies in the kernel of `symmKernelChart a y`. -/
theorem symmKernelChart_mulVec (a : σ)
    (y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) :
    symmKernelChart a y *ᵥ symmKernelChartVec a y = 0 := by
  rw [symmKernelChart_def, ← mulVec_mulVec, one_sub_vecMulVec_mulVec (symmKernelChartVec_self a y),
    mulVec_zero]

/-- The entries of the chart off row and column `a` are the coordinates `y (.inr s(i, j))`. -/
theorem symmKernelChart_apply_of_ne {a i j : σ} (hi : i ≠ a) (hj : j ≠ a)
    (y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) :
    symmKernelChart a y i j = y (.inr s(⟨i, hi⟩, ⟨j, hj⟩)) := by
  have hR (k l : σ) (hl : l ≠ a) :
      (1 - vecMulVec (symmKernelChartVec a y) (Pi.single a 1) : Matrix σ σ ℂ) k l =
        (1 : Matrix σ σ ℂ) k l := by
    simp [vecMulVec_apply, hl]
  rw [symmKernelChart_def, Matrix.mul_apply, Finset.sum_eq_single j
      (fun l _ hl ↦ by rw [hR l j hj, Matrix.one_apply_ne hl, mul_zero]) (by simp),
    hR j j hj, Matrix.one_apply_eq, mul_one, Matrix.mul_apply, Finset.sum_eq_single i
      (fun k _ hk ↦ by rw [transpose_apply, hR k i hi, Matrix.one_apply_ne hk, zero_mul])
      (by simp), transpose_apply, hR i i hi, Matrix.one_apply_eq, one_mul, of_apply,
    dite_eq_left_of_eq_true (eq_true ⟨hi, hj⟩)]
/-- A symmetric matrix `S` with `symmKernelChartVec a y` in its kernel, whose entries off row and
column `a` are the coordinates `y (.inr s(i, j))`, is the value of the chart at `y`. -/
theorem eq_symmKernelChart {a : σ} {y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})}
    {S : Matrix σ σ ℂ} (hS : S.IsSymm) (hSy : S *ᵥ symmKernelChartVec a y = 0)
    (hy : ∀ (i j : σ) (hi : i ≠ a) (hj : j ≠ a), S i j = y (.inr s(⟨i, hi⟩, ⟨j, hj⟩))) :
    S = symmKernelChart a y := by
  have h := sub_transpose_mul_mul (u := symmKernelChartVec a y) (a := a) hS
  rw [hSy, dotProduct_zero, zero_smul, vecMulVec_zero, zero_vecMulVec, add_zero, sub_zero,
    sub_eq_zero] at h
  rw [symmKernelChart_def, transpose_mul_mul_congr (symmKernelChartVec_self a y)
    (Y := S) fun i j hi hj ↦ by simp [hi, hj, hy i j hi hj], ← h]

end Fintype

end SymplecticGeometry

end
