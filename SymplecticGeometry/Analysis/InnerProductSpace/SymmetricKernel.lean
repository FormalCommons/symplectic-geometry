/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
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
row `a` of `R` vanishes, so `Rᵀ X R` only sees the entries of `X` off row and column `a`.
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
  `Matrix.norm_toEuclideanCLM_one_sub_vecMulVec_le`, `Matrix.norm_toEuclideanCLM_le_sum_norm_apply`,
  `Matrix.norm_apply_le_norm_toEuclideanCLM`: bounds for the bilinear form `u ⬝ᵥ v`, for `u vᵀ`
  and `1 - u vᵀ`, and between the operator norm and the entries.
* `Matrix.one_sub_vecMulVec_single_mulVec`,
  `Matrix.transpose_one_sub_vecMulVec_single_mul_mul_congr`,
  `Matrix.IsSymm.sub_transpose_one_sub_vecMulVec_mul_mul`: for `P = 1 - u eₐᵀ` with `u a = 1`,
  `P u = 0` and `Pᵀ X P` only sees the entries of `X` off row and column `a`; for symmetric `X`
  and any `P = 1 - u vᵀ`, the formula for `X - Pᵀ X P`.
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

section RCLike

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


/-- An entry of a matrix has norm at most the operator norm of the matrix on
`EuclideanSpace 𝕜 n`. -/
theorem norm_apply_le_norm_toEuclideanCLM (M : Matrix n n 𝕜) (i j : n) :
    ‖M i j‖ ≤ ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) M‖ := by
  have h := (toEuclideanCLM (n := n) (𝕜 := 𝕜) M).le_opNorm (toLp 2 (Pi.single j 1))
  rw [PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans h)
  rw [← PiLp.toLp_single, toEuclideanCLM_toLp, PiLp.toLp_apply, mulVec_single_one, col_apply]

/-- The norm of `1 - u vᵀ` on `EuclideanSpace 𝕜 n` is at most `1 + ‖u‖ ‖v‖`. -/
theorem norm_toEuclideanCLM_one_sub_vecMulVec_le (u v : n → 𝕜) :
    ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) (1 - vecMulVec u v)‖ ≤ 1 + ‖toLp 2 u‖ * ‖toLp 2 v‖ := by
  rw [map_sub, map_one]
  exact (norm_sub_le _ _).trans
    (add_le_add ContinuousLinearMap.norm_id_le (norm_toEuclideanCLM_vecMulVec_le u v))

end RCLike

section OneSubVecMulVec

variable {R m : Type*} [CommRing R] [DecidableEq m] {a : m} {u : m → R}

/-- Row `a` of `1 - u eₐᵀ` vanishes when `u a = 1`. -/
theorem one_sub_vecMulVec_single_apply_self (hu : u a = 1) (j : m) :
    (1 - vecMulVec u (Pi.single a 1) : Matrix m m R) a j = 0 := by
  by_cases h : j = a
  · subst h; simp [vecMulVec_apply, hu]
  · simp [vecMulVec_apply, hu, h, Ne.symm h]

variable [Fintype m]

/-- `u` lies in the kernel of `1 - u eₐᵀ` when `u a = 1`. -/
theorem one_sub_vecMulVec_single_mulVec (hu : u a = 1) :
    (1 - vecMulVec u (Pi.single a 1) : Matrix m m R) *ᵥ u = 0 := by
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, single_dotProduct, one_mul, hu,
    MulOpposite.op_one, one_smul, sub_self]

/-- For `P = 1 - u eₐᵀ` with `u a = 1`, the matrix `Pᵀ X P` only depends on the entries of `X` off
row and column `a`. -/
theorem transpose_one_sub_vecMulVec_single_mul_mul_congr (hu : u a = 1) {X Y : Matrix m m R}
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

/-- For a symmetric `X`, `P = 1 - u vᵀ` and `w = X u`:
`X - Pᵀ X P = w vᵀ + v wᵀ - (u ⬝ w) v vᵀ`. -/
theorem IsSymm.sub_transpose_one_sub_vecMulVec_mul_mul {X : Matrix m m R} (hX : X.IsSymm)
    (u v : m → R) :
    X - (1 - vecMulVec u v)ᵀ * X * (1 - vecMulVec u v) =
      vecMulVec (X *ᵥ u) v + vecMulVec v (X *ᵥ u) - (u ⬝ᵥ X *ᵥ u) • vecMulVec v v := by
  have hvec : u ᵥ* X = X *ᵥ u := by rw [← mulVec_transpose, hX.eq]
  rw [transpose_sub, transpose_one, transpose_vecMulVec, sub_mul, one_mul, vecMulVec_mul, hvec,
    mul_sub, mul_one, sub_mul, mul_vecMulVec, vecMulVec_mul_vecMulVec, dotProduct_comm (X *ᵥ u) u]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

end OneSubVecMulVec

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
  rw [symmKernelChart_def, ← mulVec_mulVec,
    one_sub_vecMulVec_single_mulVec (symmKernelChartVec_self a y), mulVec_zero]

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
  have h := hS.sub_transpose_one_sub_vecMulVec_mul_mul (symmKernelChartVec a y) (Pi.single a 1)
  rw [hSy, dotProduct_zero, zero_smul, vecMulVec_zero, zero_vecMulVec, add_zero, sub_zero,
    sub_eq_zero] at h
  rw [symmKernelChart_def,
    transpose_one_sub_vecMulVec_single_mul_mul_congr (symmKernelChartVec_self a y) (Y := S)
      fun i j hi hj ↦ by simp [hi, hj, hy i j hi hj], ← h]


/-- The chart has `n (n + 1) / 2 - 1` variables, one fewer than `Sym2 σ` has elements, where
`n = card σ`. -/
theorem card_symmKernelChart_add_one (a : σ) :
    Fintype.card ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) + 1 = Fintype.card (Sym2 σ) := by
  have hσ : Fintype.card σ = Fintype.card {i // i ≠ a} + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := Fintype.card_pos_iff.2 ⟨a⟩
    omega
  rw [Fintype.card_sum, Sym2.card, Sym2.card, hσ, Nat.choose_succ_succ (_ + 1),
    Nat.choose_one_right]
  ring

/-- The chart is holomorphic: `y ↦ symmKernelChart a y`, as a map into the continuous linear
endomorphisms of `EuclideanSpace ℂ σ`, is complex smooth. -/
theorem contDiff_toEuclideanCLM_symmKernelChart (a : σ) {k : WithTop ℕ∞} :
    ContDiff ℂ k fun y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) ↦
      toEuclideanCLM (n := σ) (𝕜 := ℂ) (symmKernelChart a y) := by
  have hv (l : σ) : ContDiff ℂ k fun y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) ↦
      symmKernelChartVec a y l := by
    by_cases h : l = a
    · subst h
      simpa using contDiff_const (c := (1 : ℂ))
    · simpa only [symmKernelChartVec_of_ne h] using contDiff_piLp_apply 2
  have hR (l m : σ) : ContDiff ℂ k fun y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) ↦
      (1 - vecMulVec (symmKernelChartVec a y) (Pi.single a 1) : Matrix σ σ ℂ) l m := by
    simp only [Matrix.sub_apply, vecMulVec_apply]
    exact contDiff_const.sub ((hv l).mul contDiff_const)
  have hT (l m : σ) : ContDiff ℂ k fun y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) ↦
      of (fun i j ↦ if h : i ≠ a ∧ j ≠ a then y (.inr s(⟨i, h.1⟩, ⟨j, h.2⟩)) else 0) l m := by
    simp only [of_apply]
    by_cases h : l ≠ a ∧ m ≠ a
    · rw [show (fun y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) ↦
          if h : l ≠ a ∧ m ≠ a then y (.inr s(⟨l, h.1⟩, ⟨m, h.2⟩)) else 0) =
          fun y ↦ y (.inr s(⟨l, h.1⟩, ⟨m, h.2⟩)) from
        funext fun y ↦ dite_eq_left_of_eq_true (eq_true h)]
      exact contDiff_piLp_apply 2
    · rw [show (fun y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) ↦
          if h : l ≠ a ∧ m ≠ a then y (.inr s(⟨l, h.1⟩, ⟨m, h.2⟩)) else 0) = fun _ ↦ 0 from
        funext fun y ↦ dite_eq_right_of_eq_false (eq_false h)]
      exact contDiff_const
  have hentry (i j : σ) :
      ContDiff ℂ k fun y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) ↦
        symmKernelChart a y i j := by
    simp only [symmKernelChart_def, Matrix.mul_apply, transpose_apply]
    exact ContDiff.sum fun l _ ↦ (ContDiff.sum fun m _ ↦ (hR m i).mul (hT m l)).mul (hR l j)
  have hsum (M : Matrix σ σ ℂ) :
      toEuclideanCLM (n := σ) (𝕜 := ℂ) M =
        ∑ i, ∑ j, M i j • toEuclideanCLM (n := σ) (𝕜 := ℂ) (single i j 1) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_smul, smul_single, smul_eq_mul, mul_one]
  rw [show (fun y ↦ toEuclideanCLM (n := σ) (𝕜 := ℂ) (symmKernelChart a y)) = _ from
    funext fun y ↦ hsum (symmKernelChart a y)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hentry i j).smul contDiff_const


/-- The chart is bounded where its variables are: if all coordinates of `y` have norm at most
`B ≥ 1`, then `symmKernelChart a y` has operator norm at most `(1 + √n B)² n² B`, where
`n = card σ`. -/
theorem norm_toEuclideanCLM_symmKernelChart_le {a : σ}
    {y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})} {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ i, ‖y i‖ ≤ B) :
    ‖toEuclideanCLM (n := σ) (𝕜 := ℂ) (symmKernelChart a y)‖ ≤
      (1 + √(Fintype.card σ) * B) ^ 2 * (Fintype.card σ ^ 2 * B) := by
  have hu : ‖toLp 2 (symmKernelChartVec a y)‖ ≤ √(Fintype.card σ) * B := by
    refine EuclideanSpace.norm_le_sqrt_card_mul_of_norm_apply_le fun l ↦ ?_
    by_cases h : l = a
    · subst h; simpa using hB
    · simpa [symmKernelChartVec_of_ne h] using hy _
  have he : ‖toLp 2 (Pi.single a 1 : σ → ℂ)‖ = 1 := by
    rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
  have hR := norm_toEuclideanCLM_one_sub_vecMulVec_le (symmKernelChartVec a y) (Pi.single a 1)
  have hRt := norm_toEuclideanCLM_one_sub_vecMulVec_le (Pi.single a 1) (symmKernelChartVec a y)
  rw [he, mul_one] at hR
  rw [he, one_mul, ← transpose_vecMulVec, ← transpose_one, ← transpose_sub] at hRt
  have hT : ‖toEuclideanCLM (n := σ) (𝕜 := ℂ)
      (of (fun i j ↦ if h : i ≠ a ∧ j ≠ a then y (.inr s(⟨i, h.1⟩, ⟨j, h.2⟩)) else 0))‖ ≤
        Fintype.card σ ^ 2 * B := by
    refine (norm_toEuclideanCLM_le_sum_norm_apply _).trans ?_
    have (i j : σ) : ‖of (fun i j ↦ if h : i ≠ a ∧ j ≠ a then
        y (.inr s(⟨i, h.1⟩, ⟨j, h.2⟩)) else 0) i j‖ ≤ B := by
      rw [of_apply]
      split_ifs
      · exact hy _
      · simpa using zero_le_one.trans hB
    calc _ ≤ ∑ _i : σ, ∑ _j : σ, B :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ this i j
      _ = Fintype.card σ ^ 2 * B := by simp [sq, mul_assoc]
  rw [symmKernelChart_def, map_mul, map_mul]
  refine (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
  have h1 : 1 + ‖toLp 2 (symmKernelChartVec a y)‖ ≤ 1 + √(Fintype.card σ) * B := by linarith
  calc _ ≤ (1 + √(Fintype.card σ) * B) * (Fintype.card σ ^ 2 * B) *
        (1 + √(Fintype.card σ) * B) := by
        gcongr
        · exact hRt.trans h1
        · exact hR.trans h1
    _ = _ := by ring

/-- **Nearly degenerate complex symmetric matrices.** Let `S` be a complex symmetric matrix
(`Sᵀ = S`) and `v ≠ 0` with `‖S v‖ ≤ θ ‖v‖`, and let `a` be an index at which `‖v a‖` is largest.
Then the chart `symmKernelChart a` at the point `y` given by `u = (v a)⁻¹ v` (its null vector) and
the entries `S i j` with `i, j ≠ a` is within `(2 + √n) √n θ` of `S` in operator norm, where
`n = card σ`; the coordinates of `y` have norm at most `max 1 ‖S‖`. -/
theorem exists_norm_toEuclideanCLM_sub_symmKernelChart_le {S : Matrix σ σ ℂ} (hS : S.IsSymm)
    {v : EuclideanSpace ℂ σ} (hv : v ≠ 0) {a : σ} (ha : ∀ j, ‖v j‖ ≤ ‖v a‖) {θ : ℝ}
    (hθ : ‖toEuclideanCLM (n := σ) (𝕜 := ℂ) S v‖ ≤ θ * ‖v‖) :
    ∃ y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}),
      symmKernelChartVec a y = (v a)⁻¹ • ofLp v ∧
      (∀ (i j : σ) (hi : i ≠ a) (hj : j ≠ a), y (.inr s(⟨i, hi⟩, ⟨j, hj⟩)) = S i j) ∧
      (∀ i, ‖y i‖ ≤ max 1 ‖toEuclideanCLM (n := σ) (𝕜 := ℂ) S‖) ∧
      ‖toEuclideanCLM (n := σ) (𝕜 := ℂ) S -
          toEuclideanCLM (n := σ) (𝕜 := ℂ) (symmKernelChart a y)‖ ≤
        (2 + √(Fintype.card σ)) * √(Fintype.card σ) * θ := by
  have hva : v a ≠ 0 := by
    contrapose hv
    ext j
    simpa [hv] using ha j
  set u : σ → ℂ := (v a)⁻¹ • ofLp v with hu_def
  have hua : u a = 1 := by simp [hu_def, hva]
  set y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) :=
    toLp 2 (Sum.elim (fun i ↦ u i) (Sym2.lift ⟨fun i j ↦ S i j, fun i j ↦ (hS.apply i j).symm⟩))
  have hyu : symmKernelChartVec a y = u := symmKernelChartVec_eq hua fun i ↦ by simp [y]
  have hyS (i j : σ) (hi : i ≠ a) (hj : j ≠ a) : y (.inr s(⟨i, hi⟩, ⟨j, hj⟩)) = S i j := by
    simp [y]
  have hyB (i) : ‖y i‖ ≤ max 1 ‖toEuclideanCLM (n := σ) (𝕜 := ℂ) S‖ := by
    rcases i with i | e
    · refine le_max_of_le_left ?_
      simp only [y, Sum.elim_inl, hu_def, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      exact inv_mul_le_one_of_le₀ (ha i) (norm_nonneg _)
    · refine le_max_of_le_right ?_
      induction e using Sym2.ind with
      | h i j => simpa [y] using norm_apply_le_norm_toEuclideanCLM S i j
  refine ⟨y, hyu, hyS, hyB, ?_⟩
  have hchart : symmKernelChart a y =
      (1 - vecMulVec u (Pi.single a 1))ᵀ * S * (1 - vecMulVec u (Pi.single a 1)) := by
    rw [symmKernelChart_def, hyu]
    refine transpose_one_sub_vecMulVec_single_mul_mul_congr hua fun i j hi hj ↦ ?_
    rw [of_apply, dite_eq_left_of_eq_true (eq_true ⟨hi, hj⟩), hyS]
  -- the bounds on `u` and on `w = S u`
  have hn : ‖v‖ ≤ √(Fintype.card σ) * ‖v a‖ :=
    EuclideanSpace.norm_le_sqrt_card_mul_of_norm_apply_le ha
  have hθ0 : 0 ≤ θ := by
    have : 0 < ‖v‖ := norm_pos_iff.2 hv
    nlinarith [norm_nonneg (toEuclideanCLM (n := σ) (𝕜 := ℂ) S v)]
  have hvau : toLp 2 u = (v a)⁻¹ • v := by rw [hu_def, toLp_smul, toLp_ofLp]
  have hu : ‖toLp 2 u‖ ≤ √(Fintype.card σ) := by
    refine (EuclideanSpace.norm_le_sqrt_card_mul_of_norm_apply_le (B := 1) fun j ↦ ?_).trans_eq
      (mul_one _)
    simp only [hu_def, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (ha j) (norm_nonneg _)
  have hw : ‖toLp 2 (S *ᵥ u)‖ ≤ √(Fintype.card σ) * θ := by
    rw [← toEuclideanCLM_toLp, hvau, map_smul, norm_smul, norm_inv]
    have hpos : 0 < ‖v a‖ := norm_pos_iff.2 hva
    rw [inv_mul_le_iff₀ hpos]
    calc _ ≤ θ * ‖v‖ := hθ
      _ ≤ θ * (√(Fintype.card σ) * ‖v a‖) := by gcongr
      _ = _ := by ring
  rw [← map_sub, hchart, hS.sub_transpose_one_sub_vecMulVec_mul_mul, map_sub, map_add, map_smul]
  have he : ‖toLp 2 (Pi.single a 1 : σ → ℂ)‖ = 1 := by
    rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  grw [norm_add_le]
  have h1 := norm_toEuclideanCLM_vecMulVec_le (S *ᵥ u) (Pi.single a 1)
  have h2 := norm_toEuclideanCLM_vecMulVec_le (Pi.single a 1) (S *ᵥ u)
  have h3 := norm_toEuclideanCLM_vecMulVec_le ((Pi.single a 1 : σ → ℂ)) (Pi.single a 1)
  have h4 := norm_dotProduct_le u (S *ᵥ u)
  rw [he] at h1 h2 h3
  calc _ ≤ ‖toLp 2 (S *ᵥ u)‖ * 1 + 1 * ‖toLp 2 (S *ᵥ u)‖ +
        ‖toLp 2 u‖ * ‖toLp 2 (S *ᵥ u)‖ * (1 * 1) := by gcongr
    _ = (2 + ‖toLp 2 u‖) * ‖toLp 2 (S *ᵥ u)‖ := by ring
    _ ≤ (2 + √(Fintype.card σ)) * (√(Fintype.card σ) * θ) := by gcongr
    _ = _ := by ring

end Fintype

end SymplecticGeometry

end
