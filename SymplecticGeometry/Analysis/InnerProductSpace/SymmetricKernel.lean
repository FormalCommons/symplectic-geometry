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
import SymplecticGeometry.Analysis.CStarAlgebra.Matrix
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Data.Matrix.Mul
import SymplecticGeometry.LinearAlgebra.Matrix.Symmetric
import TauCeti.Analysis.Matrix.L2OpNorm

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

* `SymplecticGeometry.symmKernelChart_isSymm`, `SymplecticGeometry.symmKernelChart_mulVec`,
  `SymplecticGeometry.symmKernelChart_apply_of_ne`: the values of the chart are symmetric, have
  `symmKernelChartVec a y` in their kernel, and have the entries `y (.inr s(i, j))` off row and
  column `a`.
* `SymplecticGeometry.eq_symmKernelChart`: every symmetric matrix with such a null vector and such
  entries is the value of the chart.
* `Fintype.card_sum_sym2_subtype_ne_add_one`: the chart has one variable fewer than `Sym2 σ`
  has elements.
* `SymplecticGeometry.contDiff_toEuclideanCLM_symmKernelChart` and
  `SymplecticGeometry.norm_toEuclideanCLM_symmKernelChart_le`: the chart is holomorphic, and
  bounded where its variables are.
* `SymplecticGeometry.exists_norm_toEuclideanCLM_sub_symmKernelChart_le`: the estimate above.

The proof uses the general lemmas on `1 - u eₐᵀ` in `SymplecticGeometry.Data.Matrix.Mul` and
`SymplecticGeometry.LinearAlgebra.Matrix.Symmetric`, the operator norm bounds in
`SymplecticGeometry.Analysis.CStarAlgebra.Matrix`, and Tau Ceti's
`Matrix.norm_apply_le_l2_opNorm` for the entries.

## References

This is the linear algebra of the derivative step of Donaldson's and Auroux's quantitative
transversality, the symmetric counterpart of
`ContinuousLinearMap.norm_proj_comp_sub_smul_proj_comp_mul_le`.

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000], Proposition 2.
-/

public section

open WithLp

namespace Fintype

/-- For `a : σ` and `τ = {i // i ≠ a}`, the sum type `τ ⊕ Sym2 τ` has one element fewer than
`Sym2 σ`. It is the number of variables of the chart `SymplecticGeometry.symmKernelChart a`,
`n (n + 1) / 2 - 1` for `n = card σ`, one fewer than the dimension of the symmetric matrices. -/
theorem card_sum_sym2_subtype_ne_add_one {σ : Type*} [Fintype σ] [DecidableEq σ] (a : σ) :
    card ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) + 1 = card (Sym2 σ) := by
  have hσ : card σ = card {i // i ≠ a} + 1 := by
    rw [card_subtype_compl, card_subtype_eq]
    have := card_pos_iff.2 ⟨a⟩
    omega
  rw [card_sum, Sym2.card, Sym2.card, hσ, Nat.choose_succ_succ (_ + 1), Nat.choose_one_right]
  ring

end Fintype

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

@[simp]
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
@[simp]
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
  rw [← coe_toEuclideanCLMContinuousLinearEquiv]
  exact toEuclideanCLMContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ hentry i j)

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

open scoped Matrix.Norms.L2Operator in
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
  obtain ⟨u', hu'a, hu'1, hvu'⟩ := EuclideanSpace.exists_eq_smul_of_forall_norm_apply_le hv ha
  have hva : v a ≠ 0 := fun h ↦ hv (by rw [hvu', h, zero_smul])
  have hu' : u' = (v a)⁻¹ • v := (eq_inv_smul_iff₀ hva).2 hvu'.symm
  set u : σ → ℂ := (v a)⁻¹ • ofLp v with hu_def
  have hvau : toLp 2 u = u' := by rw [hu', hu_def, toLp_smul, toLp_ofLp]
  have hu_apply (j : σ) : u j = u' j := by rw [← hvau, PiLp.toLp_apply]
  have hua : u a = 1 := (hu_apply a).trans hu'a
  set y : EuclideanSpace ℂ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a}) :=
    toLp 2 (Sum.elim (fun i ↦ u i) (Sym2.lift ⟨fun i j ↦ S i j, fun i j ↦ (hS.apply i j).symm⟩))
  have hyu : symmKernelChartVec a y = u := symmKernelChartVec_eq hua fun i ↦ by simp [y]
  have hyS (i j : σ) (hi : i ≠ a) (hj : j ≠ a) : y (.inr s(⟨i, hi⟩, ⟨j, hj⟩)) = S i j := by
    simp [y]
  have hyB (i) : ‖y i‖ ≤ max 1 ‖toEuclideanCLM (n := σ) (𝕜 := ℂ) S‖ := by
    rcases i with i | e
    · refine le_max_of_le_left ?_
      simpa [y, hu_apply] using hu'1 i
    · refine le_max_of_le_right ?_
      induction e using Sym2.ind with
      | h i j => simpa [y, l2_opNorm_toEuclideanCLM] using norm_apply_le_l2_opNorm S i j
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
  have hu : ‖toLp 2 u‖ ≤ √(Fintype.card σ) := by
    rw [hvau]
    exact (EuclideanSpace.norm_le_sqrt_card_mul_of_norm_apply_le hu'1).trans_eq (mul_one _)
  have hw : ‖toLp 2 (S *ᵥ u)‖ ≤ √(Fintype.card σ) * θ := by
    rw [← toEuclideanCLM_toLp, hvau, hu', map_smul, norm_smul, norm_inv]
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
  rw [norm_toEuclideanCLM_vecMulVec, norm_toEuclideanCLM_vecMulVec,
    norm_toEuclideanCLM_vecMulVec, he]
  grw [norm_dotProduct_le u (S *ᵥ u)]
  calc _ = (2 + ‖toLp 2 u‖) * ‖toLp 2 (S *ᵥ u)‖ := by ring
    _ ≤ (2 + √(Fintype.card σ)) * (√(Fintype.card σ) * θ) := by gcongr
    _ = _ := by ring

end Fintype

end SymplecticGeometry

end
