/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.GaussianDel.BadParameters
public import SymplecticGeometry.Analysis.Complex.GaussianDel.ChartVariables
public import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# The cleared equations of bad parameters as polynomials in the chart variables

Fix `c : ℝ`, `a : σ → ℂ`, polynomials `P₀`, `P₁ i`, `P₂ i j` in `MvPolynomial σ ℂ` of total
degree at most `d`, an index `k` and a complex number `s` (a sign, in practice). At a real point
`x` of the chart `BadParameterChartVar k`, with `z = pointZ x`, `u = pointU x`, `t = x t` and
`μ = s (1 - t² + 2 t i) / (1 + t²)`, write `T = 1 + t²`, `D = 1 - c ‖z‖²`, and

* `Uᵢ = P₁ i (z - a) - c z̄ᵢ P₀ (z - a)`,
* `L'ᵢ = ∑ⱼ uⱼ P₂ i j (z - a) - c (μ ūᵢ P₀ (z - a) + z̄ᵢ ∑ⱼ uⱼ P₁ j (z - a))`,

the model value and model derivative of `exists_mvPolynomial_model_gaussianDel`. This file gives
polynomials in `MvPolynomial (BadParameterChartVar k) ℂ` whose values at the complexification
of `x` are the data of Cramer's rule for the second equation of bad parameters, with its
denominators cleared by `r = T D`:

* `polyOneAddSqT` and `polyCircleNum s`, with values `T` and `T μ = s (1 - t² + 2 t i)`;
* `polyOneSubMulNormSq c`, with value `D`;
* `polyEvalSub a P` and `polyModelValue c a P₀ P₁ i`, with values `P (z - a)` and `Uᵢ`;
* `polyHessianErase k i j`, with value `quadraticPerturbationMatrixErase w k i j` for every `w`
  whose coordinates `w (.inr e)`, `k ∉ e`, are those of `x`;
* `polyBadParameterVector c s i`, with value `T γᵢ`, `γ = badParameterVector c z u μ`;
* `polyBadParameterMatrix c s i j`, with value the entry of `r • badParameterMatrix c z u μ k`;
* `polyBadParameterRhs c s a P₀ P₁ P₂ i`, with value the coordinate of
  `r • (L' - badParameterConst c z u μ U B)`, `B = quadraticPerturbationMatrixErase w k`.

The readings `readZ X j`, `readZbar X j`, `readU X j`, `readUbar X j` and `readW X e` of the
variables themselves are the polynomials of `zⱼ`, `z̄ⱼ`, `uⱼ`, `ūⱼ` and `w (.inr e)`, of total
degree at most one (`totalDegree_readZ_X_le`, …, `aeval_readZ_X`, …). Each polynomial comes with
a bound on its total degree, `d + 8` at most, from Tau Ceti's `MvPolynomial.totalDegree_aeval_le`
for the substitution `P ↦ P (z - a)`.

## Main results

* `SymplecticGeometry.BadParameterChartVar.aeval_polyBadParameterMatrix` and
  `SymplecticGeometry.BadParameterChartVar.totalDegree_polyBadParameterMatrix_le`: the cleared
  matrix of the second equation, with total degree at most `7`.
* `SymplecticGeometry.BadParameterChartVar.aeval_polyBadParameterRhs` and
  `SymplecticGeometry.BadParameterChartVar.totalDegree_polyBadParameterRhs_le`: its cleared
  right side, with total degree at most `d + 8`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open ComplexConjugate MvPolynomial

namespace SymplecticGeometry

namespace BadParameterChartVar

variable {σ R : Type*} [CommRing R] [Algebra ℂ R] {k : σ}

/-! ### The readings of the variables -/

section Readings

theorem totalDegree_readZ_X_le (j : σ) :
    (readZ (X : BadParameterChartVar k → MvPolynomial (BadParameterChartVar k) ℂ) j).totalDegree
      ≤ 1 := by
  rw [readZ_apply]
  exact (totalDegree_add _ _).trans <| max_le (TauCeti.totalDegree_X_le _)
      ((totalDegree_smul_le _ _).trans (TauCeti.totalDegree_X_le _))

theorem totalDegree_readZbar_X_le (j : σ) :
    (readZbar (X : BadParameterChartVar k → MvPolynomial (BadParameterChartVar k) ℂ)
      j).totalDegree ≤ 1 := by
  rw [readZbar_apply, sub_eq_add_neg, ← neg_smul]
  exact (totalDegree_add _ _).trans <| max_le (TauCeti.totalDegree_X_le _)
      ((totalDegree_smul_le _ _).trans (TauCeti.totalDegree_X_le _))

@[simp]
theorem aeval_readZ_X (y : BadParameterChartVar k → R) (j : σ) :
    aeval y (readZ (X : BadParameterChartVar k → MvPolynomial (BadParameterChartVar k) ℂ) j) =
      readZ y j := by
  rw [map_readZ]
  exact congrArg (readZ · j) (funext (aeval_X _))

@[simp]
theorem aeval_readZbar_X (y : BadParameterChartVar k → R) (j : σ) :
    aeval y (readZbar (X : BadParameterChartVar k → MvPolynomial (BadParameterChartVar k) ℂ) j) =
      readZbar y j := by
  rw [map_readZbar]
  exact congrArg (readZbar · j) (funext (aeval_X _))

variable [DecidableEq σ]

theorem totalDegree_readU_X_le (j : σ) :
    (readU (X : BadParameterChartVar k → MvPolynomial (BadParameterChartVar k) ℂ) j).totalDegree
      ≤ 1 := by
  by_cases h : j = k
  · subst h; simp
  · rw [readU_of_ne _ h]
    exact (totalDegree_add _ _).trans <| max_le (TauCeti.totalDegree_X_le _)
      ((totalDegree_smul_le _ _).trans (TauCeti.totalDegree_X_le _))

theorem totalDegree_readUbar_X_le (j : σ) :
    (readUbar (X : BadParameterChartVar k → MvPolynomial (BadParameterChartVar k) ℂ)
      j).totalDegree ≤ 1 := by
  by_cases h : j = k
  · subst h; simp
  · rw [readUbar_of_ne _ h, sub_eq_add_neg, ← neg_smul]
    exact (totalDegree_add _ _).trans <| max_le (TauCeti.totalDegree_X_le _)
      ((totalDegree_smul_le _ _).trans (TauCeti.totalDegree_X_le _))

theorem totalDegree_readW_X_le (e : Sym2 σ) :
    (readW (X : BadParameterChartVar k → MvPolynomial (BadParameterChartVar k) ℂ) e).totalDegree
      ≤ 1 := by
  by_cases h : k ∈ e
  · simp [readW_of_mem _ h]
  · rw [readW_of_notMem _ h]
    exact (totalDegree_add _ _).trans <| max_le (TauCeti.totalDegree_X_le _)
      ((totalDegree_smul_le _ _).trans (TauCeti.totalDegree_X_le _))

@[simp]
theorem aeval_readU_X (y : BadParameterChartVar k → R) (j : σ) :
    aeval y (readU (X : BadParameterChartVar k → MvPolynomial (BadParameterChartVar k) ℂ) j) =
      readU y j := by
  rw [map_readU]
  exact congrArg (readU · j) (funext (aeval_X _))

@[simp]
theorem aeval_readUbar_X (y : BadParameterChartVar k → R) (j : σ) :
    aeval y (readUbar (X : BadParameterChartVar k → MvPolynomial (BadParameterChartVar k) ℂ) j) =
      readUbar y j := by
  rw [map_readUbar]
  exact congrArg (readUbar · j) (funext (aeval_X _))

@[simp]
theorem aeval_readW_X (y : BadParameterChartVar k → R) (e : Sym2 σ) :
    aeval y (readW (X : BadParameterChartVar k → MvPolynomial (BadParameterChartVar k) ℂ) e) =
      readW y e := by
  rw [map_readW]
  exact congrArg (readW · e) (funext (aeval_X _))

end Readings

/-! ### The scalars `T`, `T μ` and `D` -/

section Scalars

/-- The polynomial `T = 1 + t²` of the circle parameter. -/
noncomputable def polyOneAddSqT : MvPolynomial (BadParameterChartVar k) ℂ :=
  1 + X t ^ 2

/-- The polynomial `s (1 - t² + 2 t i)` of the circle parameter, which is `T μ` for
`μ = s (1 - t² + 2 t i) / (1 + t²)`. -/
noncomputable def polyCircleNum (s : ℂ) : MvPolynomial (BadParameterChartVar k) ℂ :=
  C s * (1 - X t ^ 2 + C (2 * Complex.I) * X t)

/-- The polynomial `D = 1 - c ‖z‖² = 1 - c ∑ⱼ zⱼ z̄ⱼ` of the chart variables. -/
noncomputable def polyOneSubMulNormSq [Fintype σ] (c : ℝ) :
    MvPolynomial (BadParameterChartVar k) ℂ :=
  1 - C (c : ℂ) * ∑ j, readZ X j * readZbar X j

theorem polyOneAddSqT_def :
    (polyOneAddSqT : MvPolynomial (BadParameterChartVar k) ℂ) = 1 + X t ^ 2 := (rfl)

theorem polyCircleNum_def (s : ℂ) :
    (polyCircleNum s : MvPolynomial (BadParameterChartVar k) ℂ) =
      C s * (1 - X t ^ 2 + C (2 * Complex.I) * X t) := (rfl)

theorem polyOneSubMulNormSq_def [Fintype σ] (c : ℝ) :
    (polyOneSubMulNormSq c : MvPolynomial (BadParameterChartVar k) ℂ) =
      1 - C (c : ℂ) * ∑ j, readZ X j * readZbar X j := (rfl)

theorem totalDegree_polyOneAddSqT_le :
    (polyOneAddSqT : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤ 2 := by
  rw [polyOneAddSqT_def]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  exact (totalDegree_pow _ _).trans (by simp)

theorem totalDegree_polyCircleNum_le (s : ℂ) :
    (polyCircleNum s : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤ 2 := by
  rw [polyCircleNum_def]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans
    (max_le (by simp) ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by simp)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (TauCeti.totalDegree_X_le _).trans (by norm_num)

theorem totalDegree_polyOneSubMulNormSq_le [Fintype σ] (c : ℝ) :
    (polyOneSubMulNormSq c : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤ 2 := by
  rw [polyOneSubMulNormSq_def]
  refine (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
  rw [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans
    (add_le_add (totalDegree_readZ_X_le j) (totalDegree_readZbar_X_le j))

@[simp]
theorem aeval_polyOneAddSqT (y : BadParameterChartVar k → ℂ) :
    aeval y polyOneAddSqT = 1 + y t ^ 2 := by
  simp [polyOneAddSqT_def]

@[simp]
theorem aeval_polyCircleNum (y : BadParameterChartVar k → ℂ) (s : ℂ) :
    aeval y (polyCircleNum s) = s * (1 - y t ^ 2 + 2 * y t * Complex.I) := by
  simp only [polyCircleNum_def, map_mul, map_add, map_sub, map_one, map_pow, aeval_C, aeval_X,
    RingHom.id_apply, Algebra.algebraMap_self]
  ring

theorem aeval_polyOneSubMulNormSq [Fintype σ] (x : BadParameterChartVar k → ℝ) (c : ℝ) :
    aeval (fun i ↦ (x i : ℂ)) (polyOneSubMulNormSq c) = 1 - c * ‖pointZ x‖ ^ 2 := by
  have h : ∑ j, pointZ x j * conj (pointZ x j) = (‖pointZ x‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    push_cast
    refine Fintype.sum_congr _ _ fun j ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    -- The two norms differ only in the type of the coordinate, `ℂ` or `(fun _ ↦ ℂ) j`.
    rfl
  simp only [polyOneSubMulNormSq_def, map_sub, map_one, map_mul, map_sum, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, aeval_readZ_X, aeval_readZbar_X, ← pointZ_apply,
    readZbar_ofReal, h]

/-- At a real point, `T = 1 + t²` does not vanish. -/
theorem aeval_polyOneAddSqT_ne_zero (x : BadParameterChartVar k → ℝ) :
    aeval (fun i ↦ (x i : ℂ)) polyOneAddSqT ≠ 0 := by
  rw [aeval_polyOneAddSqT]
  exact_mod_cast (by positivity : (1 + x t ^ 2 : ℝ) ≠ 0)

/-- At a real point `x`, the value of `polyCircleNum s` is `T μ`, with `T = 1 + t²` and
`μ = s (1 - t² + 2 t i) / (1 + t²)`. -/
theorem aeval_polyCircleNum_eq_mul (x : BadParameterChartVar k → ℝ) (s : ℂ) :
    aeval (fun i ↦ (x i : ℂ)) (polyCircleNum s) = (1 + (x t : ℂ) ^ 2) *
      (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) := by
  have hT := aeval_polyOneAddSqT_ne_zero x
  rw [aeval_polyOneAddSqT] at hT
  rw [aeval_polyCircleNum, mul_div_cancel₀ _ hT]

end Scalars

/-! ### The model value and the Hessian with its `k`-th row and column erased -/

section Model

/-- The polynomial `P (z - a)` of the chart variables, for `P : MvPolynomial σ ℂ`. -/
noncomputable def polyEvalSub (a : σ → ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial (BadParameterChartVar k) ℂ :=
  aeval (fun j ↦ readZ X j - C (a j)) P

/-- The polynomial `Uᵢ = P₁ i (z - a) - c z̄ᵢ P₀ (z - a)` of the chart variables, the model
value of `exists_mvPolynomial_model_gaussianDel`. -/
noncomputable def polyModelValue (c : ℝ) (a : σ → ℂ) (P₀ : MvPolynomial σ ℂ)
    (P₁ : σ → MvPolynomial σ ℂ) (i : σ) : MvPolynomial (BadParameterChartVar k) ℂ :=
  polyEvalSub a (P₁ i) - C (c : ℂ) * readZbar X i * polyEvalSub a P₀

theorem polyEvalSub_def (a : σ → ℂ) (P : MvPolynomial σ ℂ) :
    (polyEvalSub a P : MvPolynomial (BadParameterChartVar k) ℂ) =
      aeval (fun j ↦ readZ X j - C (a j)) P := (rfl)

theorem polyModelValue_def (c : ℝ) (a : σ → ℂ) (P₀ : MvPolynomial σ ℂ)
    (P₁ : σ → MvPolynomial σ ℂ) (i : σ) :
    (polyModelValue c a P₀ P₁ i : MvPolynomial (BadParameterChartVar k) ℂ) =
      polyEvalSub a (P₁ i) - C (c : ℂ) * readZbar X i * polyEvalSub a P₀ := (rfl)

theorem totalDegree_polyEvalSub_le (a : σ → ℂ) (P : MvPolynomial σ ℂ) :
    (polyEvalSub a P : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤ P.totalDegree := by
  rw [polyEvalSub_def]
  refine (totalDegree_aeval_le P fun j _ ↦ ?_).trans_eq (mul_one _)
  exact (totalDegree_sub _ _).trans (max_le (totalDegree_readZ_X_le j) (by simp))

theorem totalDegree_polyModelValue_le {d : ℕ} (c : ℝ) (a : σ → ℂ) {P₀ : MvPolynomial σ ℂ}
    {P₁ : σ → MvPolynomial σ ℂ} (h₀ : P₀.totalDegree ≤ d) (h₁ : ∀ i, (P₁ i).totalDegree ≤ d)
    (i : σ) :
    (polyModelValue c a P₀ P₁ i : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤
      d + 1 := by
  rw [polyModelValue_def]
  refine (totalDegree_sub _ _).trans (max_le
    ((totalDegree_polyEvalSub_le a _).trans ((h₁ i).trans (Nat.le_succ d))) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [add_comm d]
  refine add_le_add ((totalDegree_mul _ _).trans ?_) ((totalDegree_polyEvalSub_le a _).trans h₀)
  rw [totalDegree_C, zero_add]
  exact totalDegree_readZbar_X_le i

@[simp]
theorem aeval_polyEvalSub [Fintype σ] (x : BadParameterChartVar k → ℝ) (a : σ → ℂ)
    (P : MvPolynomial σ ℂ) :
    aeval (fun i ↦ (x i : ℂ)) (polyEvalSub a P) = eval ((pointZ x).ofLp - a) P := by
  rw [polyEvalSub_def, ← AlgHom.comp_apply, comp_aeval, ← coe_aeval_eq_eval]
  refine congrArg (fun y ↦ aeval y P) (funext fun j ↦ ?_)
  rw [map_sub, aeval_readZ_X, ← pointZ_apply, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

@[simp]
theorem aeval_polyModelValue [Fintype σ] (x : BadParameterChartVar k → ℝ) (c : ℝ) (a : σ → ℂ)
    (P₀ : MvPolynomial σ ℂ) (P₁ : σ → MvPolynomial σ ℂ) (i : σ) :
    aeval (fun i ↦ (x i : ℂ)) (polyModelValue c a P₀ P₁ i) =
      eval ((pointZ x).ofLp - a) (P₁ i) -
        c * conj (pointZ x i) * eval ((pointZ x).ofLp - a) P₀ := by
  rw [polyModelValue_def, map_sub, map_mul, map_mul, aeval_C, aeval_polyEvalSub,
    aeval_polyEvalSub, aeval_readZbar_X, readZbar_ofReal, Algebra.algebraMap_self, RingHom.id_apply]

variable [DecidableEq σ]

/-- The polynomial entries of the holomorphic Hessian of the chart point with its `k`-th row and
column erased: `0` on the `k`-th row and column, and `(if i = j then 2 else 1) w s(i, j)`
elsewhere, with `w` the reading of the kept coordinates. -/
noncomputable def polyHessianErase (k i j : σ) : MvPolynomial (BadParameterChartVar k) ℂ :=
  if i = k ∨ j = k then 0 else C (if i = j then 2 else 1) * readW X s(i, j)

theorem polyHessianErase_def (k i j : σ) :
    polyHessianErase k i j =
      if i = k ∨ j = k then 0 else C (if i = j then 2 else 1) * readW X s(i, j) := (rfl)

theorem totalDegree_polyHessianErase_le (k i j : σ) :
    (polyHessianErase k i j).totalDegree ≤ 1 := by
  rw [polyHessianErase_def]
  by_cases h : i = k ∨ j = k
  · simp [h]
  · rw [ite_eq_right h]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_readW_X_le _

/-- The values of `polyHessianErase` at a real point `x` are the entries of
`quadraticPerturbationMatrixErase w k`, for every `w` whose coordinates `w (.inr e)`, `k ∉ e`,
are the readings of `x`. -/
theorem aeval_polyHessianErase (x : BadParameterChartVar k → ℝ)
    {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)}
    (hw : ∀ e, k ∉ e → w (.inr e) = readW (fun i ↦ (x i : ℂ)) e) (i j : σ) :
    aeval (fun i ↦ (x i : ℂ)) (polyHessianErase k i j) =
      quadraticPerturbationMatrixErase w k i j := by
  rw [polyHessianErase_def, quadraticPerturbationMatrixErase_apply]
  by_cases h : i = k ∨ j = k
  · simp only [ite_eq_left h, map_zero]
  · simp only [ite_eq_right h]
    rw [not_or] at h
    rw [quadraticPerturbationMatrix_apply, map_mul, aeval_C, aeval_readW_X,
      hw _ (by simp [Sym2.mem_iff, Ne.symm h.1, Ne.symm h.2])]
    split_ifs <;> simp

end Model

/-! ### The cleared matrix and right side of the second equation -/

section Cleared

variable [Fintype σ] [DecidableEq σ]

/-- The polynomial `T γᵢ = c² T z̄ᵢ ∑ₗ z̄ₗ uₗ + c (T μ) ūᵢ` of the chart variables, where
`γ = badParameterVector c z u μ` and `T = 1 + t²`. -/
noncomputable def polyBadParameterVector (c : ℝ) (s : ℂ) (i : σ) :
    MvPolynomial (BadParameterChartVar k) ℂ :=
  C ((c : ℂ) ^ 2) * polyOneAddSqT * readZbar X i * ∑ l, readZbar X l * readU X l +
    C (c : ℂ) * polyCircleNum s * readUbar X i

/-- The polynomial entries of `r • badParameterMatrix c z u μ k`, with `r = T D`:
`T D (δᵢⱼ + δᵢₖ uⱼ) + T γᵢ zₖ zⱼ`. -/
noncomputable def polyBadParameterMatrix (c : ℝ) (s : ℂ) (i j : σ) :
    MvPolynomial (BadParameterChartVar k) ℂ :=
  polyOneAddSqT * polyOneSubMulNormSq c *
      ((if i = j then 1 else 0) + (if i = k then readU X j else 0)) +
    polyBadParameterVector c s i * readZ X k * readZ X j

/-- The polynomial coordinates of `r • (L' - badParameterConst c z u μ U B)`, with `r = T D` and
`B` the Hessian with its `k`-th row and column erased:
`D (T ∑ⱼ uⱼ P₂ i j - c ((T μ) ūᵢ P₀ + T z̄ᵢ ∑ⱼ uⱼ P₁ j)) - T D (∑ⱼ Bᵢⱼ uⱼ - c z̄ᵢ ∑ⱼ Uⱼ uⱼ) +
T γᵢ (∑ⱼ Uⱼ zⱼ - ½ ∑ⱼₗ Bⱼₗ zⱼ zₗ)`, the `P` being evaluated at `z - a`. -/
noncomputable def polyBadParameterRhs (c : ℝ) (s : ℂ) (a : σ → ℂ) (P₀ : MvPolynomial σ ℂ)
    (P₁ : σ → MvPolynomial σ ℂ) (P₂ : σ → σ → MvPolynomial σ ℂ) (i : σ) :
    MvPolynomial (BadParameterChartVar k) ℂ :=
  polyOneSubMulNormSq c * (polyOneAddSqT * ∑ j, readU X j * polyEvalSub a (P₂ i j) -
      C (c : ℂ) * (polyCircleNum s * readUbar X i * polyEvalSub a P₀ +
        polyOneAddSqT * readZbar X i * ∑ j, readU X j * polyEvalSub a (P₁ j))) -
    polyOneAddSqT * polyOneSubMulNormSq c * (∑ j, polyHessianErase k i j * readU X j -
      C (c : ℂ) * readZbar X i * ∑ j, polyModelValue c a P₀ P₁ j * readU X j) +
    polyBadParameterVector c s i * (∑ j, polyModelValue c a P₀ P₁ j * readZ X j -
      C (2⁻¹ : ℂ) * ∑ j, ∑ l, polyHessianErase k j l * readZ X j * readZ X l)

theorem polyBadParameterVector_def (c : ℝ) (s : ℂ) (i : σ) :
    (polyBadParameterVector c s i : MvPolynomial (BadParameterChartVar k) ℂ) =
      C ((c : ℂ) ^ 2) * polyOneAddSqT * readZbar X i * ∑ l, readZbar X l * readU X l +
        C (c : ℂ) * polyCircleNum s * readUbar X i := (rfl)

theorem polyBadParameterMatrix_def (c : ℝ) (s : ℂ) (i j : σ) :
    (polyBadParameterMatrix c s i j : MvPolynomial (BadParameterChartVar k) ℂ) =
      polyOneAddSqT * polyOneSubMulNormSq c *
          ((if i = j then 1 else 0) + (if i = k then readU X j else 0)) +
        polyBadParameterVector c s i * readZ X k * readZ X j := (rfl)

theorem polyBadParameterRhs_def (c : ℝ) (s : ℂ) (a : σ → ℂ) (P₀ : MvPolynomial σ ℂ)
    (P₁ : σ → MvPolynomial σ ℂ) (P₂ : σ → σ → MvPolynomial σ ℂ) (i : σ) :
    (polyBadParameterRhs c s a P₀ P₁ P₂ i : MvPolynomial (BadParameterChartVar k) ℂ) =
      polyOneSubMulNormSq c * (polyOneAddSqT * ∑ j, readU X j * polyEvalSub a (P₂ i j) -
          C (c : ℂ) * (polyCircleNum s * readUbar X i * polyEvalSub a P₀ +
            polyOneAddSqT * readZbar X i * ∑ j, readU X j * polyEvalSub a (P₁ j))) -
        polyOneAddSqT * polyOneSubMulNormSq c * (∑ j, polyHessianErase k i j * readU X j -
          C (c : ℂ) * readZbar X i * ∑ j, polyModelValue c a P₀ P₁ j * readU X j) +
        polyBadParameterVector c s i * (∑ j, polyModelValue c a P₀ P₁ j * readZ X j -
          C (2⁻¹ : ℂ) * ∑ j, ∑ l, polyHessianErase k j l * readZ X j * readZ X l) := (rfl)

theorem totalDegree_polyBadParameterVector_le (c : ℝ) (s : ℂ) (i : σ) :
    (polyBadParameterVector c s i : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤ 5 := by
  have hsum : (∑ l, readZbar X l * readU X l :
      MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun l _ ↦ (totalDegree_mul _ _).trans
      (add_le_add (totalDegree_readZbar_X_le l) (totalDegree_readU_X_le l))
  rw [polyBadParameterVector_def]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans <| (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C _).le
        totalDegree_polyOneAddSqT_le)) (totalDegree_readZbar_X_le i))) hsum).trans (by norm_num)
  · refine (totalDegree_mul _ _).trans <| (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add (totalDegree_C _).le (totalDegree_polyCircleNum_le s)))
        (totalDegree_readUbar_X_le i)).trans (by norm_num)

theorem totalDegree_polyBadParameterMatrix_le (c : ℝ) (s : ℂ) (i j : σ) :
    (polyBadParameterMatrix c s i j : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤
      7 := by
  have hδ : ((if i = j then 1 else 0) + (if i = k then readU X j else 0) :
      MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs
      · exact totalDegree_readU_X_le j
      · simp
  rw [polyBadParameterMatrix_def]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans <| (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add totalDegree_polyOneAddSqT_le (totalDegree_polyOneSubMulNormSq_le c))) hδ).trans
        (by norm_num)
  · exact (totalDegree_mul _ _).trans <| (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add (totalDegree_polyBadParameterVector_le c s i) (totalDegree_readZ_X_le k)))
        (totalDegree_readZ_X_le j)).trans (by norm_num)

theorem totalDegree_polyBadParameterRhs_le {d : ℕ} (c : ℝ) (s : ℂ) (a : σ → ℂ)
    {P₀ : MvPolynomial σ ℂ} {P₁ : σ → MvPolynomial σ ℂ} {P₂ : σ → σ → MvPolynomial σ ℂ}
    (h₀ : P₀.totalDegree ≤ d) (h₁ : ∀ i, (P₁ i).totalDegree ≤ d)
    (h₂ : ∀ i j, (P₂ i j).totalDegree ≤ d) (i : σ) :
    (polyBadParameterRhs c s a P₀ P₁ P₂ i : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤
      d + 8 := by
  have hE (P : MvPolynomial σ ℂ) (hP : P.totalDegree ≤ d) :
      (polyEvalSub a P : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤ d :=
    (totalDegree_polyEvalSub_le a P).trans hP
  have hT := totalDegree_polyOneAddSqT_le (k := k)
  have hD := totalDegree_polyOneSubMulNormSq_le (k := k) c
  have hU (j : σ) := totalDegree_polyModelValue_le (k := k) c a h₀ h₁ j
  have hsum (f : σ → MvPolynomial (BadParameterChartVar k) ℂ) (hf : ∀ j, (f j).totalDegree ≤ d) :
      (∑ j, readU X j * f j : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤ d + 1 :=
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans <|
      (add_le_add (totalDegree_readU_X_le j) (hf j)).trans_eq (add_comm _ _)
  rw [polyBadParameterRhs_def]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · -- `D (T ∑ⱼ uⱼ P₂ i j - c ((T μ) ūᵢ P₀ + T z̄ᵢ ∑ⱼ uⱼ P₁ j))`
    refine (totalDegree_mul _ _).trans <| (add_le_add hD ((totalDegree_sub _ _).trans
      (max_le ?_ ?_))).trans_eq (by ring : 2 + (d + 6) = d + 8)
    · exact (totalDegree_mul _ _).trans <| (add_le_add hT
        (hsum (fun j ↦ polyEvalSub a (P₂ i j)) fun j ↦ hE _ (h₂ i j))).trans (by omega)
    · refine (totalDegree_mul _ _).trans <| (add_le_add (totalDegree_C _).le
        ((totalDegree_add _ _).trans (max_le ?_ ?_))).trans_eq (zero_add _)
      · exact (totalDegree_mul _ _).trans <| (add_le_add ((totalDegree_mul _ _).trans
          (add_le_add (totalDegree_polyCircleNum_le s) (totalDegree_readUbar_X_le i)))
            (hE _ h₀)).trans (by omega)
      · exact (totalDegree_mul _ _).trans <| (add_le_add ((totalDegree_mul _ _).trans
          (add_le_add hT (totalDegree_readZbar_X_le i)))
            (hsum (fun j ↦ polyEvalSub a (P₁ j)) fun j ↦ hE _ (h₁ j))).trans (by omega)
  · -- `T D (∑ⱼ Bᵢⱼ uⱼ - c z̄ᵢ ∑ⱼ Uⱼ uⱼ)`
    refine (totalDegree_mul _ _).trans <| (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add hT hD)) ((totalDegree_sub _ _).trans (max_le ?_ ?_))).trans (by omega :
        2 + 2 + (d + 3) ≤ d + 8)
    · exact totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans <|
        (add_le_add (totalDegree_polyHessianErase_le k i j) (totalDegree_readU_X_le j)).trans
          (by omega)
    · refine (totalDegree_mul _ _).trans <| (add_le_add ((totalDegree_mul _ _).trans
        (add_le_add (totalDegree_C _).le (totalDegree_readZbar_X_le i)))
          (totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans
            (add_le_add (hU j) (totalDegree_readU_X_le j)))).trans (by omega)
  · -- `T γᵢ (∑ⱼ Uⱼ zⱼ - ½ ∑ⱼₗ Bⱼₗ zⱼ zₗ)`
    refine (totalDegree_mul _ _).trans <| (add_le_add (totalDegree_polyBadParameterVector_le c s i)
      ((totalDegree_sub _ _).trans (max_le ?_ ?_))).trans (by omega : 5 + (d + 3) ≤ d + 8)
    · exact totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans <|
        (add_le_add (hU j) (totalDegree_readZ_X_le j)).trans (by omega)
    · refine (totalDegree_mul _ _).trans <| (add_le_add (totalDegree_C _).le
        (totalDegree_finsetSum_le (d := d + 3) fun j _ ↦
          totalDegree_finsetSum_le fun l _ ↦ ?_)).trans_eq (zero_add _)
      exact (totalDegree_mul _ _).trans <| (add_le_add ((totalDegree_mul _ _).trans
        (add_le_add (totalDegree_polyHessianErase_le k j l) (totalDegree_readZ_X_le j)))
          (totalDegree_readZ_X_le l)).trans (by omega : 1 + 1 + 1 ≤ d + 3)

/-- The value of `polyBadParameterVector c s i` at a real point `x` is `T γᵢ`, with
`T = 1 + t²`, `μ = s (1 - t² + 2 t i) / (1 + t²)` and
`γ = badParameterVector c (pointZ x) (pointU x) μ`. -/
theorem aeval_polyBadParameterVector (x : BadParameterChartVar k → ℝ) (c : ℝ) (s : ℂ) (i : σ) :
    aeval (fun i ↦ (x i : ℂ)) (polyBadParameterVector c s i) = (1 + (x t : ℂ) ^ 2) *
      badParameterVector c (pointZ x) (pointU x)
        (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) i := by
  simp only [polyBadParameterVector_def, map_add, map_mul, map_sum, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, aeval_polyOneAddSqT, aeval_polyCircleNum_eq_mul,
    aeval_readZbar_X, aeval_readU_X, aeval_readUbar_X, readZbar_ofReal, ← pointU_apply,
    readUbar_ofReal, badParameterVector_apply]
  ring

/-- **The cleared matrix of the second equation of bad parameters.** At a real point `x` with
`c ‖z‖² ≠ 1`, `z = pointZ x`, the value of `polyBadParameterMatrix c s i j` is the entry of
`r • badParameterMatrix c z u μ k`, with `u = pointU x`, `μ = s (1 - t² + 2 t i) / (1 + t²)`
and `r = (1 + t²) (1 - c ‖z‖²)`. -/
theorem aeval_polyBadParameterMatrix (x : BadParameterChartVar k → ℝ) {c : ℝ}
    (hz : c * ‖pointZ x‖ ^ 2 ≠ 1) (s : ℂ) (i j : σ) :
    aeval (fun i ↦ (x i : ℂ)) (polyBadParameterMatrix c s i j) =
      (((1 + (x t : ℂ) ^ 2) * (1 - c * ‖pointZ x‖ ^ 2)) •
        badParameterMatrix c (pointZ x) (pointU x)
          (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) k) i j := by
  have hD : (1 - c * ‖pointZ x‖ ^ 2 : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hz.symm)
  rw [Matrix.smul_apply, badParameterMatrix_apply, smul_eq_mul, polyBadParameterMatrix_def]
  simp only [map_add, map_mul, apply_ite (aeval _), map_one, map_zero, aeval_polyOneAddSqT,
    aeval_polyOneSubMulNormSq, aeval_polyBadParameterVector, aeval_readZ_X, aeval_readU_X,
    ← pointZ_apply, ← pointU_apply]
  field_simp

/-- **The cleared right side of the second equation of bad parameters.** At a real point `x`
with `c ‖z‖² ≠ 1`, `z = pointZ x`, and for every `w` whose coordinates `w (.inr e)`, `k ∉ e`, are
the readings of `x`, the value of `polyBadParameterRhs c s a P₀ P₁ P₂ i` is the coordinate of
`r • (L' - badParameterConst c z u μ U B)`, with `u = pointU x`,
`μ = s (1 - t² + 2 t i) / (1 + t²)`, `r = (1 + t²) (1 - c ‖z‖²)`,
`B = quadraticPerturbationMatrixErase w k`, and `U`, `L'` the model value and derivative. -/
theorem aeval_polyBadParameterRhs (x : BadParameterChartVar k → ℝ) {c : ℝ}
    (hz : c * ‖pointZ x‖ ^ 2 ≠ 1) (s : ℂ) (a : σ → ℂ) (P₀ : MvPolynomial σ ℂ)
    (P₁ : σ → MvPolynomial σ ℂ) (P₂ : σ → σ → MvPolynomial σ ℂ)
    {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)}
    (hw : ∀ e, k ∉ e → w (.inr e) = readW (fun i ↦ (x i : ℂ)) e) (i : σ) :
    aeval (fun i ↦ (x i : ℂ)) (polyBadParameterRhs c s a P₀ P₁ P₂ i) =
      (((1 + (x t : ℂ) ^ 2) * (1 - c * ‖pointZ x‖ ^ 2)) •
        ((fun i ↦ ∑ j, pointU x j * eval ((pointZ x).ofLp - a) (P₂ i j) -
            c * (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2) *
                conj (pointU x i) * eval ((pointZ x).ofLp - a) P₀ +
              conj (pointZ x i) * ∑ j, pointU x j * eval ((pointZ x).ofLp - a) (P₁ j)) :
            σ → ℂ) -
          badParameterConst c (pointZ x) (pointU x)
            (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2))
            (WithLp.toLp 2 fun i ↦ eval ((pointZ x).ofLp - a) (P₁ i) -
              c * conj (pointZ x i) * eval ((pointZ x).ofLp - a) P₀)
            (quadraticPerturbationMatrixErase w k))) i := by
  have hD : (1 - c * ‖pointZ x‖ ^ 2 : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hz.symm)
  rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, badParameterConst_apply,
    polyBadParameterRhs_def]
  simp only [map_add, map_sub, map_mul, map_sum, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, aeval_polyOneAddSqT, aeval_polyOneSubMulNormSq, aeval_polyCircleNum_eq_mul,
    aeval_polyBadParameterVector, aeval_polyEvalSub, aeval_polyModelValue,
    aeval_polyHessianErase x hw, aeval_readZ_X, aeval_readZbar_X, aeval_readU_X,
    aeval_readUbar_X, ← pointZ_apply, readZbar_ofReal, ← pointU_apply, readUbar_ofReal]
  set μ := s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)
  field_simp
  ring

end Cleared

end BadParameterChartVar

end SymplecticGeometry

end
