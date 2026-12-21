/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.GaussianDel.ChartPolynomials
public import SymplecticGeometry.Analysis.Complex.GaussianDel.ClearedQuotient
import SymplecticGeometry.Algebra.MvPolynomial.Degrees
import SymplecticGeometry.Analysis.Complex.Circle
import SymplecticGeometry.Analysis.Complex.MvPolynomial.RealCoordinates
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# The right inverse of the equations of bad parameters as a quotient of polynomials

Fix `c : ℝ`, `s : ℂ`, `a : σ → ℂ` and polynomials `P₀`, `P₁ i`, `P₂ i j` in `MvPolynomial σ ℂ`
of total degree at most `d`. In the chart `BadParameterChartVar k`, the polynomial entries
`polyBadParameterMatrix c s i j` and `polyBadParameterRhs c s a P₀ P₁ P₂ i`
(`GaussianDel/ChartPolynomials.lean`) take at the complexification `x'` of a real point `x` the
values of `r • M` and `r • y`, with `M = badParameterMatrix c z u μ k`, `y` the right side of
Cramer's rule and `r = (1 + t²) (1 - c ‖z‖²)`. This file puts them into the quotient
`badParameterNumerator … e' / (D * det (r • M))` of `GaussianDel/ClearedQuotient.lean`:

* `polyBadParameterDenom c s = D * det M_poly`, of total degree at most `7 n + 2`, `n = card σ`;
* `polyBadParameterNumerator c s a P₀ P₁ P₂ e'`, the numerator `badParameterNumerator` taken over
  `MvPolynomial (BadParameterChartVar k) ℂ` at the polynomials of `D`, `det M_poly`, `z`, `z̄`,
  the model value `U`, the erased Hessian and the column `cramer M_poly y_poly`, of total degree
  at most `8 (n + 1) (d + 1)`.

Since evaluation is a `ℂ`-algebra map, it commutes with `det` (`AlgHom.map_det`), with `cramer`
(Tau Ceti's `RingHom.map_cramer_apply`) and with `badParameterNumerator`
(`map_badParameterNumerator`), so the values of these polynomials at `x'` are the numerators
and the denominator of `badParameterSolution_eq_badParameterNumerator_div`. Near `z = 0`,
with `‖u j‖ ≤ 1` and `‖s‖ ≤ 1`, the denominator has norm at least `2⁻¹ ^ (n + 1)`, since
`‖1 + t²‖ ≥ 1` and `‖1 - c ‖z‖²‖ ≥ 2⁻¹`.

## Main results

* `SymplecticGeometry.totalDegree_badParameterNumerator_le`: the total degree of
  `badParameterNumerator` over a ring of polynomials, in terms of that of its data.
* `SymplecticGeometry.BadParameterChartVar.totalDegree_polyBadParameterDenom_le`,
  `SymplecticGeometry.BadParameterChartVar.totalDegree_polyBadParameterNumerator_le`: the degree
  bounds above.
* `SymplecticGeometry.BadParameterChartVar.two_inv_pow_le_norm_aeval_polyBadParameterDenom`: the
  lower bound on the denominator.
* `SymplecticGeometry.BadParameterChartVar.badParameterSolution_eq_aeval_div`: near `z = 0`, each
  coordinate of the right inverse at the model value and derivative is the quotient of the values
  of `polyBadParameterNumerator` and `polyBadParameterDenom`.
* `BadParameterChartVar.exists_complexToRealEuclideanIsometry_badParameterSolution_eq`:
  its real coordinates are then quotients of real polynomials on the chart, by
  `MvPolynomial.exists_complexToRealEuclidean_eval_div_eval_ofReal`, with denominator at least
  `(2⁻¹ ^ (n + 1))²`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open ComplexConjugate Matrix MvPolynomial

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The total degree of `badParameterNumerator` over a ring of polynomials: if `D` has total
degree at most `2`, `d` and the `X j` at most `b`, the `p j` at most `m`, and the `z j`, `z̄ j`,
`B i j` and `w e` at most `1`, then each numerator has total degree at most `b + m + 6`. -/
theorem totalDegree_badParameterNumerator_le {ι : Type*} {c : ℂ} {k : σ}
    {D d : MvPolynomial ι ℂ} {z zbar p : σ → MvPolynomial ι ℂ}
    {B : Matrix σ σ (MvPolynomial ι ℂ)} {X : σ → MvPolynomial ι ℂ}
    {w : Sym2 σ → MvPolynomial ι ℂ} {b m : ℕ} (hD : D.totalDegree ≤ 2) (hd : d.totalDegree ≤ b)
    (hz : ∀ j, (z j).totalDegree ≤ 1) (hzbar : ∀ j, (zbar j).totalDegree ≤ 1)
    (hp : ∀ j, (p j).totalDegree ≤ m) (hB : ∀ i j, (B i j).totalDegree ≤ 1)
    (hX : ∀ j, (X j).totalDegree ≤ b) (hw : ∀ e, (w e).totalDegree ≤ 1) (e' : σ ⊕ Sym2 σ) :
    (badParameterNumerator c k D d z zbar p B X w e').totalDegree ≤ b + m + 6 := by
  have hsmul {P : MvPolynomial ι ℂ} {i : ℕ} (a : ℂ) (hP : P.totalDegree ≤ i) :
      (a • P).totalDegree ≤ i :=
    (totalDegree_smul_le _ _).trans hP
  have hA (i j : σ) : (clearedBadParameterHessian k d B X i j).totalDegree ≤ b + 1 := by
    rw [clearedBadParameterHessian_apply]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_mul_le_of_le hd (hB i j))
      ((totalDegree_add _ _).trans (max_le ?_ ?_)))
    · exact (totalDegree_ite_zero_le _ (hX i)).trans (by omega)
    · exact (totalDegree_ite_zero_le _ (hX j)).trans (by omega)
  have hV (i : σ) :
      (clearedBadParameterTarget c k d z zbar p B X i).totalDegree ≤ b + m + 4 := by
    rw [clearedBadParameterTarget_apply]
    refine (totalDegree_sub _ _).trans
      (max_le ((totalDegree_mul_le_of_le hd (hp i)).trans (by omega))
        ((totalDegree_sub _ _).trans (max_le ?_ ?_)))
    · exact totalDegree_finsetSum_le fun j _ ↦
        (totalDegree_mul_le_of_le (hA i j) (hz j)).trans (by omega)
    · refine hsmul _ ((totalDegree_mul_le_of_le (hzbar i)
        (hsmul _ (totalDegree_finsetSum_le (d := b + 3)
          fun j _ ↦ totalDegree_finsetSum_le fun l _ ↦ ?_))).trans (by omega))
      exact (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (hA j l) (hz j)) (hz l)).trans
        (by omega)
  rcases e' with i | e
  · rw [badParameterNumerator_inl]
    refine (totalDegree_add _ _).trans
      (max_le ((totalDegree_mul_le_of_le hD (hV i)).trans (by omega)) ?_)
    refine hsmul _ ((totalDegree_mul_le_of_le (hzbar i) (totalDegree_finsetSum_le
      (d := b + m + 5) fun j _ ↦ (totalDegree_mul_le_of_le (hz j) (hV j)).trans (by omega))).trans
        (by omega))
  · by_cases h : k ∈ e
    · rw [badParameterNumerator_inr_of_mem _ _ _ _ _ _ _ _ _ h]
      exact (totalDegree_mul_le_of_le hD (hX _)).trans (by omega)
    · rw [badParameterNumerator_inr_of_notMem _ _ _ _ _ _ _ _ _ h]
      exact (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le hD hd) (hw e)).trans (by omega)

namespace BadParameterChartVar

variable {k : σ}

/-! ### The numerators and the denominator -/

section Polynomials

/-- The polynomial denominator `D det M_poly` of the right inverse of the equations of bad
parameters, with `D = 1 - c ‖z‖²` and `M_poly` the matrix of the entries
`polyBadParameterMatrix c s i j`. -/
noncomputable def polyBadParameterDenom (c : ℝ) (s : ℂ) :
    MvPolynomial (BadParameterChartVar k) ℂ :=
  polyOneSubMulNormSq c * (of (polyBadParameterMatrix c s)).det

/-- The polynomial numerators of the right inverse of the equations of bad parameters:
`badParameterNumerator` taken at the polynomials of `D = 1 - c ‖z‖²`, `det M_poly`, `z`, `z̄`,
the model value `U`, the Hessian with its `k`-th row and column erased, the column
`cramer M_poly y_poly` and the kept Hessian coordinates, where `M_poly` and `y_poly` have the
entries `polyBadParameterMatrix c s i j` and `polyBadParameterRhs c s a P₀ P₁ P₂ i`. -/
noncomputable def polyBadParameterNumerator (c : ℝ) (s : ℂ) (a : σ → ℂ) (P₀ : MvPolynomial σ ℂ)
    (P₁ : σ → MvPolynomial σ ℂ) (P₂ : σ → σ → MvPolynomial σ ℂ) :
    σ ⊕ Sym2 σ → MvPolynomial (BadParameterChartVar k) ℂ :=
  badParameterNumerator (c : ℂ) k (polyOneSubMulNormSq c) (of (polyBadParameterMatrix c s)).det
    (readZ X) (readZbar X) (polyModelValue c a P₀ P₁) (of (polyHessianErase k))
    (cramer (of (polyBadParameterMatrix c s)) (polyBadParameterRhs c s a P₀ P₁ P₂)) (readW X)

theorem polyBadParameterDenom_def (c : ℝ) (s : ℂ) :
    (polyBadParameterDenom c s : MvPolynomial (BadParameterChartVar k) ℂ) =
      polyOneSubMulNormSq c * (of (polyBadParameterMatrix c s)).det := (rfl)

theorem polyBadParameterNumerator_def (c : ℝ) (s : ℂ) (a : σ → ℂ) (P₀ : MvPolynomial σ ℂ)
    (P₁ : σ → MvPolynomial σ ℂ) (P₂ : σ → σ → MvPolynomial σ ℂ) :
    (polyBadParameterNumerator c s a P₀ P₁ P₂ :
      σ ⊕ Sym2 σ → MvPolynomial (BadParameterChartVar k) ℂ) =
      badParameterNumerator (c : ℂ) k (polyOneSubMulNormSq c)
        (of (polyBadParameterMatrix c s)).det (readZ X) (readZbar X) (polyModelValue c a P₀ P₁)
        (of (polyHessianErase k))
        (cramer (of (polyBadParameterMatrix c s)) (polyBadParameterRhs c s a P₀ P₁ P₂))
        (readW X) := (rfl)

/-- The denominator `polyBadParameterDenom c s` has total degree at most `7 n + 2`, `n = card σ`. -/
theorem totalDegree_polyBadParameterDenom_le (c : ℝ) (s : ℂ) :
    (polyBadParameterDenom c s : MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤
      7 * Fintype.card σ + 2 := by
  rw [polyBadParameterDenom_def]
  rw [add_comm (7 * _), mul_comm 7]
  exact totalDegree_mul_le_of_le (totalDegree_polyOneSubMulNormSq_le c)
    (totalDegree_det_le fun i j ↦ totalDegree_polyBadParameterMatrix_le c s i j)

/-- If `P₀`, the `P₁ i` and the `P₂ i j` have total degree at most `d`, each numerator
`polyBadParameterNumerator c s a P₀ P₁ P₂ e'` has total degree at most `8 (n + 1) (d + 1)`,
`n = card σ`. -/
theorem totalDegree_polyBadParameterNumerator_le {d : ℕ} (c : ℝ) (s : ℂ) (a : σ → ℂ)
    {P₀ : MvPolynomial σ ℂ} {P₁ : σ → MvPolynomial σ ℂ} {P₂ : σ → σ → MvPolynomial σ ℂ}
    (h₀ : P₀.totalDegree ≤ d) (h₁ : ∀ i, (P₁ i).totalDegree ≤ d)
    (h₂ : ∀ i j, (P₂ i j).totalDegree ≤ d) (e' : σ ⊕ Sym2 σ) :
    (polyBadParameterNumerator c s a P₀ P₁ P₂ e' :
      MvPolynomial (BadParameterChartVar k) ℂ).totalDegree ≤
        8 * (Fintype.card σ + 1) * (d + 1) := by
  have hM (i j : σ) : (of (polyBadParameterMatrix (k := k) c s) i j).totalDegree ≤ d + 8 :=
    (totalDegree_polyBadParameterMatrix_le c s i j).trans (by omega)
  rw [polyBadParameterNumerator_def]
  refine (totalDegree_badParameterNumerator_le (b := Fintype.card σ * (d + 8)) (m := d + 1)
    (totalDegree_polyOneSubMulNormSq_le c) (totalDegree_det_le hM) totalDegree_readZ_X_le
    totalDegree_readZbar_X_le (totalDegree_polyModelValue_le c a h₀ h₁)
    (totalDegree_polyHessianErase_le k)
    (totalDegree_cramer_apply_le hM (totalDegree_polyBadParameterRhs_le c s a h₀ h₁ h₂))
    totalDegree_readW_X_le e').trans ?_
  nlinarith

end Polynomials

/-! ### Their values at a real point -/

section Values

variable (x : BadParameterChartVar k → ℝ) {c : ℝ}

/-- At a real point `x` with `c ‖z‖² ≠ 1`, `z = pointZ x`, the value of the determinant of the
polynomial matrix `polyBadParameterMatrix c s` is `det (r • badParameterMatrix c z u μ k)`, with
`u = pointU x`, `μ = s (1 - t² + 2 t i) / (1 + t²)` and `r = (1 + t²) (1 - c ‖z‖²)`. -/
theorem aeval_det_polyBadParameterMatrix (hz : c * ‖pointZ x‖ ^ 2 ≠ 1) (s : ℂ) :
    aeval (fun i ↦ (x i : ℂ)) (of (polyBadParameterMatrix (k := k) c s)).det =
      (((1 + (x t : ℂ) ^ 2) * (1 - c * ‖pointZ x‖ ^ 2)) •
        badParameterMatrix c (pointZ x) (pointU x)
          (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) k).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  rw [AlgHom.mapMatrix_apply, map_apply, of_apply, aeval_polyBadParameterMatrix x hz]

/-- At a real point `x` with `c ‖z‖² ≠ 1`, `z = pointZ x`, the value of `polyBadParameterDenom`
is `(1 - c ‖z‖²) det (r • badParameterMatrix c z u μ k)`, with `u = pointU x`,
`μ = s (1 - t² + 2 t i) / (1 + t²)` and `r = (1 + t²) (1 - c ‖z‖²)`. -/
theorem aeval_polyBadParameterDenom (hz : c * ‖pointZ x‖ ^ 2 ≠ 1) (s : ℂ) :
    aeval (fun i ↦ (x i : ℂ)) (polyBadParameterDenom c s) =
      (1 - c * ‖pointZ x‖ ^ 2 : ℂ) * (((1 + (x t : ℂ) ^ 2) * (1 - c * ‖pointZ x‖ ^ 2)) •
        badParameterMatrix c (pointZ x) (pointU x)
          (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) k).det := by
  rw [polyBadParameterDenom_def, map_mul, aeval_polyOneSubMulNormSq,
    aeval_det_polyBadParameterMatrix x hz]

/-- At a real point `x` with `c ‖z‖² ≠ 1`, and for every `w` whose coordinates `w (.inr e)`,
`k ∉ e`, are the readings of `x`, the value of `polyBadParameterNumerator c s a P₀ P₁ P₂ e'` is
the numerator of `badParameterSolution_eq_badParameterNumerator_div` at `z = pointZ x`,
`u = pointU x`, `μ = s (1 - t² + 2 t i) / (1 + t²)`, `r = (1 + t²) (1 - c ‖z‖²)`, the model
value `U` and the model derivative `L'`. -/
theorem aeval_polyBadParameterNumerator (hz : c * ‖pointZ x‖ ^ 2 ≠ 1) (s : ℂ) (a : σ → ℂ)
    (P₀ : MvPolynomial σ ℂ) (P₁ : σ → MvPolynomial σ ℂ) (P₂ : σ → σ → MvPolynomial σ ℂ)
    {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)}
    (hw : ∀ e, k ∉ e → w (.inr e) = readW (fun i ↦ (x i : ℂ)) e) (e' : σ ⊕ Sym2 σ) :
    aeval (fun i ↦ (x i : ℂ)) (polyBadParameterNumerator c s a P₀ P₁ P₂ e') =
      badParameterNumerator (c : ℂ) k (1 - c * ‖pointZ x‖ ^ 2 : ℂ)
        (((1 + (x t : ℂ) ^ 2) * (1 - c * ‖pointZ x‖ ^ 2)) •
          badParameterMatrix c (pointZ x) (pointU x)
            (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) k).det
        (fun j ↦ pointZ x j) (fun j ↦ conj (pointZ x j))
        (fun j ↦ (WithLp.toLp 2 fun i ↦ eval ((pointZ x).ofLp - a) (P₁ i) -
          c * conj (pointZ x i) * eval ((pointZ x).ofLp - a) P₀ : EuclideanSpace ℂ σ) j)
        (quadraticPerturbationMatrixErase w k)
        (cramer (((1 + (x t : ℂ) ^ 2) * (1 - c * ‖pointZ x‖ ^ 2)) •
            badParameterMatrix c (pointZ x) (pointU x)
              (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) k)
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
                (quadraticPerturbationMatrixErase w k))))
        (fun e ↦ w (.inr e)) e' := by
  set f := aeval (R := ℂ) fun i ↦ (x i : ℂ)
  have hz' : f ∘ readZ X = fun j ↦ pointZ x j := funext fun j ↦ by
    rw [Function.comp_apply, aeval_readZ_X, pointZ_apply]
  have hzbar' : f ∘ readZbar X = fun j ↦ conj (pointZ x j) := funext fun j ↦ by
    rw [Function.comp_apply, aeval_readZbar_X, readZbar_ofReal]
  have hp' : f ∘ polyModelValue c a P₀ P₁ = fun j ↦ (WithLp.toLp 2 fun i ↦
      eval ((pointZ x).ofLp - a) (P₁ i) - c * conj (pointZ x i) * eval ((pointZ x).ofLp - a) P₀ :
        EuclideanSpace ℂ σ) j := funext fun j ↦ by
    rw [Function.comp_apply, aeval_polyModelValue, PiLp.toLp_apply]
  have hB' : (of (polyHessianErase k)).map f = quadraticPerturbationMatrixErase w k := by
    ext i j
    rw [map_apply, of_apply, aeval_polyHessianErase x hw]
  have hX' : f ∘ cramer (of (polyBadParameterMatrix c s)) (polyBadParameterRhs c s a P₀ P₁ P₂) =
      cramer (((1 + (x t : ℂ) ^ 2) * (1 - c * ‖pointZ x‖ ^ 2)) •
          badParameterMatrix c (pointZ x) (pointU x)
            (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) k)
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
              (quadraticPerturbationMatrixErase w k))) := by
    funext j
    rw [Function.comp_apply, ← AlgHom.coe_toRingHom, RingHom.map_cramer_apply]
    refine congrFun (congrArg₂ (fun A b ↦ cramer A b) ?_ ?_) j
    · ext i l
      rw [map_apply, AlgHom.coe_toRingHom, of_apply, aeval_polyBadParameterMatrix x hz]
    · funext i
      rw [Function.comp_apply, AlgHom.coe_toRingHom,
        aeval_polyBadParameterRhs x hz s a P₀ P₁ P₂ hw]
  rw [polyBadParameterNumerator_def, map_badParameterNumerator, aeval_polyOneSubMulNormSq,
    aeval_det_polyBadParameterMatrix x hz, hz', hzbar', hp', hB', hX']
  rcases e' with i | e
  · simp only [badParameterNumerator_inl]
  · by_cases h : k ∈ e
    · simp only [badParameterNumerator_inr_of_mem _ _ _ _ _ _ _ _ _ h]
    · simp only [badParameterNumerator_inr_of_notMem _ _ _ _ _ _ _ _ _ h, Function.comp_apply,
        f, aeval_readW_X, hw e h]

end Values

/-! ### The right inverse near `z = 0` -/

section Quotient

variable {x : BadParameterChartVar k → ℝ} {c : ℝ} {s : ℂ}

/-- **The denominator is bounded below near `z = 0`.** At a real point `x` with
`4 (n + 1) (|c| + 1) ‖z‖ ≤ 1`, `z = pointZ x`, `n = card σ`, and `‖uⱼ‖ ≤ 1` for all `j`,
`u = pointU x`, and for `‖s‖ ≤ 1`, the value of `polyBadParameterDenom c s` has norm at least
`2⁻¹ ^ (n + 1)`. -/
theorem two_inv_pow_le_norm_aeval_polyBadParameterDenom
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖pointZ x‖ ≤ 1) (hu : ∀ j, ‖pointU x j‖ ≤ 1)
    (hs : ‖s‖ ≤ 1) :
    (2⁻¹ : ℝ) ^ (Fintype.card σ + 1) ≤ ‖aeval (fun i ↦ (x i : ℂ)) (polyBadParameterDenom c s)‖ := by
  have hD := two_inv_le_norm_one_sub_mul_norm_sq (abs_mul_norm_sq_le_of_four_mul_le hz)
  have hz1 := mul_norm_sq_ne_one_of_four_mul_le hz
  have hT : 1 ≤ ‖1 + (x t : ℂ) ^ 2‖ := by
    rw [show (1 + (x t : ℂ) ^ 2) = ((1 + x t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [sq_nonneg (x t)]
  have hr : 2⁻¹ ≤ ‖(1 + (x t : ℂ) ^ 2) * (1 - c * ‖pointZ x‖ ^ 2)‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg (1 - c * ‖pointZ x‖ ^ 2 : ℂ)]
  rw [aeval_polyBadParameterDenom x hz1]
  refine le_trans ?_ (two_inv_mul_norm_pow_le_norm_mul_det_smul_badParameterMatrix hz
    (pointU_self x) hu ((Complex.norm_mul_one_sub_sq_add_two_mul_I_div s (x t)).trans_le hs) _)
  rw [pow_succ']
  gcongr

/-- **The right inverse of the equations of bad parameters as a quotient of polynomials.** At a
real point `x` of the chart with `4 (n + 1) (|c| + 1) ‖z‖ ≤ 1`, `z = pointZ x`, `n = card σ`, and
`‖uⱼ‖ ≤ 1` for all `j`, `u = pointU x`, for `‖s‖ ≤ 1` and
`μ = s (1 - t² + 2 t i) / (1 + t²)`, and for every `w` whose coordinates `w (.inr e)`, `k ∉ e`,
are the readings of `x`, each coordinate of `badParameterSolution c z u μ k U L' w`, at the model
value `U` and the model derivative `L'`, is the quotient of the values at `x` of
`polyBadParameterNumerator c s a P₀ P₁ P₂ e'` and `polyBadParameterDenom c s`. -/
theorem badParameterSolution_eq_aeval_div
    (hz : 4 * (Fintype.card σ + 1) * (|c| + 1) * ‖pointZ x‖ ≤ 1) (hu : ∀ j, ‖pointU x j‖ ≤ 1)
    (hs : ‖s‖ ≤ 1) (a : σ → ℂ) (P₀ : MvPolynomial σ ℂ) (P₁ : σ → MvPolynomial σ ℂ)
    (P₂ : σ → σ → MvPolynomial σ ℂ) {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)}
    (hw : ∀ e, k ∉ e → w (.inr e) = readW (fun i ↦ (x i : ℂ)) e) (e' : σ ⊕ Sym2 σ) :
    badParameterSolution c (pointZ x) (pointU x)
        (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) k
        (WithLp.toLp 2 fun i ↦ eval ((pointZ x).ofLp - a) (P₁ i) -
          c * conj (pointZ x i) * eval ((pointZ x).ofLp - a) P₀)
        (fun i ↦ ∑ j, pointU x j * eval ((pointZ x).ofLp - a) (P₂ i j) -
          c * (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2) *
              conj (pointU x i) * eval ((pointZ x).ofLp - a) P₀ +
            conj (pointZ x i) * ∑ j, pointU x j * eval ((pointZ x).ofLp - a) (P₁ j)))
        w e' =
      aeval (fun i ↦ (x i : ℂ)) (polyBadParameterNumerator c s a P₀ P₁ P₂ e') /
        aeval (fun i ↦ (x i : ℂ)) (polyBadParameterDenom c s) := by
  have hz1 := mul_norm_sq_ne_one_of_four_mul_le hz
  have hdet : (badParameterMatrix c (pointZ x) (pointU x)
      (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) k).det ≠ 0 :=
    norm_pos_iff.1 (one_pos.trans_le (one_le_norm_det_badParameterMatrix hz (pointU_self x) hu
      ((Complex.norm_mul_one_sub_sq_add_two_mul_I_div s (x t)).trans_le hs)))
  have hr : (1 + (x t : ℂ) ^ 2) * (1 - c * ‖pointZ x‖ ^ 2) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by positivity : (1 + x t ^ 2 : ℝ) ≠ 0))
      (sub_ne_zero.2 (by exact_mod_cast hz1.symm))
  rw [badParameterSolution_eq_badParameterNumerator_div hz1 hdet hr,
    aeval_polyBadParameterNumerator x hz1 s a P₀ P₁ P₂ hw, aeval_polyBadParameterDenom x hz1]

end Quotient

/-! ### Their real coordinates -/

section RealCoordinates

/-- **The real coordinates of the right inverse as quotients of real polynomials.** Let
`‖s‖ ≤ 1`, and let `P₀`, `P₁ i`, `P₂ i j` have total degree at most `d`. There are real
polynomials `N i` and `D` on the chart, of total degree at most `15 (n + 1) (d + 1)`,
`n = card σ`, such that at every real point `x` with `4 (n + 1) (|c| + 1) ‖z‖ ≤ 1`, `z = pointZ x`,
and `‖uⱼ‖ ≤ 1` for all `j`, `u = pointU x`, the value `D(x)` is at least `(2⁻¹ ^ (n + 1))²`, and
for every `w` whose coordinates `w (.inr e)`, `k ∉ e`, are the readings of `x`, the real
coordinates of `badParameterSolution c z u μ k U L' w`, with `μ = s (1 - t² + 2 t i) / (1 + t²)`,
the model value `U` and the model derivative `L'`, are the quotients `N i (x) / D(x)`. -/
theorem exists_complexToRealEuclideanIsometry_badParameterSolution_eq {d : ℕ} (c : ℝ) {s : ℂ}
    (hs : ‖s‖ ≤ 1) (a : σ → ℂ) {P₀ : MvPolynomial σ ℂ} {P₁ : σ → MvPolynomial σ ℂ}
    {P₂ : σ → σ → MvPolynomial σ ℂ} (h₀ : P₀.totalDegree ≤ d) (h₁ : ∀ i, (P₁ i).totalDegree ≤ d)
    (h₂ : ∀ i j, (P₂ i j).totalDegree ≤ d) :
    ∃ (N : (σ ⊕ Sym2 σ) ⊕ (σ ⊕ Sym2 σ) → MvPolynomial (BadParameterChartVar k) ℝ)
      (D : MvPolynomial (BadParameterChartVar k) ℝ),
      (∀ i, (N i).totalDegree ≤ 15 * (Fintype.card σ + 1) * (d + 1)) ∧
      D.totalDegree ≤ 15 * (Fintype.card σ + 1) * (d + 1) ∧
      ∀ x : BadParameterChartVar k → ℝ,
        4 * (Fintype.card σ + 1) * (|c| + 1) * ‖pointZ x‖ ≤ 1 → (∀ j, ‖pointU x j‖ ≤ 1) →
        ((2⁻¹ : ℝ) ^ (Fintype.card σ + 1)) ^ 2 ≤ eval x D ∧
        ∀ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ),
          (∀ e, k ∉ e → w (.inr e) = readW (fun i ↦ (x i : ℂ)) e) →
          TauCeti.complexToRealEuclideanIsometry _ (badParameterSolution c (pointZ x) (pointU x)
              (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2)) k
              (WithLp.toLp 2 fun i ↦ eval ((pointZ x).ofLp - a) (P₁ i) -
                c * conj (pointZ x i) * eval ((pointZ x).ofLp - a) P₀)
              (fun i ↦ ∑ j, pointU x j * eval ((pointZ x).ofLp - a) (P₂ i j) -
                c * (s * (1 - (x t : ℂ) ^ 2 + 2 * x t * Complex.I) / (1 + (x t : ℂ) ^ 2) *
                    conj (pointU x i) * eval ((pointZ x).ofLp - a) P₀ +
                  conj (pointZ x i) * ∑ j, pointU x j * eval ((pointZ x).ofLp - a) (P₁ j)))
              w) =
            WithLp.toLp 2 fun i ↦ eval x (N i) / eval x D := by
  obtain ⟨N, D, hN, hD, hND⟩ := exists_complexToRealEuclidean_eval_div_eval_ofReal
    (polyBadParameterNumerator (k := k) c s a P₀ P₁ P₂) (polyBadParameterDenom c s)
  have hden := totalDegree_polyBadParameterDenom_le (k := k) c s
  refine ⟨N, D, fun i ↦ (hN i).trans ?_, hD.trans (by nlinarith), fun x hz hu ↦ ⟨?_, ?_⟩⟩
  · rcases i with i | i <;>
    · have := totalDegree_polyBadParameterNumerator_le (k := k) c s a h₀ h₁ h₂ i
      simp only [Sum.elim_inl, Sum.elim_inr]
      nlinarith
  · have h := two_inv_pow_le_norm_aeval_polyBadParameterDenom (c := c) hz hu hs
    rw [aeval_eq_eval] at h
    rw [(hND x).1, Complex.normSq_eq_norm_sq]
    gcongr
  · intro w hw
    have hsol := badParameterSolution_eq_aeval_div hz hu hs a P₀ P₁ P₂ hw
    simp only [aeval_eq_eval] at hsol
    rw [← WithLp.toLp_ofLp (p := 2) (TauCeti.complexToRealEuclideanIsometry _ _)]
    refine congrArg (WithLp.toLp 2) (funext fun i ↦ ?_)
    rw [← (hND x).2 i, TauCeti.complexToRealEuclideanIsometry_apply]
    simp only [← hsol]

end RealCoordinates

end BadParameterChartVar

end SymplecticGeometry

end
