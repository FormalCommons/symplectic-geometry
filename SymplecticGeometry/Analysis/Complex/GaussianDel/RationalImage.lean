/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.GaussianDel.BadParameters
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
import SymplecticGeometry.Analysis.Complex.Circle
import SymplecticGeometry.Analysis.Complex.GaussianDel.ChartQuotient
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2

/-!
# Nearly bad parameters lie near finitely many real rational images

Fix `c : ℝ`, a centre `a : σ → ℂ` and polynomials `P₀`, `P₁ i`, `P₂ i j` in `MvPolynomial σ ℂ`
of total degree at most `d`, and let `U z` and `L z v` be the model value and model derivative
built from them, as in `exists_mvPolynomial_model_gaussianDel`. A parameter
`w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)` is nearly bad at `z` in the unit direction `v` if
`U z - W_w z` and `L z v - DW_w(z) v` are small, with
`W_w = gaussianDel c (quadraticPerturbation w)`.

This file shows that such a `w` lies within `C η` of the image of one of finitely many rational
maps with real polynomial coordinates in `n ^ 2 + 3 n - 1` real variables, `n = card σ`, one
fewer than the real dimension of the space of parameters, where `η` bounds both defects. The
maps are indexed by the coordinate `k` at which `v` is normalized and by a sign `s = ±1` of the
chart of the circle; their degrees are at most `D₀ (d + 1)` with `D₀` depending only on `n`, and
at the point whose image is that close to `w`, the denominator is at least a positive constant
depending only on `n`. This is the form in which `exists_forall_le_dist_eval_div_of_finite`, of
`Analysis/InnerProductSpace/Avoidance.lean`, applies to them.

## Proof

Normalize `v = λ • u` at a coordinate `k` of largest norm
(`EuclideanSpace.exists_forall_norm_apply_le_and_eq_smul`), so that `u k = 1`, `‖u j‖ ≤ 1` and
`‖λ‖ ≥ 1 / √n`, and write `μ = conj λ / λ` in one of the two rational charts of the circle
(`Complex.exists_conj_div_self_eq_mul_one_sub_sq_add_two_mul_I_div`), with parameter `τ`. By
`norm_mul_norm_sub_badParameterDeriv_le`, the defect of the second equation of bad parameters in
the direction `u` is then at most `√n η` (`exists_norm_sub_badParameterDeriv_le_of_norm_eq_one`),
so `norm_badParameterSolution_sub_le` moves `w` by at most `C η` to
`badParameterSolution c z u μ k (U z) L' w`. This keeps the coordinates `w (.inr e)` with
`k ∉ e`, so at the chart point `BadParameterChartVar.mkPoint z u τ w` its real coordinates are
the quotients of real polynomials of
`BadParameterChartVar.exists_complexToRealEuclideanIsometry_badParameterSolution_eq`.

## Main results

* `SymplecticGeometry.exists_norm_sub_badParameterDeriv_le_of_norm_eq_one`: the normalization of
  a unit direction, with the bound `√n η` on the defect in the normalized direction.
* `SymplecticGeometry.exists_forall_dist_eval_div_le_of_norm_sub_le`: the statement above.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open ComplexConjugate MvPolynomial

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Normalizing the direction.** Let `L z v` be the model derivative of
`exists_mvPolynomial_model_gaussianDel` and `W_w = gaussianDel c (quadraticPerturbation w)`. For a
unit vector `v` there are a coordinate `k`, a vector `u` with `u k = 1` and `‖uⱼ‖ ≤ 1` for all `j`,
a sign `s = ±1` and `τ : ℝ` such that, with `μ = s (1 - τ² + 2 τ i) / (1 + τ²)`, the sup norm of
`L' - badParameterDeriv c μ w z u` is at most `√n ‖L z v - DW_w(z) v‖`, `n = card σ`, where `L'`
is the model derivative in the direction `u` with `conj (u i)` scaled by `μ`. -/
theorem exists_norm_sub_badParameterDeriv_le_of_norm_eq_one (c : ℝ) (a : σ → ℂ)
    (P₀ : MvPolynomial σ ℂ) (P₁ : σ → MvPolynomial σ ℂ) (P₂ : σ → σ → MvPolynomial σ ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) {v : EuclideanSpace ℂ σ}
    (hv : ‖v‖ = 1) :
    ∃ (k : σ) (u : EuclideanSpace ℂ σ) (s : ℂ) (τ : ℝ), u k = 1 ∧ (∀ j, ‖u j‖ ≤ 1) ∧
      (s = 1 ∨ s = -1) ∧
      ‖(fun i ↦ ∑ j, u j * eval (z.ofLp - a) (P₂ i j) -
          c * (s * (1 - (τ : ℂ) ^ 2 + 2 * τ * Complex.I) / (1 + (τ : ℂ) ^ 2) * conj (u i) *
              eval (z.ofLp - a) P₀ + conj (z i) * ∑ j, u j * eval (z.ofLp - a) (P₁ j))) -
        badParameterDeriv c (s * (1 - (τ : ℂ) ^ 2 + 2 * τ * Complex.I) / (1 + (τ : ℂ) ^ 2)) w z u‖ ≤
      √(Fintype.card σ) *
        ‖(WithLp.toLp 2 fun i ↦ ∑ j, v j * eval (z.ofLp - a) (P₂ i j) -
            c * (conj (v i) * eval (z.ofLp - a) P₀ +
              conj (z i) * ∑ j, v j * eval (z.ofLp - a) (P₁ j)) : EuclideanSpace ℂ σ) -
          fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z v‖ := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨k, -, hvk, u, huk, hu, hvu⟩ := EuclideanSpace.exists_forall_norm_apply_le_and_eq_smul hv0
  set l := v k
  have hl : 1 ≤ √(Fintype.card σ) * ‖l‖ := hv ▸ hvk
  have hl0 : l ≠ 0 := by rintro h; rw [h, norm_zero, mul_zero] at hl; linarith
  obtain ⟨s, hs, τ, -, hμ⟩ := Complex.exists_conj_div_self_eq_mul_one_sub_sq_add_two_mul_I_div hl0
  refine ⟨k, u, s, τ, huk, hu, hs, ?_⟩
  rw [← hμ]
  set q : σ → ℂ := fun i ↦ ∑ j, u j * eval (z.ofLp - a) (P₂ i j) -
    c * (conj l / l * conj (u i) * eval (z.ofLp - a) P₀ +
      conj (z i) * ∑ j, u j * eval (z.ofLp - a) (P₁ j))
  -- The model derivative in the direction `l • u` is `l • q`.
  have hq : (fun i ↦ ∑ j, (l • u) j * eval (z.ofLp - a) (P₂ i j) -
      c * (conj ((l • u) i) * eval (z.ofLp - a) P₀ +
        conj (z i) * ∑ j, (l • u) j * eval (z.ofLp - a) (P₁ j))) = l • q := by
    ext i
    simp only [q, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      ← Finset.mul_sum]
    field_simp
  have h := (norm_mul_norm_sub_badParameterDeriv_le (c := c) l q w z u).trans_eq
    (by rw [← hq, ← hvu])
  nlinarith [norm_nonneg (q - badParameterDeriv c (conj l / l) w z u),
    Real.sqrt_nonneg (Fintype.card σ)]

variable (σ) in
/-- **Nearly bad parameters lie near finitely many real rational images.** There are constants
`C`, `D₀` and `b > 0`, depending only on `n = card σ`, such that for every `c : ℝ`, centre
`a : σ → ℂ` and polynomials `P₀`, `P₁ i`, `P₂ i j` of total degree at most `d`, there are real
polynomials `N l i` and `q l` in `n ^ 2 + 3 n - 1` variables, indexed by `l : σ × Bool`, of total
degree at most `D₀ (d + 1)`, with the following property. Let `U z` and `L z v` be the model value
and the model derivative of `exists_mvPolynomial_model_gaussianDel`, and
`W_w = gaussianDel c (quadraticPerturbation w)`. If `4 (n + 1) (|c| + 1) ‖z‖ ≤ 1`, `‖v‖ = 1`,
`‖U z - W_w z‖ ≤ η` and `‖L z v - DW_w(z) v‖ ≤ η`, then some `l` and some real point `x` have
`b ≤ q l (x)` and put the real coordinates of `w` within `C η` of `(N l i (x) / q l (x))ᵢ`. -/
theorem exists_forall_dist_eval_div_le_of_norm_sub_le :
    ∃ C : ℝ, ∃ D₀ : ℕ, ∃ b > (0 : ℝ), ∀ (c : ℝ) (a : σ → ℂ) (d : ℕ) (P₀ : MvPolynomial σ ℂ)
      (P₁ : σ → MvPolynomial σ ℂ) (P₂ : σ → σ → MvPolynomial σ ℂ), P₀.totalDegree ≤ d →
      (∀ i, (P₁ i).totalDegree ≤ d) → (∀ i j, (P₂ i j).totalDegree ≤ d) →
      ∃ (N : σ × Bool → (σ ⊕ Sym2 σ) ⊕ (σ ⊕ Sym2 σ) →
          MvPolynomial (Fin (Fintype.card σ ^ 2 + 3 * Fintype.card σ - 1)) ℝ)
        (q : σ × Bool → MvPolynomial (Fin (Fintype.card σ ^ 2 + 3 * Fintype.card σ - 1)) ℝ),
        (∀ l i, (N l i).totalDegree ≤ D₀ * (d + 1)) ∧ (∀ l, (q l).totalDegree ≤ D₀ * (d + 1)) ∧
        ∀ (η : ℝ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z v : EuclideanSpace ℂ σ),
          4 * (Fintype.card σ + 1) * (|c| + 1) * ‖z‖ ≤ 1 → ‖v‖ = 1 →
          ‖(WithLp.toLp 2 fun i ↦ eval (z.ofLp - a) (P₁ i) -
              c * conj (z i) * eval (z.ofLp - a) P₀ : EuclideanSpace ℂ σ) -
            gaussianDel c (quadraticPerturbation w) z‖ ≤ η →
          ‖(WithLp.toLp 2 fun i ↦ ∑ j, v j * eval (z.ofLp - a) (P₂ i j) -
              c * (conj (v i) * eval (z.ofLp - a) P₀ +
                conj (z i) * ∑ j, v j * eval (z.ofLp - a) (P₁ j)) : EuclideanSpace ℂ σ) -
            fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z v‖ ≤ η →
          ∃ (l : σ × Bool) (x : Fin (Fintype.card σ ^ 2 + 3 * Fintype.card σ - 1) → ℝ),
            b ≤ eval x (q l) ∧
            dist (TauCeti.complexToRealEuclideanIsometry _ w)
                (WithLp.toLp 2 fun i ↦ eval x (N l i) / eval x (q l)) ≤ C * η := by
  set n := Fintype.card σ
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : ℝ} {z u : EuclideanSpace ℂ σ} {μ : ℂ} {k : σ},
      4 * (n + 1) * (|c| + 1) * ‖z‖ ≤ 1 → u k = 1 → (∀ j, ‖u j‖ ≤ 1) → ‖μ‖ ≤ 1 →
      ∀ (p : EuclideanSpace ℂ σ) (q : σ → ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)),
        ‖badParameterSolution c z u μ k p q w - w‖ ≤
          K * (‖p - gaussianDel c (quadraticPerturbation w) z‖ +
            ‖q - badParameterDeriv c μ w z u‖) := by
    refine ⟨_, ?_, fun hz hk hu hμ p q w ↦ norm_badParameterSolution_sub_le hz hk hu hμ p q w⟩
    positivity
  refine ⟨K * (1 + √n), 15 * (n + 1), ((2⁻¹ : ℝ) ^ (n + 1)) ^ 2, by positivity,
    fun c a d P₀ P₁ P₂ h₀ h₁ h₂ ↦ ?_⟩
  have hs (β : Bool) : ‖(if β then 1 else -1 : ℂ)‖ ≤ 1 := by cases β <;> simp
  choose N D hN hD hND using fun (k : σ) (β : Bool) ↦
    BadParameterChartVar.exists_complexToRealEuclideanIsometry_badParameterSolution_eq (k := k) c
      (hs β) a h₀ h₁ h₂
  let e (k : σ) : BadParameterChartVar k ≃ Fin (n ^ 2 + 3 * n - 1) :=
    Fintype.equivFinOfCardEq (card_badParameterChartVar k)
  have hevx (k : σ) (x : BadParameterChartVar k → ℝ) (p : MvPolynomial (BadParameterChartVar k) ℝ) :
      eval (x ∘ (e k).symm) (rename (e k) p) = eval x p := by
    rw [eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  refine ⟨fun l i ↦ rename (e l.1) (N l.1 l.2 i), fun l ↦ rename (e l.1) (D l.1 l.2),
    fun l i ↦ (totalDegree_rename_le _ _).trans ((hN _ _ i).trans_eq (by ring)),
    fun l ↦ (totalDegree_rename_le _ _).trans ((hD _ _).trans_eq (by ring)), ?_⟩
  intro η w z v hz hv hU hL
  obtain ⟨k, u, s, τ, huk, hu, hs1, hq⟩ :=
    exists_norm_sub_badParameterDeriv_le_of_norm_eq_one c a P₀ P₁ P₂ w z hv
  set β : Bool := decide (s = 1)
  have hsβ : (if β then 1 else -1 : ℂ) = s := by
    rcases hs1 with rfl | rfl
    · simp [β]
    · simp [β, show (-1 : ℂ) ≠ 1 by norm_num]
  -- The chart point of `z`, `u`, `τ` and the coordinates of `w` that the right inverse keeps.
  set x : BadParameterChartVar k → ℝ := BadParameterChartVar.mkPoint z u τ fun e ↦ w (.inr e)
  have hxz : BadParameterChartVar.pointZ x = z := BadParameterChartVar.pointZ_mkPoint _ _ _ _
  have hxu : BadParameterChartVar.pointU x = u := BadParameterChartVar.pointU_mkPoint huk _ _ _
  have hxt : x BadParameterChartVar.t = τ := BadParameterChartVar.mkPoint_t _ _ _ _
  obtain ⟨hden, hsol⟩ := hND k β x (by rwa [hxz]) (by rwa [hxu])
  have hsol := hsol w fun e he ↦ (BadParameterChartVar.readW_mkPoint (w := fun e ↦ w (.inr e))
    _ _ _ he).symm
  simp only [hxz, hxu, hxt, hsβ] at hsol
  refine ⟨(k, β), x ∘ (e k).symm, by simpa only [hevx] using hden, ?_⟩
  simp only [hevx, ← hsol]
  rw [LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm]
  refine (hK hz huk hu ?_ _ _ w).trans ?_
  · exact (Complex.norm_mul_one_sub_sq_add_two_mul_I_div s τ).trans_le
      (by rcases hs1 with rfl | rfl <;> simp)
  calc K * (_ + _) ≤ K * (η + √n * η) :=
        mul_le_mul_of_nonneg_left (add_le_add hU (hq.trans (by gcongr))) hK0
    _ = K * (1 + √n) * η := by ring

end SymplecticGeometry

end
