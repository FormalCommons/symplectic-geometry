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
import SymplecticGeometry.Analysis.Complex.MvPolynomial.RealCoordinates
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
their denominators are bounded below by a positive constant depending only on `n`. This is the
form in which `exists_forall_le_dist_eval_div_of_finite`, of
`Analysis/InnerProductSpace/Avoidance.lean`, applies to them.

## Proof

Normalize `v = λ • u` at a coordinate `k` of largest norm
(`EuclideanSpace.exists_forall_norm_apply_le_and_eq_smul`), so that `u k = 1`, `‖u j‖ ≤ 1` and
`‖λ‖ ≥ 1 / √n`, and write `μ = conj λ / λ` in one of the two rational charts of the circle
(`Complex.exists_conj_div_self_eq_mul_one_sub_sq_add_two_mul_I_div`), with parameter `τ`. By
`fderiv_gaussianDel_quadraticPerturbation_apply_smul`, the defect of the second equation of bad
parameters in the direction `u` is at most `√n η`, so `norm_badParameterSolution_sub_le` moves
`w` by at most `C η` to `badParameterSolution c z u μ k (U z) L' w`. This keeps the coordinates
`w (.inr e)` with `k ∉ e`, so at the chart point `BadParameterChartVar.mkPoint z u τ w` it is the
quotient of polynomials of `BadParameterChartVar.badParameterSolution_eq_aeval_div`, whose real
coordinates are quotients of real polynomials by
`MvPolynomial.exists_complexToRealEuclidean_eval_div_eval_ofReal`.

## Main results

* `SymplecticGeometry.norm_mul_norm_sub_badParameterDeriv_le`: the defect of the second equation
  of bad parameters in the direction `u` is at most that in the direction `l • u` divided by
  `‖l‖`.
* `SymplecticGeometry.exists_forall_dist_eval_div_le_of_norm_sub_le`: the statement above.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open ComplexConjugate MvPolynomial

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The defect of the second equation of bad parameters in a direction `l • u`, `l ≠ 0`, bounds
`‖l‖` times the defect in the direction `u`: with `μ = conj l / l`, `‖l‖` times the sup norm of
`L' - badParameterDeriv c μ w z u` is at most `‖L z (l • u) - DW_w(z) (l • u)‖`, where `L` is the
model derivative of `exists_mvPolynomial_model_gaussianDel`, `L'` its value in the direction `u`
with `conj (u i)` scaled by `μ`, and `W_w = gaussianDel c (quadraticPerturbation w)`. -/
theorem norm_mul_norm_sub_badParameterDeriv_le {l : ℂ} (hl : l ≠ 0) (c : ℝ) (a : σ → ℂ)
    (P₀ : MvPolynomial σ ℂ) (P₁ : σ → MvPolynomial σ ℂ) (P₂ : σ → σ → MvPolynomial σ ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z u : EuclideanSpace ℂ σ) :
    ‖l‖ * ‖(fun i ↦ ∑ j, u j * eval (z.ofLp - a) (P₂ i j) -
        c * (conj l / l * conj (u i) * eval (z.ofLp - a) P₀ +
          conj (z i) * ∑ j, u j * eval (z.ofLp - a) (P₁ j))) -
        badParameterDeriv c (conj l / l) w z u‖ ≤
      ‖(WithLp.toLp 2 fun i ↦ ∑ j, (l • u) j * eval (z.ofLp - a) (P₂ i j) -
          c * (conj ((l • u) i) * eval (z.ofLp - a) P₀ +
            conj (z i) * ∑ j, (l • u) j * eval (z.ofLp - a) (P₁ j)) : EuclideanSpace ℂ σ) -
        fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z (l • u)‖ := by
  rw [← le_div_iff₀' (norm_pos_iff.2 hl)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [le_div_iff₀' (norm_pos_iff.2 hl)]
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
  rw [PiLp.sub_apply, fderiv_gaussianDel_quadraticPerturbation_apply_smul hl, PiLp.toLp_apply,
    Pi.sub_apply, ← norm_mul, mul_sub]
  congr 2
  simp only [PiLp.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
  field_simp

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
  set K : ℝ := Fintype.card (σ ⊕ Sym2 σ) * (2 * n + (2 * n * (n + n ^ 2) + 2) *
    (n.factorial * 3 ^ n * (n + 1)))
  refine ⟨K * (1 + √n), 15 * (n + 1), ((2⁻¹ : ℝ) ^ (n + 1)) ^ 2, by positivity,
    fun c a d P₀ P₁ P₂ h₀ h₁ h₂ ↦ ?_⟩
  choose N D hN hD hND using fun (k : σ) (s : ℂ) ↦
    exists_complexToRealEuclidean_eval_div_eval_ofReal
      (BadParameterChartVar.polyBadParameterNumerator (k := k) c s a P₀ P₁ P₂)
      (BadParameterChartVar.polyBadParameterDenom c s)
  let e (k : σ) : BadParameterChartVar k ≃ Fin (n ^ 2 + 3 * n - 1) :=
    Fintype.equivFinOfCardEq (card_badParameterChartVar k)
  let sgn : Bool → ℂ := fun β ↦ if β then 1 else -1
  have hdeg (k : σ) (s : ℂ) : (BadParameterChartVar.polyBadParameterDenom (k := k) c s).totalDegree
      ≤ 7 * (n + 1) * (d + 1) :=
    (BadParameterChartVar.totalDegree_polyBadParameterDenom_le c s).trans (by nlinarith)
  refine ⟨fun l i ↦ rename (e l.1) (N l.1 (sgn l.2) i), fun l ↦ rename (e l.1) (D l.1 (sgn l.2)),
    fun l i ↦ ?_, fun l ↦ ?_, ?_⟩
  · refine (totalDegree_rename_le _ _).trans ((hN _ _ i).trans ?_)
    have := hdeg l.1 (sgn l.2)
    rcases i with i | i <;>
    · have := BadParameterChartVar.totalDegree_polyBadParameterNumerator_le (k := l.1) (sgn l.2)
        (c := c) a h₀ h₁ h₂ i
      simp only [Sum.elim_inl, Sum.elim_inr]
      nlinarith
  · refine (totalDegree_rename_le _ _).trans ((hD _ _).trans ?_)
    have := hdeg l.1 (sgn l.2)
    nlinarith
  intro η w z v hz hv hU hL
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨k, -, hvk, u, huk, hu, hvu⟩ := EuclideanSpace.exists_forall_norm_apply_le_and_eq_smul hv0
  set lam := v k
  have hlam : 1 ≤ √n * ‖lam‖ := hv ▸ hvk
  have hlam0 : lam ≠ 0 := by rintro h; rw [h, norm_zero, mul_zero] at hlam; linarith
  obtain ⟨s, hs, τ, -, hμ⟩ := Complex.exists_conj_div_self_eq_mul_one_sub_sq_add_two_mul_I_div hlam0
  have hs1 : ‖s‖ ≤ 1 := by rcases hs with rfl | rfl <;> simp
  set β : Bool := decide (s = 1)
  have hsgn : sgn β = s := by
    rcases hs with rfl | rfl
    · simp [sgn, β]
    · simp [sgn, β, show (-1 : ℂ) ≠ 1 by norm_num]
  set x : BadParameterChartVar k → ℝ := BadParameterChartVar.mkPoint z u τ fun e ↦ w (.inr e)
  have hxz : BadParameterChartVar.pointZ x = z := BadParameterChartVar.pointZ_mkPoint _ _ _ _
  have hxu : BadParameterChartVar.pointU x = u := BadParameterChartVar.pointU_mkPoint huk _ _ _
  have hxw (e : Sym2 σ) (he : k ∉ e) :
      w (.inr e) = BadParameterChartVar.readW (fun i ↦ (x i : ℂ)) e :=
    (BadParameterChartVar.readW_mkPoint (w := fun e ↦ w (.inr e)) _ _ _ he).symm
  have hzx : 4 * (n + 1) * (|c| + 1) * ‖BadParameterChartVar.pointZ x‖ ≤ 1 := by rwa [hxz]
  have hux : ∀ j, ‖BadParameterChartVar.pointU x j‖ ≤ 1 := by rwa [hxu]
  have hsol := BadParameterChartVar.badParameterSolution_eq_aeval_div hzx hux hs1 a P₀ P₁ P₂ hxw
  have hden := BadParameterChartVar.two_inv_pow_le_norm_aeval_polyBadParameterDenom hzx hux hs1
  have hxt : x BadParameterChartVar.t = τ := BadParameterChartVar.mkPoint_t _ _ _ _
  simp only [hxz, hxu, hxt, ← hμ, aeval_eq_eval] at hsol hden
  have hevx (p : MvPolynomial (BadParameterChartVar k) ℝ) :
      eval (x ∘ (e k).symm) (rename (e k) p) = eval x p := by
    rw [eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  refine ⟨(k, β), x ∘ (e k).symm, ?_, ?_⟩
  · simp only [hevx, hsgn, (hND k s x).1, Complex.normSq_eq_norm_sq]
    gcongr
  -- The defects of the equations of bad parameters at `u` and `μ`.
  set μ := conj lam / lam
  set p : EuclideanSpace ℂ σ := WithLp.toLp 2 fun i ↦ eval (z.ofLp - a) (P₁ i) -
    c * conj (z i) * eval (z.ofLp - a) P₀
  set q : σ → ℂ := fun i ↦ ∑ j, u j * eval (z.ofLp - a) (P₂ i j) -
    c * (μ * conj (u i) * eval (z.ofLp - a) P₀ + conj (z i) * ∑ j, u j * eval (z.ofLp - a) (P₁ j))
  have hq : ‖q - badParameterDeriv c μ w z u‖ ≤ √n * η := by
    have h := (norm_mul_norm_sub_badParameterDeriv_le hlam0 c a P₀ P₁ P₂ w z u).trans
      (hvu ▸ hL)
    nlinarith [norm_nonneg (q - badParameterDeriv c μ w z u), Real.sqrt_nonneg n,
      (norm_nonneg _).trans hU]
  have hmove := norm_badParameterSolution_sub_le (μ := μ) hz huk hu (by
    rw [hμ]; exact (Complex.norm_mul_one_sub_sq_add_two_mul_I_div s τ).trans_le hs1) p q w
  -- The real coordinates of the moved parameter are the quotients.
  have hvec : (WithLp.toLp 2 fun i ↦ eval (x ∘ (e k).symm) (rename (e k) (N k (sgn β) i)) /
      eval (x ∘ (e k).symm) (rename (e k) (D k (sgn β))) : EuclideanSpace ℝ _) =
      TauCeti.complexToRealEuclideanIsometry _ (badParameterSolution c z u μ k p q w) := by
    refine PiLp.ext fun i ↦ ?_
    rw [PiLp.toLp_apply, hevx, hevx, hsgn, ← (hND k s x).2 i,
      TauCeti.complexToRealEuclideanIsometry_apply]
    simp only [← hsol]
  rw [hvec, LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm]
  refine hmove.trans ?_
  calc K * (‖p - gaussianDel c (quadraticPerturbation w) z‖ + ‖q - badParameterDeriv c μ w z u‖)
      ≤ K * (η + √n * η) := by gcongr
    _ = K * (1 + √n) * η := by ring

end SymplecticGeometry

end
