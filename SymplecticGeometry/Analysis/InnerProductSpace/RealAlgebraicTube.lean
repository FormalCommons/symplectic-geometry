/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.MvPolynomial
import SymplecticGeometry.Analysis.Polynomial.Markov
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Balls inside tubes around real algebraic hypersurfaces

Let `P` be a nonzero real polynomial of total degree at most `D` on `EuclideanSpace ℝ ι`. If a
ball of radius `r > 0` lies in the `t`-thickening of the zero set of `P`, then
`r ≤ 8 * D ^ 2 * t` (`MvPolynomial.le_eight_mul_sq_mul_of_ball_subset_thickening`). The constant
does not depend on `ι`. This is the real counterpart of
`MvPolynomial.measureReal_ball_mul_le_of_ball_subset_thickening`, which is about complex
polynomials and goes through the volume of the tube.

## Proof

Fix `0 < s < r` and let `K` be the closed ball of radius `s` about the centre. The largest value
`M` of `|P|` on `K` is reached at some `x₀`, and `M > 0` because `P` does not vanish on any
nonempty open set (Tau Ceti's `MvPolynomial.dense_setOf_eval_ne_zero`). For `y ∈ K`, the
restriction `u ↦ P (x₀ + u • (y - x₀))` is a polynomial of degree at most `D` bounded by `M` on
`[0, 1]` (Tau Ceti's `MvPolynomial.eval_aeval_C_add_C_mul_X` and
`MvPolynomial.natDegree_eval₂_C_add_C_mul_X_le`), so by Markov's inequality
(`Polynomial.abs_eval_derivative_le_of_forall_mem_Icc`) its derivative is at most
`4 * D ^ 2 * M` there. With `λ = 1 / (8 * D ^ 2)` the mean value theorem gives
`M / 2 ≤ |P (x₀ + λ • (y - x₀))|`. So `P` has no zero on the image of `K` under the homothety of
centre `x₀` and ratio `λ`, a closed ball of radius `λ * s` whose centre lies in `K`, hence in the
thickening. This forces `λ * s < t`.

The bound is much weaker than the bounds on the volume of the whole tube of Wongkew and Lotz,
which are given here as context only.

## References

* [P. Borwein, T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, 1995], §5.1
* [Y. Wongkew, *Volumes of tubular neighbourhoods of real algebraic varieties*, Pacific J. Math.
  159 (1993)]
* [M. Lotz, *On the volume of tubular neighborhoods of real algebraic varieties*, Proc. Amer.
  Math. Soc. 143 (2015)]
-/

public section

namespace MvPolynomial

open Metric Set

variable {ι : Type*} [Fintype ι]

/-- The key estimate: if `|P| ≤ M` on the closed ball `K`, with `x₀ ∈ K` and `M = |P x₀|`, then
`|P| ≥ M / 2` on the image of `K` under the homothety of centre `x₀` and ratio
`1 / (8 * D ^ 2)`. -/
private theorem half_le_abs_eval_homothety {P : MvPolynomial ι ℝ} {D : ℕ}
    (hPD : P.totalDegree ≤ D) {x x₀ y : EuclideanSpace ℝ ι} {s : ℝ}
    (hx₀ : x₀ ∈ closedBall x s) (hy : y ∈ closedBall x s)
    (hle : ∀ z ∈ closedBall x s, |eval z.ofLp P| ≤ |eval x₀.ofLp P|) :
    |eval x₀.ofLp P| / 2 ≤ |eval (x₀ + (1 / (8 * D ^ 2) : ℝ) • (y - x₀)).ofLp P| := by
  set M := |eval x₀.ofLp P|
  set g : Polynomial ℝ := aeval (fun i ↦ Polynomial.C (x₀.ofLp i) +
    Polynomial.C ((y - x₀).ofLp i) * Polynomial.X) P
  have hg (u : ℝ) : g.eval u = eval (x₀ + u • (y - x₀)).ofLp P := by
    simp only [g, eval_aeval_C_add_C_mul_X, WithLp.ofLp_add, WithLp.ofLp_smul]
  have hgdeg : g.natDegree ≤ D := by
    refine le_trans ?_ hPD
    simpa only [g, aeval_def, Polynomial.algebraMap_eq, RingHomCompTriple.comp_eq, coe_eval₂Hom]
      using natDegree_eval₂_C_add_C_mul_X_le P (RingHom.id ℝ) x₀.ofLp (y - x₀).ofLp
  have hgM : ∀ u ∈ Icc (0 : ℝ) 1, |g.eval u| ≤ M := fun u hu ↦ by
    rw [hg]
    exact hle _ ((convex_closedBall x s).add_smul_sub_mem hx₀ hy hu)
  have hder : ∀ u ∈ Icc (0 : ℝ) 1, |g.derivative.eval u| ≤ 4 * D ^ 2 * M := fun u hu ↦ by
    simpa using Polynomial.abs_eval_derivative_le_of_forall_mem_Icc hgdeg zero_lt_one hgM hu
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, div_zero, zero_smul, add_zero]
    have := abs_nonneg (eval x₀.ofLp P)
    linarith
  set lam : ℝ := 1 / (8 * D ^ 2)
  have hlam0 : 0 < lam := by positivity
  obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope (f := fun u ↦ g.eval u) (hab := hlam0)
    (hfc := (Polynomial.differentiable g).continuous.continuousOn)
    (hfd := (Polynomial.differentiable g).differentiableOn)
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    nlinarith
  rw [Polynomial.deriv, sub_zero, eq_div_iff hlam0.ne'] at hceq
  have h1 := hder c ⟨hc.1.le, hc.2.le.trans hlam1⟩
  have h2 : |g.eval lam - g.eval 0| ≤ M / 2 := by
    rw [← hceq, abs_mul, abs_of_pos hlam0]
    calc |g.derivative.eval c| * lam ≤ 4 * D ^ 2 * M * lam := by gcongr
      _ = M / 2 := by simp only [lam]; field_simp; ring
  have h0 : g.eval 0 = eval x₀.ofLp P := by rw [hg, zero_smul, add_zero]
  rw [← hg]
  have h3 : M = |g.eval 0| := by rw [h0]
  have h4 := abs_sub_abs_le_abs_sub (g.eval 0) (g.eval lam)
  rw [abs_sub_comm] at h4
  linarith

/-- **Balls inside tubes around real algebraic hypersurfaces.** If `P` is a nonzero real
polynomial of total degree at most `D` and the ball of radius `r > 0` about `x` lies in the
`t`-thickening of the zero set of `P`, then `r ≤ 8 * D ^ 2 * t`. -/
theorem le_eight_mul_sq_mul_of_ball_subset_thickening {P : MvPolynomial ι ℝ}
    (hP : P ≠ 0) {D : ℕ} (hPD : P.totalDegree ≤ D) {x : EuclideanSpace ℝ ι}
    {r t : ℝ} (hr : 0 < r)
    (h : ball x r ⊆ thickening t {y : EuclideanSpace ℝ ι | eval y.ofLp P = 0}) :
    r ≤ 8 * D ^ 2 * t := by
  have hfc : Continuous fun y : EuclideanSpace ℝ ι ↦ eval y.ofLp P :=
    (continuous_eval P).comp (PiLp.continuous_ofLp 2 _)
  have hD : 1 ≤ D := by
    obtain ⟨z, hz, -⟩ := mem_thickening_iff.mp (h (mem_ball_self hr))
    by_contra! hD0
    have h0 : P.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [mem_ofPred_eq, h0, eval_C] at hz
    exact hP (by rw [h0, hz, map_zero])
  suffices H : ∀ s, 0 < s → s < r → s < 8 * D ^ 2 * t by
    refine le_of_forall_lt fun c hc ↦ ?_
    exact (le_max_left c (r / 2)).trans_lt
      (H _ (lt_max_of_lt_right (half_pos hr)) (max_lt hc (half_lt_self hr)))
  intro s hs hsr
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall x s).exists_isMaxOn
    (nonempty_closedBall.2 hs.le) hfc.abs.continuousOn
  have hle : ∀ z ∈ closedBall x s, |eval z.ofLp P| ≤ |eval x₀.ofLp P| := fun z hz ↦ hmax hz
  set M := |eval x₀.ofLp P|
  have hMpos : 0 < M := by
    refine (abs_nonneg _).lt_of_ne fun h0 ↦ ?_
    have hU : IsOpen (WithLp.toLp 2 ⁻¹' ball x s : Set (ι → ℝ)) :=
      isOpen_ball.preimage (PiLp.continuous_toLp 2 _)
    have hxU : x.ofLp ∈ (WithLp.toLp 2 ⁻¹' ball x s : Set (ι → ℝ)) := by
      rw [mem_preimage, WithLp.toLp_ofLp]
      exact mem_ball_self hs
    obtain ⟨v, hv, hvU⟩ := (dense_setOf_eval_ne_zero P hP).exists_mem_open hU ⟨_, hxU⟩
    have := hle (WithLp.toLp 2 v) (ball_subset_closedBall hvU)
    rw [WithLp.ofLp_toLp] at this
    exact hv (abs_nonpos_iff.mp (this.trans h0.symm.le))
  set lam : ℝ := 1 / (8 * D ^ 2)
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    nlinarith
  have hc : x₀ + lam • (x - x₀) ∈ ball x r := closedBall_subset_ball hsr
    ((convex_closedBall x s).add_smul_sub_mem hx₀ (mem_closedBall_self hs.le) ⟨hlam0.le, hlam1⟩)
  obtain ⟨z, hz, hdist⟩ := mem_thickening_iff.mp (h hc)
  by_contra! hst
  have hts : t ≤ lam * s := by
    calc t = lam * (8 * D ^ 2 * t) := by simp only [lam]; field_simp
      _ ≤ lam * s := by gcongr
  set y := x₀ + lam⁻¹ • (z - x₀)
  have hy : y ∈ closedBall x s := by
    have hyx : y - x = lam⁻¹ • (z - (x₀ + lam • (x - x₀))) := by
      simp only [y, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul]
      abel
    rw [mem_closedBall, dist_eq_norm, hyx, norm_smul, ← dist_eq_norm, Real.norm_eq_abs,
      abs_inv, abs_of_pos hlam0, inv_mul_le_iff₀ hlam0, dist_comm]
    linarith
  have hzy : x₀ + lam • (y - x₀) = z := by
    simp only [y, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul,
      add_sub_cancel]
  have := half_le_abs_eval_homothety hPD hx₀ hy hle
  rw [hzy, mem_ofPred_eq.mp hz, abs_zero] at this
  linarith

end MvPolynomial

end
