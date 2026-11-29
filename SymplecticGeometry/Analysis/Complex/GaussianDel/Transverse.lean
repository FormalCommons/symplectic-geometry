/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.FDeriv.RealTransverse
public import SymplecticGeometry.Analysis.Complex.GaussianDel.Basic
public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
import SymplecticGeometry.Data.Sym.Card
import SymplecticGeometry.Analysis.Complex.GaussianDel.PolynomialModel
import SymplecticGeometry.Analysis.Complex.GaussianDel.RationalImage
import SymplecticGeometry.Analysis.Complex.Wirtinger.JetNorm
import SymplecticGeometry.Analysis.InnerProductSpace.Avoidance
import SymplecticGeometry.Analysis.SpecialFunctions.Log.PolylogDegree

/-!
# The local step of Giroux's Lemma 14

Let `f : ℂⁿ → ℂ` be `C³` on the unit ball, with `2`-jet at most `1`, and with conjugate
Wirtinger derivatives `∂̄ⱼ f` whose `2`-jets are at most `η = δ / log (1 / δ) ^ p`. This file
proves that a quadratic perturbation `f - quadraticPerturbation w` with `‖w‖ ≤ δ` makes the
Gaussian `(1,0)`-derivative `gaussianDel c (f - quadraticPerturbation w)` real transverse to `0`
with constant `η` on a ball `closedBall 0 r₀`, where `r₀` and `p` depend only on `c` and `n`.
This is the local estimate behind Lemma 14 of [Giroux2017, Section B], proved by Donaldson's
quantitative Sard argument [Donaldson1996] in its real form.

## Main result

* `SymplecticGeometry.exists_isRealTransverseOn_gaussianDel_sub`: the statement above.

## Proof

Cover `closedBall 0 r₀` by finitely many small polydiscs (`exists_finset_polydisc_cover`); the
cover depends only on `r₀` and `n`. With `d = ⌈3 log (1 / δ)⌉₊`, the jet of `f` is within
`K (η + (d + 1) / 2 ^ d)` of polynomial models `U` and `L` on each polydisc
(`exists_mvPolynomial_model_gaussianDel`, whose pointwise hypotheses come from the jet norms by
`norm_wirtingerDeriv_single_le_of_jetNormAt_le` and
`norm_conjWirtingerDeriv_single_le_of_jetNormAt_le`). If `w` failed to be
transverse at `z`, it would be nearly bad for the model there, so by
`exists_forall_dist_eval_div_le_of_norm_sub_le` it would lie close to the image of one of finitely
many real rational maps of degree `O(d)` in one real variable fewer than `w` has. Real avoidance
(`exists_forall_le_dist_eval_div_of_finite`) gives `w` with `‖w‖ ≤ δ` at distance at least
`δ / (C d ^ a)` from all these images, and `Real.eventually_mul_pow_mul_add_div_two_pow_lt`, with
`p = a + 1`, shows that the two bounds are incompatible for small `δ`. When `n = 0`, every vector
is `0` and the claim is trivial.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
-/

public section

open TauCeti ComplexConjugate Metric MvPolynomial Filter Topology

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The error of the polynomial model of `gaussianDel` at a point of norm at most `1`, with jet
bound `1`, radius `ρ ≤ 1` and conjugate bound `0 ≤ ε ≤ 1`, is at most a constant times
`ε + (d + 1) / 2 ^ d`. -/
private theorem model_error_le {n : ℕ} {c ρ ε t : ℝ} (d : ℕ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (ht : t ≤ 1) :
    ((n : ℝ) + 1) ^ 2 * (1 + |c|) * (1 + t) *
        (4 * 2 ^ n * (ρ * ε + (1 + d) * (1 + ρ * ε) / 2 ^ d) + ε) ≤
      2 * ((n : ℝ) + 1) ^ 2 * (1 + |c|) * (8 * 2 ^ n + 1) *
        (ε + ((d : ℝ) + 1) / 2 ^ d) := by
  have hρε : ρ * ε ≤ ε := mul_le_of_le_one_left hε0 hρ
  have hX : 0 ≤ ((d : ℝ) + 1) / 2 ^ d := by positivity
  have h1 : (1 + d) * (1 + ρ * ε) / 2 ^ d ≤ 2 * (((d : ℝ) + 1) / 2 ^ d) := by
    rw [mul_div_assoc', mul_comm 2, add_comm (1 : ℝ)]
    gcongr
    linarith
  have h2 : 4 * 2 ^ n * (ρ * ε + (1 + d) * (1 + ρ * ε) / 2 ^ d) + ε ≤
      (8 * 2 ^ n + 1) * (ε + ((d : ℝ) + 1) / 2 ^ d) := by
    have : (0 : ℝ) ≤ 2 ^ n := by positivity
    nlinarith
  calc ((n : ℝ) + 1) ^ 2 * (1 + |c|) * (1 + t) *
        (4 * 2 ^ n * (ρ * ε + (1 + d) * (1 + ρ * ε) / 2 ^ d) + ε)
      ≤ ((n : ℝ) + 1) ^ 2 * (1 + |c|) * 2 * ((8 * 2 ^ n + 1) * (ε + ((d : ℝ) + 1) / 2 ^ d)) := by
        have : 0 ≤ 4 * 2 ^ n * (ρ * ε + (1 + d) * (1 + ρ * ε) / 2 ^ d) + ε := by positivity
        gcongr
        linarith
    _ = _ := by ring

/-- A parameter `w` that is not nearly bad at `z` in direction `v`: if the values `U` and
`L` of a model of `gaussianDel c f` and of its derivative are within `e` of them, and no
`(e + η)`-perturbation of the model makes `w` bad, then at a point where
`gaussianDel c f - gaussianDel c (quadraticPerturbation w)` is `η`-small its derivative is at
least `η` on `v`. -/
private theorem le_norm_fderiv_gaussianDel_sub {c e η : ℝ} {f : EuclideanSpace ℂ σ → ℂ}
    {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)} {z v U L : EuclideanSpace ℂ σ}
    (hf : DifferentiableAt ℝ (gaussianDel c f) z)
    (hU : ‖gaussianDel c f z - U‖ ≤ e) (hL : ‖fderiv ℝ (gaussianDel c f) z v - L‖ ≤ e)
    (hz : ‖(gaussianDel c f - gaussianDel c (quadraticPerturbation w)) z‖ ≤ η)
    (hbad : ‖U - gaussianDel c (quadraticPerturbation w) z‖ ≤ e + η →
      ‖L - fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z v‖ ≤ e + η → False) :
    η ≤ ‖fderiv ℝ (gaussianDel c f - gaussianDel c (quadraticPerturbation w)) z v‖ := by
  rw [fderiv_sub hf (differentiable_gaussianDel_quadraticPerturbation c w z),
    sub_apply]
  rw [Pi.sub_apply] at hz
  refine le_of_not_gt fun hlt ↦ hbad ?_ ?_
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (gaussianDel c f z) _).trans
      (add_le_add ((norm_sub_rev _ _).trans_le hU) hz)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (gaussianDel c f) z v) _).trans
      (add_le_add ((norm_sub_rev _ _).trans_le hL) hlt.le)

/-- The comparison of constants: if `δ / (C₂ d' ^ a)` is at most `C₁` times the defect
`K (η + (d + 1) / 2 ^ d) + η`, where `d' = (D₀ + 1) (d + 1)`, then `δ` is at most a constant
times `(d + 1) ^ a (η + (d + 1) / 2 ^ d)`. -/
private theorem le_mul_pow_mul_add_div_two_pow {C₁ C₂ K η δ : ℝ} {D₀ d a : ℕ} (hC₂ : 0 < C₂)
    (hK : 0 ≤ K) (hη : 0 ≤ η)
    (h : δ / (C₂ * (((D₀ + 1) * (d + 1) : ℕ) : ℝ) ^ a) ≤
      C₁ * (K * (η + ((d : ℝ) + 1) / 2 ^ d) + η)) :
    δ ≤ C₂ * ((D₀ : ℝ) + 1) ^ a * |C₁| * (K + 1) * ((d : ℝ) + 1) ^ a *
      (η + ((d : ℝ) + 1) / 2 ^ d) := by
  set X := ((d : ℝ) + 1) / 2 ^ d
  have hX : 0 ≤ X := by positivity
  have hd' : (((D₀ + 1) * (d + 1) : ℕ) : ℝ) = ((D₀ : ℝ) + 1) * ((d : ℝ) + 1) := by push_cast; ring
  rw [hd'] at h
  have hpos : 0 < C₂ * (((D₀ : ℝ) + 1) * ((d : ℝ) + 1)) ^ a := by positivity
  rw [div_le_iff₀' hpos] at h
  calc δ ≤ C₂ * (((D₀ : ℝ) + 1) * ((d : ℝ) + 1)) ^ a * (|C₁| * ((K + 1) * (η + X))) := by
        refine h.trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
        exact (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by nlinarith)).trans
          (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg C₁))
    _ = _ := by rw [mul_pow]; ring

variable (σ) in
omit [DecidableEq σ] in
/-- A radius `0 < r₀ ≤ 1 / 8` with `4 (n + 1) (|c| + 1) r₀ ≤ 1`, as the rational images ask, and
a finite cover of `closedBall 0 r₀` by polydiscs of radius `ρ / 4`, for some `0 < ρ ≤ 1`,
whose concentric polydiscs of radius `ρ` lie in the unit ball. -/
private theorem exists_radius_polydisc_cover (c : ℝ) :
    ∃ r₀ > 0, 4 * (Fintype.card σ + 1) * (|c| + 1) * r₀ ≤ 1 ∧ r₀ ≤ 1 / 8 ∧
      ∃ ρ > 0, ρ ≤ 1 ∧ ∃ T : Finset (σ → ℂ),
        (∀ a ∈ T, ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall a ρ → z ∈ ball 0 1) ∧
        ∀ z ∈ closedBall (0 : EuclideanSpace ℂ σ) r₀, ∃ a ∈ T, z.ofLp ∈ closedBall a (ρ / 4) := by
  set n := Fintype.card σ
  set r₀ : ℝ := 1 / (8 * (n + 1) * (|c| + 1))
  have hr₀ : 0 < r₀ := by positivity
  have hr₀c : 4 * (n + 1) * (|c| + 1) * r₀ ≤ 1 := by
    simp only [r₀]
    rw [mul_one_div, div_le_one (by positivity)]
    nlinarith [abs_nonneg c]
  have hr₀1 : r₀ ≤ 1 / 8 := by
    simp only [r₀]
    gcongr
    nlinarith [abs_nonneg c, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set ρ : ℝ := 1 / (4 * (n + 1))
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    simp only [ρ]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hρr : (n : ℝ) * ρ < 1 / 2 := by
    simp only [ρ]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨T, hT, hcov⟩ := exists_finset_polydisc_cover (isCompact_closedBall (0 : _) r₀) hρ hρr
  have hTball : thickening (1 / 2) (closedBall (0 : EuclideanSpace ℂ σ) r₀) ⊆ ball 0 1 := by
    rw [thickening_closedBall (by norm_num) hr₀.le]
    exact ball_subset_ball (by linarith)
  exact ⟨r₀, hr₀, hr₀c, hr₀1, ρ, hρ, hρ1, T, fun a ha z hz ↦ hTball (by simpa using hT a ha _ hz),
    hcov⟩

variable (σ) in
/-- **The local step of Giroux's Lemma 14.** For every `c : ℝ` there are `r₀ > 0`, `p > 0` and
`δ₀ > 0`, depending only on `c` and `n = card σ`, with the following property. Let `0 < δ < δ₀`
and `η = δ / log (1 / δ) ^ p`, and let `f : ℂⁿ → ℂ` be real `C³` with `2`-jet norm at most `1` at
every point of the unit ball, where also each conjugate Wirtinger derivative
`y ↦ ∂̄ⱼ f(y)` has `2`-jet norm at most `η`. Then some `w` with `‖w‖ ≤ δ` makes
`gaussianDel c (f - quadraticPerturbation w)` real transverse to `0` with constant `η` on
`closedBall 0 r₀`. -/
theorem exists_isRealTransverseOn_gaussianDel_sub (c : ℝ) :
    ∃ r₀ > 0, ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ f : EuclideanSpace ℂ σ → ℂ,
        (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 f z ∧ jetNormAt ℝ 2 f z ≤ 1) →
        (∀ z ∈ ball 0 1, ∀ j,
          jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv f y (EuclideanSpace.single j 1)) z ≤
            δ / Real.log (1 / δ) ^ p) →
        ∃ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ δ ∧
          IsRealTransverseOn (δ / Real.log (1 / δ) ^ p)
          (gaussianDel c (fun y ↦ f y - quadraticPerturbation w y)) (closedBall 0 r₀) := by
  set n := Fintype.card σ
  -- If `σ` is empty, every vector is `0`.
  by_cases hσ : n = 0
  · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 hσ
    exact ⟨1, one_pos, 1, one_pos, 1, one_pos, fun δ hδ _ f _ _ ↦
      ⟨0, norm_zero.trans_le hδ.le, .of_subsingleton⟩⟩
  -- The radius, the polydiscs and their cover, which depend only on `c` and `n`.
  obtain ⟨r₀, hr₀, hr₀c, hr₀1, ρ, hρ, hρ1, T, hmem, hcov⟩ := exists_radius_polydisc_cover σ c
  -- The rational images of nearly bad parameters, and real avoidance for them.
  obtain ⟨C₁, D₀, b, hb, hRI⟩ := exists_forall_dist_eval_div_le_of_norm_sub_le σ
  -- The space of parameters has real dimension `n ^ 2 + 3 n`, one more than the charts.
  have hι : Fintype.card ((σ ⊕ Sym2 σ) ⊕ (σ ⊕ Sym2 σ)) =
      Fintype.card (Fin (n ^ 2 + 3 * n - 1)) + 1 := by
    have := Fintype.two_mul_card_sum_sym2 σ
    rw [Fintype.card_sum, Fintype.card_fin]
    have : 1 ≤ n ^ 2 + 3 * n := by nlinarith [Nat.pos_of_ne_zero hσ]
    generalize n ^ 2 = m at *
    omega
  obtain ⟨C₂, hC₂, a, hav⟩ := exists_forall_le_dist_eval_div_of_finite hι (T × (σ × Bool))
  -- The comparison of constants.
  set K : ℝ := 2 * ((n : ℝ) + 1) ^ 2 * (1 + |c|) * (8 * 2 ^ n + 1)
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (Real.eventually_mul_pow_mul_add_div_two_pow_lt
      (C₂ * ((D₀ : ℝ) + 1) ^ a * |C₁| * (K + 1)) (Nat.lt_succ_self a))
  refine ⟨r₀, hr₀, a + 1, a.succ_pos, δ₀, hδ₀, fun δ hδ hδδ₀ f hf hdf ↦ ?_⟩
  obtain ⟨hL1, hlt⟩ := hδ₀' ⟨hδ, hδδ₀⟩
  set L := Real.log (1 / δ)
  set d := ⌈3 * L⌉₊
  set η := δ / L ^ (a + 1)
  have hη0 : 0 ≤ η := by positivity
  have hδ1 : δ < 1 := by
    have h1δ : 1 < 1 / δ := (Real.log_pos_iff (by positivity)).1 (one_pos.trans hL1)
    rwa [lt_div_iff₀ hδ, one_mul] at h1δ
  have hη1 : η ≤ 1 :=
    (div_le_self hδ.le (one_le_pow₀ hL1.le)).trans hδ1.le
  -- The polynomial models on the polydiscs.
  have hmodel (a' : T) := exists_mvPolynomial_model_gaussianDel c (a := a'.val) (M := 1) hη0
    (fun z hz ↦ (hf z (hmem _ a'.prop z hz)).1)
    (fun z hz ↦ norm_wirtingerDeriv_single_le_of_jetNormAt_le
      ((hf z (hmem _ a'.prop z hz)).1.of_le (by norm_num)) (hf z (hmem _ a'.prop z hz)).2)
    (fun z hz ↦ norm_conjWirtingerDeriv_single_le_of_jetNormAt_le
      (hf z (hmem _ a'.prop z hz)).1 (hdf z (hmem _ a'.prop z hz))) d
  choose P₀ P₁ P₂ hP₀ hP₁ hP₂ hP using hmodel
  choose N q hN hq hNq using fun a' : T ↦ hRI c a'.val d (P₀ a') (P₁ a') (P₂ a') (hP₀ a')
    (hP₁ a') (hP₂ a')
  -- The parameter given by real avoidance.
  set d' := (D₀ + 1) * (d + 1)
  have hdd' : D₀ * (d + 1) ≤ d' := Nat.mul_le_mul_right _ (Nat.le_succ D₀)
  obtain ⟨w', hw'δ, hw'⟩ := hav δ hδ d' (Nat.one_le_iff_ne_zero.2 (by positivity))
    (fun k ↦ N k.fst k.snd) (fun k ↦ q k.fst k.snd) (fun k i ↦ (hN k.fst k.snd i).trans hdd')
    (fun k ↦ (hq k.fst k.snd).trans hdd')
  set w := (complexToRealEuclideanIsometry (σ ⊕ Sym2 σ)).symm w'
  refine ⟨w, (LinearIsometryEquiv.norm_map _ _).trans_le hw'δ, ?_⟩
  set W := gaussianDel c (quadraticPerturbation w)
  have hball : closedBall (0 : EuclideanSpace ℂ σ) r₀ ⊆ ball 0 1 :=
    closedBall_subset_ball (by linarith)
  have hGf {z : EuclideanSpace ℂ σ} (hz : z ∈ ball 0 1) :
      DifferentiableAt ℝ (gaussianDel c f) z :=
    (contDiffAt_gaussianDel c (n := 1) ((hf z hz).1.of_le (by norm_num))).differentiableAt
      one_ne_zero
  -- It suffices to prove the claim for `gaussianDel c f - W`, which has the same germs.
  refine IsRealTransverseOn.congr (u := gaussianDel c f - W) ?_ fun z hz ↦ ?_
  swap
  · filter_upwards [isOpen_ball.mem_nhds (hball hz)] with y hy
    exact gaussianDel_sub c ((hf y hy).1.differentiableAt (by norm_num))
      ((differentiable_quadraticPerturbation w).restrictScalars ℝ y)
  refine IsRealTransverseOn.of_forall_norm_eq_one fun z hz hzη v' hv' ↦ ?_
  -- The polydisc of `z` and the model there.
  obtain ⟨a', ha', hza⟩ := hcov z hz
  set A : T := ⟨a', ha'⟩
  have hz0 : ‖z‖ ≤ r₀ := by simpa using hz
  obtain ⟨hU, hL⟩ := hP A z hza
  have hB := model_error_le (n := n) (c := c) d hρ.le hρ1 hη0 hη1 (hz0.trans (by linarith))
  refine le_norm_fderiv_gaussianDel_sub (hGf (hball hz)) (hU.trans hB)
    ((hL v').trans (by rw [hv', mul_one]; exact hB)) hzη fun hU' hL' ↦ ?_
  -- Then `w` is close to a rational image, but avoidance keeps it far from them.
  obtain ⟨l, x, hbx, hdist⟩ := hNq A _ w z v' (hr₀c.trans' (by gcongr)) hv' hU' hL'
  have hfar := hw' (A, l) x (ne_of_gt (hb.trans_le hbx))
  simp only [w, LinearIsometryEquiv.apply_symm_apply] at hdist
  have := le_mul_pow_mul_add_div_two_pow hC₂ (by positivity) hη0 (hfar.trans hdist)
  linarith

end SymplecticGeometry

end
