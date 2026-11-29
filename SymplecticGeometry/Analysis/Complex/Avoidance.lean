/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import SymplecticGeometry.Analysis.Complex.Polydisc.HolomorphicApproximation
import SymplecticGeometry.Analysis.Complex.Polydisc.TaylorTruncation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.MeasureTheory.Measure.AlgebraicTube
import SymplecticGeometry.RingTheory.MvPolynomial.ImageHypersurface
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Auroux's avoidance estimate

This file proves Auroux's avoidance estimate: maps from compact sets of `ℂⁿ` to `ℂⁿ⁺¹`, finitely
many, whose conjugate Wirtinger derivatives are small stay, quantitatively, away from some common
small value. Its
first step compares such a map with a polynomial map on polydiscs.

## Main results

* `SymplecticGeometry.exists_mvPolynomial_norm_sub_eval_le`: a `C¹` map
  `G : (σ → ℂ) → EuclideanSpace ℂ ι` with `‖G‖ ≤ M` and conjugate Wirtinger derivatives in the
  coordinate directions bounded by `ε` on the polydisc `closedBall c ρ` is, on the polydisc of a
  quarter of the radius, within `K * (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d)` of a polynomial
  map of degree at most `d` in `z - c`, with `K = card ι * 4 * 2 ^ card σ`.
* `SymplecticGeometry.exists_mvPolynomial_norm_sub_eval_ofLp_le`: the same for a map on
  `EuclideanSpace ℂ σ`, with the polydiscs read in the coordinates `z.ofLp`.
* `SymplecticGeometry.exists_finset_polydisc_cover`: a compact set of `EuclideanSpace ℂ σ` is
  covered by finitely many polydiscs `closedBall c (ρ / 4)` whose polydiscs `closedBall c ρ` lie
  in `thickening r S`, when `card σ * ρ < r`.
* `SymplecticGeometry.exists_infDist_iUnion_image_ge`: the avoidance estimate for finitely many
  maps. For `card ι = card σ + 1`, compact sets `S k` of `EuclideanSpace ℂ σ`, `k` in a finite
  type, not all empty, and `r > 0`, there are `c > 0` and `δ₀ > 0` such that, for `0 < δ < δ₀`
  and `η = c δ / (log (1 / δ)) ^ (2 * card σ * card ι)`, all maps `G k` that are `C¹` on
  `thickening r (S k)`, with `‖G k‖ ≤ 1` and conjugate Wirtinger derivatives in the coordinate
  directions bounded by `η` there, keep the union of the images `G k '' S k` at distance at least
  `η` from some `w` with `‖w‖ ≤ δ`.
* `SymplecticGeometry.exists_infDist_image_ge`: the case of one map on the closed unit ball. For
  `card ι = card σ + 1` and `1 < R` there are `c > 0` and `δ₀ > 0` such that, for
  `0 < δ < δ₀` and `η` as above, every map
  `G : EuclideanSpace ℂ σ → EuclideanSpace ℂ ι` that is `C¹` on `ball 0 R`, with `‖G‖ ≤ 1` and
  conjugate Wirtinger derivatives in the coordinate directions bounded by `η` there, has a point
  `w` with `‖w‖ ≤ δ` at distance at least `η` from the image of the closed unit ball.
* `SymplecticGeometry.exists_norm_le_lt_infDist_iUnion_image_of_norm_le` and
  `SymplecticGeometry.exists_norm_le_lt_infDist_image_of_norm_le`: the two estimates for maps
  bounded by any constant `C`, with conjugate Wirtinger derivatives bounded by `C ε` for
  `ε = δ / (log (1 / δ)) ^ p`, giving `w` with `‖w‖ ≤ δ` at distance more than `C ε` from the
  images. The maps are divided by `K = max C 1` and the parameter `w` is multiplied by `K`; one
  more power of `log (1 / δ)` than in the estimates above absorbs `K`, through
  `SymplecticGeometry.exists_pos_forall_mul_div_log_pow_le`, an inequality between real numbers.
  Both take `δ₀ ≤ 1` and also give `0 < log (1 / δ)`, so that their users know `ε > 0`.

The polynomial map is the Taylor polynomial at `c` of the holomorphic approximation of
`SymplecticGeometry.exists_differentiableOn_dist_le`, taken one component at a time. That
approximation is within `4 (2 ^ n - 1) ρ ε` of `G` on `closedBall c (ρ / 2)`, where `n = card σ`,
so it is bounded there by `M + 4 (2 ^ n - 1) ρ ε`, and
`SymplecticGeometry.norm_sub_taylorPolynomial_le` on the polydisc of radius `ρ / 2` bounds the
error of its Taylor polynomials on `closedBall c (ρ / 4)`. For `ρ ≤ 0` the small polydisc is
empty or `{c}`, and constant polynomials do.

The avoidance estimate is assembled as in Auroux's proof. For each `k`, finitely many
polydiscs, whose concentric polydiscs of four times the radius lie in `thickening r (S k)`, cover
`S k`; the covers depend only on the sets `S k` and `r`. On each of them `G k` is close to a
polynomial map of degree `d = ⌈3 log (1 / δ)⌉₊`, whose image lies in the zero set of a nonzero
polynomial by
`SymplecticGeometry.exists_mvPolynomial_ne_zero_eval_eq_zero`. The product `Q` of these
polynomials, over all polydiscs and all `k`, has degree of order `d ^ card σ`, and the union of
the images lies near its zero set. If every point of the ball of radius `δ` were
within `η` of that union, this ball would lie in a thin neighbourhood of the zero set of `Q`, which
`MvPolynomial.measureReal_ball_mul_le_of_ball_subset_thickening` rules out. The
comparison uses that `(log (1 / δ)) ^ k * δ` tends to `0` as `δ → 0`
(`Real.tendsto_pow_log_div_mul_add_atTop`).

## References

* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000], Proposition 2.
-/

public section

open MeasureTheory Metric TauCeti Pointwise

namespace SymplecticGeometry

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]

/-- **Polynomial approximation on a polydisc.** Let `G : (σ → ℂ) → EuclideanSpace ℂ ι` be `C¹`
near the closed polydisc `closedBall c ρ`, with `‖G‖ ≤ M` there and with its conjugate Wirtinger
derivatives `∂G/∂(conj z_j)` bounded by `ε` there. Then for every `d` there are polynomials
`P i` of total degree at most `d` such that on `closedBall c (ρ / 4)`,
`‖G z - (P i (z - c))_i‖ ≤ K * (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d)` with
`K = card ι * 4 * 2 ^ card σ`. -/
theorem exists_mvPolynomial_norm_sub_eval_le {G : (σ → ℂ) → EuclideanSpace ℂ ι} {c : σ → ℂ}
    {ρ ε M : ℝ} (hε : 0 ≤ ε) (hG : ∀ z ∈ closedBall c ρ, ContDiffAt ℝ 1 G z)
    (hM : ∀ z ∈ closedBall c ρ, ‖G z‖ ≤ M)
    (hdG : ∀ z ∈ closedBall c ρ, ∀ j, ‖conjWirtingerDeriv G z (Pi.single j 1)‖ ≤ ε) (d : ℕ) :
    ∃ P : ι → MvPolynomial σ ℂ, (∀ i, (P i).totalDegree ≤ d) ∧
      ∀ z ∈ closedBall c (ρ / 4),
        ‖G z - WithLp.toLp 2 (fun i ↦ MvPolynomial.eval (z - c) (P i))‖ ≤
          Fintype.card ι * 4 * 2 ^ Fintype.card σ *
            (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · -- The polydisc `closedBall c (ρ / 4)` is empty or `{c}`, where constants approximate `G`.
    refine ⟨fun i ↦ MvPolynomial.C (G c i), fun i ↦ by simp, fun z hz ↦ ?_⟩
    have hρ0 : ρ = 0 := le_antisymm hρ (by linarith [dist_nonneg.trans (mem_closedBall.1 hz)])
    subst hρ0
    rw [zero_div, closedBall_zero, Set.mem_singleton_iff] at hz
    subst hz
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (mem_closedBall_self le_rfl))
    simp only [MvPolynomial.eval_C, WithLp.toLp_ofLp, sub_self, norm_zero]
    positivity
  obtain ⟨h, hh, hGh⟩ := exists_differentiableOn_dist_le hG hdG
  set A := 4 * (2 ^ Fintype.card σ - 1) * ρ * ε
  -- The components of `h` are holomorphic on `ball c ρ` and bounded by `M + A` on
  -- `closedBall c (ρ / 2)`.
  have hhi : ∀ i, DifferentiableOn ℂ (fun z ↦ h z i) (ball c (ρ / 2)) := fun i ↦
    (differentiableOn_euclidean.1 hh i).mono (ball_subset_ball (by linarith))
  have hhM : ∀ i, ∀ z ∈ ball c (ρ / 2), ‖h z i‖ ≤ M + A := fun i z hz ↦ by
    have hz' := ball_subset_closedBall hz
    have := hGh z hz'
    rw [dist_eq_norm'] at this
    calc ‖h z i‖ ≤ ‖h z‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖G z‖ + ‖h z - G z‖ := norm_le_insert' _ _
      _ ≤ M + A := add_le_add (hM z (closedBall_subset_closedBall (by linarith) hz')) this
  refine ⟨fun i ↦ taylorPolynomial (fun z ↦ h z i) c d, fun i ↦ ?_, fun z hz ↦ ?_⟩
  · exact (totalDegree_taylorPolynomial_le _ c d).trans (Nat.sub_le d 1)
  have hc : c ∈ closedBall c ρ := mem_closedBall_self hρ.le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c hc)
  have h2 : (1 : ℝ) ≤ 2 ^ Fintype.card σ := one_le_pow₀ one_le_two
  have hA : A ≤ 4 * 2 ^ Fintype.card σ * (ρ * ε) := by
    simp only [A]
    have : 0 ≤ ρ * ε := mul_nonneg hρ.le hε
    nlinarith
  have hz2 : z ∈ closedBall c (ρ / 2) := closedBall_subset_closedBall (by linarith) hz
  -- The bound for each component.
  set B := 4 * 2 ^ Fintype.card σ * (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d)
  have hcomp : ∀ i, ‖G z i - MvPolynomial.eval (z - c)
      (taylorPolynomial (fun z ↦ h z i) c d)‖ ≤ B := fun i ↦ by
    have h1 : ‖G z i - h z i‖ ≤ A := by
      have := hGh z hz2
      rw [dist_eq_norm] at this
      exact (PiLp.norm_apply_le (G z - h z) i).trans this
    have h2' := norm_sub_taylorPolynomial_le (half_pos hρ) (hhi i) (hhM i) d
      (z := z) (by rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num])
    have hdiv : (1 + d) * (M + A) / 2 ^ d ≤
        4 * 2 ^ Fintype.card σ * ((1 + d) * (M + ρ * ε) / 2 ^ d) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hMA : M + A ≤ 4 * 2 ^ Fintype.card σ * (M + ρ * ε) := by nlinarith
      nlinarith
    calc _ ≤ ‖G z i - h z i‖ + ‖h z i - MvPolynomial.eval (z - c)
          (taylorPolynomial (fun z ↦ h z i) c d)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A + (1 + d) * (M + A) / 2 ^ d := add_le_add h1 h2'
      _ ≤ B := by simp only [B]; nlinarith
  -- The Euclidean norm is at most `card ι` times the bound on the components.
  refine (PiLp.norm_le_card_mul_of_norm_apply_le (B := B) fun i ↦ ?_).trans_eq (by ring)
  simpa using hcomp i

/-- `exists_mvPolynomial_norm_sub_eval_le` for a map `G : EuclideanSpace ℂ σ → EuclideanSpace ℂ ι`,
with the polydiscs read in the coordinates `z.ofLp`: if `G` is `C¹`, `‖G‖ ≤ M` and its conjugate
Wirtinger derivatives in the coordinate directions are bounded by `ε` at the points `z` with
`z.ofLp ∈ closedBall c ρ`, then for every `d` there are polynomials `P i` of total degree at most
`d` with `‖G z - (P i (z.ofLp - c))_i‖ ≤ K * (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d)` when
`z.ofLp ∈ closedBall c (ρ / 4)`, where `K = card ι * 4 * 2 ^ card σ`. -/
theorem exists_mvPolynomial_norm_sub_eval_ofLp_le {G : EuclideanSpace ℂ σ → EuclideanSpace ℂ ι}
    {c : σ → ℂ} {ρ ε M : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall c ρ → ContDiffAt ℝ 1 G z)
    (hM : ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall c ρ → ‖G z‖ ≤ M)
    (hdG : ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall c ρ → ∀ j,
      ‖conjWirtingerDeriv G z (EuclideanSpace.single j 1)‖ ≤ ε) (d : ℕ) :
    ∃ P : ι → MvPolynomial σ ℂ, (∀ i, (P i).totalDegree ≤ d) ∧
      ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall c (ρ / 4) →
        ‖G z - WithLp.toLp 2 (fun i ↦ MvPolynomial.eval (z.ofLp - c) (P i))‖ ≤
          Fintype.card ι * 4 * 2 ^ Fintype.card σ *
            (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d) := by
  set e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : σ ↦ ℂ)).symm
  obtain ⟨P, hPd, hP⟩ := exists_mvPolynomial_norm_sub_eval_le (G := G ∘ e) hε
    (fun z hz ↦ (hG _ hz).comp z
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : σ ↦ ℂ)).symm.contDiff.contDiffAt)
    (fun z hz ↦ by simpa [e] using hM _ hz)
    (fun z hz j ↦ by
      rw [conjWirtingerDeriv_comp_continuousLinearEquiv]
      simpa [e, PiLp.toLp_single] using hdG _ hz j) d
  exact ⟨P, hPd, fun z hz ↦ by simpa [e] using hP z.ofLp hz⟩

omit [DecidableEq σ] in
/-- A compact set `S` of `EuclideanSpace ℂ σ` is covered by finitely many polydiscs
`closedBall c (ρ / 4)` whose concentric polydiscs `closedBall c ρ` lie in `thickening r S`, when
`card σ * ρ < r`. -/
theorem exists_finset_polydisc_cover {S : Set (EuclideanSpace ℂ σ)} (hS : IsCompact S)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : Fintype.card σ * ρ < r) :
    ∃ T : Finset (σ → ℂ), (∀ c ∈ T, ∀ z ∈ closedBall c ρ, WithLp.toLp 2 z ∈ thickening r S) ∧
      ∀ z ∈ S, ∃ c ∈ T, z.ofLp ∈ closedBall c (ρ / 4) := by
  have hS' : IsCompact (WithLp.ofLp '' S) := hS.image (PiLp.continuous_ofLp 2 _)
  obtain ⟨t, hts, ht, hcover⟩ := finite_cover_balls_of_compact hS' (by positivity : 0 < ρ / 4)
  refine ⟨ht.toFinset, fun c hc z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Set.Finite.mem_toFinset] at hc
    obtain ⟨c', hc', rfl⟩ := hts hc
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsum : ‖WithLp.toLp 2 (z - c'.ofLp)‖ ≤ Fintype.card σ * ρ :=
      PiLp.norm_le_card_mul_of_norm_apply_le fun i ↦ (norm_le_pi_norm (z - c'.ofLp) i).trans hz
    refine mem_thickening_iff.2 ⟨c', hc', ?_⟩
    rw [dist_eq_norm, show WithLp.toLp 2 z - c' = WithLp.toLp 2 (z - c'.ofLp) by ext; simp]
    linarith
  · obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 (hcover ⟨z, hz, rfl⟩)
    exact ⟨c, ht.mem_toFinset.2 hc, ball_subset_closedBall hzc⟩

/-- Let the polydiscs `closedBall c ρ`, `c ∈ T`, lie in a set `U`, and let their concentric
polydiscs `closedBall c (ρ / 4)` cover a set `S`. Then the image of `S` under a map `G` with
`‖G‖ ≤ 1` and conjugate Wirtinger derivatives in the coordinate directions bounded by `ε` on `U`
lies near the zero set of one nonzero polynomial: the product of the polynomials that vanish on
the images of the polynomial approximations of `G` on the polydiscs. -/
private theorem exists_zeroLocus_near_image (hι : Fintype.card ι = Fintype.card σ + 1)
    {ρ ε : ℝ} {U S : Set (EuclideanSpace ℂ σ)} {T : Finset (σ → ℂ)}
    (hT : ∀ c ∈ T, ∀ z ∈ closedBall c ρ, WithLp.toLp 2 z ∈ U)
    (hcov : ∀ z ∈ S, ∃ c ∈ T, z.ofLp ∈ closedBall c (ρ / 4))
    {G : EuclideanSpace ℂ σ → EuclideanSpace ℂ ι} (hε : 0 ≤ ε)
    (hG : ∀ z ∈ U, ContDiffAt ℝ 1 G z) (hM : ∀ z ∈ U, ‖G z‖ ≤ 1)
    (hdG : ∀ z ∈ U, ∀ j,
      ‖conjWirtingerDeriv G z (EuclideanSpace.single j 1)‖ ≤ ε) {d : ℕ} (hd : 1 ≤ d) :
    ∃ Q : MvPolynomial ι ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ T.card * ((Fintype.card σ + 1).factorial * d ^ Fintype.card σ) ∧
      ∀ z ∈ S, ∃ y : EuclideanSpace ℂ ι,
        MvPolynomial.eval y.ofLp Q = 0 ∧
        dist (G z) y ≤ Fintype.card ι * 4 * 2 ^ Fintype.card σ *
          (ρ * ε + (1 + d) * (1 + ρ * ε) / 2 ^ d) := by
  have hP : ∀ c ∈ T, ∃ P : ι → MvPolynomial σ ℂ, (∀ i, (P i).totalDegree ≤ d) ∧
      ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall c (ρ / 4) →
        ‖G z - WithLp.toLp 2 (fun i ↦ MvPolynomial.eval (z.ofLp - c) (P i))‖ ≤
          Fintype.card ι * 4 * 2 ^ Fintype.card σ *
            (ρ * ε + (1 + d) * (1 + ρ * ε) / 2 ^ d) := fun c hc ↦
    exists_mvPolynomial_norm_sub_eval_ofLp_le hε
      (fun z hz ↦ hG _ (by simpa using hT c hc _ hz))
      (fun z hz ↦ hM _ (by simpa using hT c hc _ hz))
      (fun z hz ↦ hdG _ (by simpa using hT c hc _ hz)) d
  choose! P hPd hPG using hP
  have hQ : ∀ c ∈ T, ∃ Q : MvPolynomial ι ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ (Fintype.card σ + 1).factorial * d ^ Fintype.card σ ∧
      ∀ x : σ → ℂ, MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (P c i)) Q = 0 :=
    fun c hc ↦ exists_mvPolynomial_ne_zero_eval_eq_zero hι hd (P c) (hPd c hc)
  choose! Q hQ0 hQd hQe using hQ
  refine ⟨∏ c ∈ T, Q c, Finset.prod_ne_zero_iff.2 hQ0, ?_, fun z hz ↦ ?_⟩
  · calc _ ≤ ∑ c ∈ T, (Q c).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _c ∈ T, (Fintype.card σ + 1).factorial * d ^ Fintype.card σ :=
        Finset.sum_le_sum hQd
      _ = _ := by simp
  obtain ⟨c, hc, hzc⟩ := hcov z hz
  refine ⟨WithLp.toLp 2 (fun i ↦ MvPolynomial.eval (z.ofLp - c) (P c i)), ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_zero hc (hQe c hc _)
  · rw [dist_eq_norm]
    exact hPG c hc _ hzc

/-- The choice of the degree in the avoidance estimate: for `1 < L`, the degree `d = ⌈3 L⌉₊` is
positive, at most `4 L`, and `2 ^ d` is at least `exp (2 L)`. -/
private theorem natCeil_three_mul_bounds {L : ℝ} (hL : 1 < L) :
    1 ≤ ⌈3 * L⌉₊ ∧ (⌈3 * L⌉₊ : ℝ) ≤ 4 * L ∧ Real.exp (2 * L) ≤ 2 ^ ⌈3 * L⌉₊ := by
  have hd3 : 3 * L ≤ ⌈3 * L⌉₊ := Nat.le_ceil _
  have hd4 : (⌈3 * L⌉₊ : ℝ) ≤ 4 * L := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * L)
    linarith
  refine ⟨by exact_mod_cast (show (1 : ℝ) ≤ ⌈3 * L⌉₊ by linarith), hd4, ?_⟩
  calc Real.exp (2 * L) ≤ Real.exp (⌈3 * L⌉₊ * Real.log 2) :=
        Real.exp_le_exp.2 (by nlinarith [Real.log_two_gt_d9])
    _ = 2 ^ ⌈3 * L⌉₊ := by rw [Real.exp_natCast_mul, Real.exp_log two_pos]

/-- The final comparison in the avoidance estimate: with `η = c δ / L ^ p`, the width
`η + K (ρ η + (1 + d) (1 + ρ η) / 2 ^ d)` of the neighbourhood of the zero set, times
`B d ^ p`, is at most `V δ / 2`, once `c` and `L ^ (p + 1) δ` are small enough. -/
private theorem mul_width_le {B K ρ V δ L c θ : ℝ} {p d : ℕ} (hB : 0 < B) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hL : 1 < L) (hc : 0 ≤ c) (hd1 : 1 ≤ d) (hd4 : (d : ℝ) ≤ 4 * L)
    (h2d : 1 / δ ^ 2 ≤ 2 ^ d) (hcV : c * (4 * B * 4 ^ p * (1 + K * ρ)) ≤ V)
    (hθV : 8 * B * K * (1 + ρ) * 4 ^ (p + 1) * θ ≤ V) (hLδ : L ^ (p + 1) * δ < θ)
    (hη1 : c * δ / L ^ p ≤ 1) :
    B * d ^ p * (c * δ / L ^ p + K * (ρ * (c * δ / L ^ p) +
      (1 + d) * (1 + ρ * (c * δ / L ^ p)) / 2 ^ d)) ≤ V * δ / 2 := by
  set η := c * δ / L ^ p
  have hLη : L ^ p * η = c * δ := by simp only [η]; field_simp
  have hdp : (d : ℝ) ^ p ≤ 4 ^ p * L ^ p := by
    rw [← mul_pow]
    gcongr
  have hdd : (d : ℝ) ^ p * (1 + d) ≤ 2 * (4 ^ (p + 1) * L ^ (p + 1)) := by
    have h1 : (1 : ℝ) + d ≤ 2 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      linarith
    calc (d : ℝ) ^ p * (1 + d) ≤ d ^ p * (2 * d) := by gcongr
      _ = 2 * (d : ℝ) ^ (p + 1) := by ring
      _ ≤ 2 * (4 * L) ^ (p + 1) := by gcongr
      _ = _ := by rw [mul_pow]
  have h2d' : 1 / (2 : ℝ) ^ d ≤ δ ^ 2 :=
    (one_div_le (by positivity) (by positivity)).2 h2d
  have hE₁ : B * d ^ p * (η * (1 + K * ρ)) ≤ V * δ / 4 := by
    calc B * d ^ p * (η * (1 + K * ρ)) ≤ B * (4 ^ p * L ^ p) * (η * (1 + K * ρ)) := by gcongr
      _ = B * 4 ^ p * (1 + K * ρ) * (c * δ) := by rw [← hLη]; ring
      _ ≤ V * δ / 4 := by
          have := mul_le_mul_of_nonneg_right hcV hδ.le
          linarith
  have hE₂ : B * d ^ p * (K * (1 + d) * (1 + ρ * η) / 2 ^ d) ≤ V * δ / 4 := by
    calc B * d ^ p * (K * (1 + d) * (1 + ρ * η) / 2 ^ d) =
          B * K * (1 + ρ * η) * ((d : ℝ) ^ p * (1 + d)) * (1 / 2 ^ d) := by ring
      _ ≤ B * K * (1 + ρ) * (2 * (4 ^ (p + 1) * L ^ (p + 1))) * δ ^ 2 := by
          gcongr
          nlinarith
      _ = 2 * B * K * (1 + ρ) * 4 ^ (p + 1) * δ * (L ^ (p + 1) * δ) := by ring
      _ ≤ 2 * B * K * (1 + ρ) * 4 ^ (p + 1) * δ * θ := by gcongr
      _ ≤ V * δ / 4 := by
          have := mul_le_mul_of_nonneg_right hθV hδ.le
          linarith
  have hsplit : B * d ^ p * (η + K * (ρ * η + (1 + d) * (1 + ρ * η) / 2 ^ d)) =
      B * d ^ p * (η * (1 + K * ρ)) + B * d ^ p * (K * (1 + d) * (1 + ρ * η) / 2 ^ d) := by
    ring
  linarith

/-- The bounds that a small `δ` satisfies in the avoidance estimate, with `L = log (1 / δ)`: if
`δ < exp (-1)` and `δ < 1 / max X 1`, where `log x ^ (p + 1) / x < θ` for all `x ≥ X`, then
`1 < L`, `L ^ (p + 1) * δ < θ`, `c * δ / L ^ p ≤ 1` for `c ≤ 1`, and
`1 / δ ^ 2 ≤ 2 ^ ⌈3 * L⌉₊`. -/
private theorem small_delta_bounds {X θ δ c : ℝ} {p : ℕ}
    (hX : ∀ x ≥ X, Real.log x ^ (p + 1) / (1 * x + 0) < θ) (hδ : 0 < δ)
    (hδ₀ : δ < min (Real.exp (-1)) (1 / max X 1)) (hc1 : c ≤ 1) :
    1 < Real.log (1 / δ) ∧ Real.log (1 / δ) ^ (p + 1) * δ < θ ∧
      c * δ / Real.log (1 / δ) ^ p ≤ 1 ∧ 1 / δ ^ 2 ≤ 2 ^ ⌈3 * Real.log (1 / δ)⌉₊ := by
  have hδ1 : δ < Real.exp (-1) := hδ₀.trans_le (min_le_left _ _)
  have hδX : max X 1 < 1 / δ :=
    (lt_one_div hδ (by positivity)).1 (hδ₀.trans_le (min_le_right _ _))
  have hδ1' : δ < 1 := hδ1.trans (by simp)
  set L := Real.log (1 / δ)
  have hL : 1 < L := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_one_div (Real.exp_pos 1) hδ, one_div,
      ← Real.exp_neg]
    exact hδ1
  refine ⟨hL, ?_, ?_, ?_⟩
  · have h := hX (1 / δ) ((le_max_left _ _).trans hδX.le)
    have e : L ^ (p + 1) / (1 * (1 / δ) + 0) = L ^ (p + 1) * δ := by
      rw [one_mul, add_zero, div_div_eq_mul_div, div_one]
    rwa [e] at h
  · have hcδ : c * δ ≤ 1 := by nlinarith
    have : 1 ≤ L ^ p := one_le_pow₀ hL.le
    exact (div_le_one (by positivity)).2 (hcδ.trans this)
  · calc 1 / δ ^ 2 = Real.exp L ^ 2 := by rw [Real.exp_log (by positivity)]; ring
      _ = Real.exp (2 * L) := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ 2 ^ ⌈3 * L⌉₊ := (natCeil_three_mul_bounds hL).2.2

/-- **Auroux's avoidance estimate for finitely many maps.** Let `card ι = card σ + 1`, let
`S k`, for `k` in a finite type `κ`, be compact sets of `ℂ^σ`, not all empty, and let `r > 0`.
There are constants `c > 0` and `δ₀ > 0` such that for every `0 < δ < δ₀`, with
`η = c δ / (log (1 / δ)) ^ p₀` and `p₀ = 2 * card σ * card ι`, the following holds. If each
`G k : ℂ^σ → ℂ^ι` is `C¹` on `thickening r (S k)`, with `‖G k‖ ≤ 1` and conjugate Wirtinger
derivatives in the coordinate directions bounded by `η` there, then some `w` with `‖w‖ ≤ δ` lies
at distance at least `η` from the union of the images `G k '' S k`. -/
theorem exists_infDist_iUnion_image_ge (hι : Fintype.card ι = Fintype.card σ + 1)
    {κ : Type*} [Finite κ] {S : κ → Set (EuclideanSpace ℂ σ)} (hS : ∀ k, IsCompact (S k))
    (hS₀ : (⋃ k, S k).Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ G : κ → EuclideanSpace ℂ σ → EuclideanSpace ℂ ι,
        (∀ k, ∀ z ∈ thickening r (S k), ContDiffAt ℝ 1 (G k) z) →
        (∀ k, ∀ z ∈ thickening r (S k), ‖G k z‖ ≤ 1) →
        (∀ k, ∀ z ∈ thickening r (S k), ∀ j,
          ‖conjWirtingerDeriv (G k) z (EuclideanSpace.single j 1)‖ ≤
            c * δ / Real.log (1 / δ) ^ (2 * Fintype.card σ * Fintype.card ι)) →
        ∃ w : EuclideanSpace ℂ ι, ‖w‖ ≤ δ ∧
          c * δ / Real.log (1 / δ) ^ (2 * Fintype.card σ * Fintype.card ι) ≤
            infDist w (⋃ k, G k '' S k) := by
  cases nonempty_fintype κ
  set s := Fintype.card σ
  set m := Fintype.card ι
  set p := 2 * s * m
  -- The covers by polydiscs, chosen once for all `δ`.
  set ρ := r / (s + 1)
  have hρ : 0 < ρ := div_pos hr (by positivity)
  have hρr : s * ρ < r := by
    have : (s + 1) * ρ = r := mul_div_cancel₀ _ (by positivity)
    nlinarith
  choose T hT hcov using fun k ↦ exists_finset_polydisc_cover (hS k) hρ hρr
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑ k, (T k).card = N := ⟨_, rfl⟩
  obtain ⟨C, hC, hvol⟩ :=
    MvPolynomial.measureReal_ball_mul_le_of_ball_subset_thickening (ι := ι)
  set K : ℝ := m * 4 * 2 ^ s
  set A : ℝ := (N + 1) * (s + 1).factorial
  set V := volume.real (ball (0 : EuclideanSpace ℂ ι) 1)
  have hV : 0 < V := measureReal_ball_pos _ _ one_pos
  set B := C * A ^ (2 * m)
  have hB : 0 < B := by positivity
  have hK : 0 ≤ K := by positivity
  set θ := V / (8 * B * K * (1 + ρ) * 4 ^ (p + 1) + 1)
  have hθ : 0 < θ := by positivity
  set c := min 1 (V / (4 * B * 4 ^ p * (1 + K * ρ)))
  have hc : 0 < c := lt_min one_pos (by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 <| (tendsto_order.1
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (p + 1) one_ne_zero)).2 θ hθ
  refine ⟨c, hc, min (Real.exp (-1)) (1 / max X 1), by positivity,
    fun δ hδ hδ₀ G hG hM hdG ↦ ?_⟩
  obtain ⟨hL, hLδ, hη1, h2d⟩ := small_delta_bounds hX hδ hδ₀ (min_le_left _ _)
  set L := Real.log (1 / δ)
  set η := c * δ / L ^ p
  have hη0 : 0 ≤ η := by positivity
  -- The degree of the polynomial approximations.
  set d := ⌈3 * L⌉₊
  obtain ⟨hd1, hd4, -⟩ := natCeil_three_mul_bounds hL
  choose Q hQ0 hQd hQG using fun k ↦
    exists_zeroLocus_near_image hι (hT k) (hcov k) hη0 (hG k) (hM k) (hdG k) hd1
  set D := (N + 1) * ((s + 1).factorial * d ^ s)
  have hQD : (∏ k, Q k).totalDegree ≤ D :=
    calc _ ≤ ∑ k, (Q k).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ k, (T k).card * ((s + 1).factorial * d ^ s) := Finset.sum_le_sum fun k _ ↦ hQd k
      _ = N * ((s + 1).factorial * d ^ s) := by rw [← Finset.sum_mul, hN]
      _ ≤ D := Nat.mul_le_mul_right _ (Nat.le_succ N)
  by_contra! hcon
  -- Otherwise the parameter ball of radius `δ` lies in a thin neighbourhood of the zero set.
  set t := η + K * (ρ * η + (1 + d) * (1 + ρ * η) / 2 ^ d)
  set Z := {z : EuclideanSpace ℂ ι | MvPolynomial.eval z.ofLp (∏ k, Q k) = 0}
  have hne : (⋃ k, G k '' S k).Nonempty := by
    obtain ⟨z, hz⟩ := hS₀
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
    exact ⟨G k z, Set.mem_iUnion.2 ⟨k, z, hk, rfl⟩⟩
  have hsub : ball (0 : EuclideanSpace ℂ ι) δ ⊆ thickening t Z := by
    intro w hw
    obtain ⟨_, hGz, hwz⟩ := (infDist_lt_iff hne).1 (hcon w (mem_ball_zero_iff.1 hw).le)
    obtain ⟨k, z, hz, rfl⟩ := Set.mem_iUnion.1 hGz
    obtain ⟨y, hy, hzy⟩ := hQG k z hz
    refine mem_thickening_iff.2
      ⟨y, ?_, (dist_triangle w (G k z) y).trans_lt (add_lt_add_of_lt_of_le hwz hzy)⟩
    simp only [Z, Set.mem_ofPred_eq, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hy
  have hmain := hvol _ (Finset.prod_ne_zero_iff.2 fun k _ ↦ hQ0 k) D hQD δ hδ t hsub
  -- But the volume of that neighbourhood is too small.
  have hD : C * (D : ℝ) ^ (2 * m) = B * (d : ℝ) ^ p := by
    have hDA : (D : ℝ) = A * (d : ℝ) ^ s := by
      simp only [D, A]
      push_cast
      ring
    rw [hDA, mul_pow, ← pow_mul]
    simp only [B, p]
    ring
  have hcV : c * (4 * B * 4 ^ p * (1 + K * ρ)) ≤ V :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hθV : 8 * B * K * (1 + ρ) * 4 ^ (p + 1) * θ ≤ V := by
    have : θ * (8 * B * K * (1 + ρ) * 4 ^ (p + 1) + 1) = V := div_mul_cancel₀ _ (by positivity)
    linarith
  have := mul_width_le hB hK hρ hδ hL hc.le hd1 hd4 h2d hcV hθV hLδ hη1
  rw [hD] at hmain
  linarith [mul_pos hV hδ]

/-- **Auroux's avoidance estimate.** Let `card ι = card σ + 1` and `1 < R`. There are constants
`c > 0` and `δ₀ > 0` such that for every `0 < δ < δ₀`, with `η = c δ / (log (1 / δ)) ^ p₀` and
`p₀ = 2 * card σ * card ι`, the following holds. If `G : ℂ^σ → ℂ^ι` is `C¹` on `ball 0 R`, with
`‖G‖ ≤ 1` and conjugate Wirtinger derivatives in the coordinate directions bounded by `η` there,
then some `w` with `‖w‖ ≤ δ` lies at distance at least `η` from the image of the closed unit
ball under `G`. -/
theorem exists_infDist_image_ge (hι : Fintype.card ι = Fintype.card σ + 1) {R : ℝ}
    (hR : 1 < R) :
    ∃ c > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ G : EuclideanSpace ℂ σ → EuclideanSpace ℂ ι,
        (∀ z ∈ ball 0 R, ContDiffAt ℝ 1 G z) → (∀ z ∈ ball 0 R, ‖G z‖ ≤ 1) →
        (∀ z ∈ ball 0 R, ∀ j, ‖conjWirtingerDeriv G z (EuclideanSpace.single j 1)‖ ≤
          c * δ / Real.log (1 / δ) ^ (2 * Fintype.card σ * Fintype.card ι)) →
        ∃ w : EuclideanSpace ℂ ι, ‖w‖ ≤ δ ∧
          c * δ / Real.log (1 / δ) ^ (2 * Fintype.card σ * Fintype.card ι) ≤
            infDist w (G '' closedBall 0 1) := by
  have hth : thickening (R - 1) (closedBall (0 : EuclideanSpace ℂ σ) 1) = ball 0 R := by
    rw [thickening_closedBall (by linarith) zero_le_one, sub_add_cancel]
  obtain ⟨c, hc, δ₀, hδ₀, h⟩ := exists_infDist_iUnion_image_ge hι (κ := Unit)
    (S := fun _ ↦ closedBall 0 1) (fun _ ↦ isCompact_closedBall 0 1)
    ⟨0, Set.mem_iUnion.2 ⟨(), mem_closedBall_self zero_le_one⟩⟩ (sub_pos.2 hR)
  refine ⟨c, hc, δ₀, hδ₀, fun δ hδ hδ' G hG hM hdG ↦ ?_⟩
  obtain ⟨w, hw, hwG⟩ := h δ hδ hδ' (fun _ ↦ G) (fun _ ↦ hth ▸ hG) (fun _ ↦ hth ▸ hM)
    (fun _ ↦ hth ▸ hdG)
  rw [Set.iUnion_const] at hwG
  exact ⟨w, hw, hwG⟩

/-- The choice of constants: for small `δ`, the bound `C δ / (log (1 / δ)) ^ (p + 1)` is below the
avoidance width `c (δ / K) / (log (K / δ)) ^ p` at the parameter `δ / K`. -/
theorem exists_pos_forall_mul_div_log_pow_le {c δ₁ K C : ℝ} (hc : 0 < c) (hδ₁ : 0 < δ₁)
    (hK : 1 ≤ K) (p : ℕ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → δ / K < δ₁ ∧ 0 < Real.log (1 / δ) ∧
      C * (δ / Real.log (1 / δ) ^ (p + 1)) ≤ c * (δ / K) / Real.log (1 / (δ / K)) ^ p := by
  set M := max (max (Real.log K) (C * K * 2 ^ p / c)) 1
  have hK0 : 0 < K := by linarith
  refine ⟨min (K * δ₁) (Real.exp (-M)), by positivity, fun δ hδ hδ₀ ↦ ?_⟩
  have hL : M < Real.log (1 / δ) := by
    have := Real.log_lt_log hδ (hδ₀.trans_le (min_le_right _ _))
    rw [Real.log_exp] at this
    rw [one_div, Real.log_inv]
    linarith
  set L := Real.log (1 / δ)
  have hL1 : 1 < L := (le_max_right _ _).trans_lt hL
  have hLK : Real.log K < L := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hL
  have hLC : C * K * 2 ^ p < c * L := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hL
    rw [div_lt_iff₀ hc] at this
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hL' : Real.log (1 / (δ / K)) = Real.log K + L := by
    rw [show 1 / (δ / K) = K * (1 / δ) by field_simp, Real.log_mul hK0.ne' (by positivity)]
  refine ⟨(div_lt_iff₀ hK0).2 (by linarith [min_le_left (K * δ₁) (Real.exp (-M))]),
    by linarith, ?_⟩
  rw [hL']
  calc C * (δ / L ^ (p + 1)) = C * K * 2 ^ p * (δ / (K * 2 ^ p * L ^ p * L)) := by
        field_simp; ring
    _ ≤ c * L * (δ / (K * 2 ^ p * L ^ p * L)) :=
        mul_le_mul_of_nonneg_right hLC.le (by positivity)
    _ = c * (δ / K) / (2 * L) ^ p := by field_simp; ring
    _ ≤ c * (δ / K) / (Real.log K + L) ^ p :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) p)

/-- **Auroux's avoidance estimate for finitely many maps bounded by `C`.** Let
`card ι = card σ + 1`, let `S k`, for `k` in a finite type `κ`, be compact sets of `ℂ^σ`, not all
empty, and let `r > 0` and `C` be real. There are an exponent `p > 0` and `δ₀` with
`0 < δ₀ ≤ 1` such that for every `0 < δ < δ₀`, with `ε = δ / (log (1 / δ)) ^ p`, we have
`0 < log (1 / δ)` and the following holds. If each
`G k : ℂ^σ → ℂ^ι` is `C¹` on `thickening r (S k)`, with `‖G k‖ ≤ C` and conjugate Wirtinger
derivatives in the coordinate directions bounded by `C ε` there, then some `w` with `‖w‖ ≤ δ` lies
at distance more than `C ε` from the union of the images `G k '' S k`. -/
theorem exists_norm_le_lt_infDist_iUnion_image_of_norm_le
    (hι : Fintype.card ι = Fintype.card σ + 1) {κ : Type*} [Finite κ]
    {S : κ → Set (EuclideanSpace ℂ σ)} (hS : ∀ k, IsCompact (S k))
    (hS₀ : (⋃ k, S k).Nonempty) {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∀ δ, 0 < δ → δ < δ₀ → 0 < Real.log (1 / δ) ∧
      ∀ G : κ → EuclideanSpace ℂ σ → EuclideanSpace ℂ ι,
        (∀ k, ∀ z ∈ thickening r (S k), ContDiffAt ℝ 1 (G k) z) →
        (∀ k, ∀ z ∈ thickening r (S k), ‖G k z‖ ≤ C) →
        (∀ k, ∀ z ∈ thickening r (S k), ∀ j,
          ‖conjWirtingerDeriv (G k) z (EuclideanSpace.single j 1)‖ ≤
            C * (δ / Real.log (1 / δ) ^ p)) →
        ∃ w : EuclideanSpace ℂ ι, ‖w‖ ≤ δ ∧
          C * (δ / Real.log (1 / δ) ^ p) < infDist w (⋃ k, G k '' S k) := by
  obtain ⟨c, hc, δ₁, hδ₁, havoid⟩ := exists_infDist_iUnion_image_ge hι hS hS₀ hr
  set p₀ := 2 * Fintype.card σ * Fintype.card ι
  -- the maps are divided by `K = max C 1`, and the parameter by `K`
  set K : ℝ := max C 1
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  have hCK : C ≤ K := le_max_left _ _
  have hKn : ‖((K : ℂ)⁻¹)‖ = K⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hK0.le]
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_pos_forall_mul_div_log_pow_le (C := 2) hc hδ₁ hK p₀
  refine ⟨p₀ + 1, Nat.succ_pos _, min δ₀ 1, by positivity, min_le_right _ _,
    fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨hδK, hL, hε⟩ := hsmall δ hδ (hδδ₀.trans_le (min_le_left _ _))
  refine ⟨hL, fun G hGc hGn hGd ↦ ?_⟩
  set ε := δ / Real.log (1 / δ) ^ (p₀ + 1)
  set η := c * (δ / K) / Real.log (1 / (δ / K)) ^ p₀
  have hε0 : 0 < ε := div_pos hδ (pow_pos hL _)
  obtain ⟨w', hw', hdist⟩ := havoid (δ / K) (by positivity) hδK (fun k ↦ ((K : ℂ)⁻¹) • G k)
    (fun k z hz ↦ (hGc k z hz).const_smul ((K : ℂ)⁻¹))
    (fun k z hz ↦ by
      rw [Pi.smul_apply, norm_smul, hKn, inv_mul_le_iff₀ hK0, mul_one]
      exact (hGn k z hz).trans hCK)
    (fun k z hz j ↦ by
      rw [conjWirtingerDeriv_const_smul, smul_apply, norm_smul, hKn]
      calc _ ≤ K⁻¹ * (K * ε) := mul_le_mul_of_nonneg_left
            ((hGd k z hz j).trans (mul_le_mul_of_nonneg_right hCK hε0.le)) (by positivity)
        _ ≤ 2 * ε := by rw [inv_mul_cancel_left₀ hK0.ne']; linarith
        _ ≤ η := hε)
  refine ⟨(K : ℂ) • w', ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hK0.le]
    calc K * ‖w'‖ ≤ K * (δ / K) := mul_le_mul_of_nonneg_left hw' hK0.le
      _ = δ := by field_simp
  -- the union of the images is `K` times that of the maps divided by `K`
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
  have hU : (⋃ k, G k '' S k) = (K : ℂ) • ⋃ k, (fun x ↦ ((K : ℂ)⁻¹) • G k x) '' S k := by
    rw [Set.smul_set_iUnion]
    refine Set.iUnion_congr fun k ↦ ?_
    rw [← Set.image_smul, Set.image_image]
    simp only [smul_inv_smul₀ hKc]
  rw [hU, infDist_smul₀, Complex.norm_real, Real.norm_of_nonneg hK0.le]
  exact (show C * ε < K * η by nlinarith).trans_le (mul_le_mul_of_nonneg_left hdist hK0.le)

/-- **Auroux's avoidance estimate for one map bounded by `C`.** Let `card ι = card σ + 1`,
`1 < R` and `C` be real. There are an exponent `p > 0` and `δ₀` with `0 < δ₀ ≤ 1` such that
for every `0 < δ < δ₀`, with `ε = δ / (log (1 / δ)) ^ p`, we have `0 < log (1 / δ)` and the
following holds. If `G : ℂ^σ → ℂ^ι` is `C¹`
on `ball 0 R`, with `‖G‖ ≤ C` and conjugate Wirtinger derivatives in the coordinate directions
bounded by `C ε` there, then some `w` with `‖w‖ ≤ δ` lies at distance more than `C ε` from the
image of the closed unit ball under `G`. -/
theorem exists_norm_le_lt_infDist_image_of_norm_le (hι : Fintype.card ι = Fintype.card σ + 1)
    {R : ℝ} (hR : 1 < R) (C : ℝ) :
    ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∀ δ, 0 < δ → δ < δ₀ → 0 < Real.log (1 / δ) ∧
      ∀ G : EuclideanSpace ℂ σ → EuclideanSpace ℂ ι,
        (∀ z ∈ ball 0 R, ContDiffAt ℝ 1 G z) → (∀ z ∈ ball 0 R, ‖G z‖ ≤ C) →
        (∀ z ∈ ball 0 R, ∀ j, ‖conjWirtingerDeriv G z (EuclideanSpace.single j 1)‖ ≤
          C * (δ / Real.log (1 / δ) ^ p)) →
        ∃ w : EuclideanSpace ℂ ι, ‖w‖ ≤ δ ∧
          C * (δ / Real.log (1 / δ) ^ p) < infDist w (G '' closedBall 0 1) := by
  have hth : thickening (R - 1) (closedBall (0 : EuclideanSpace ℂ σ) 1) = ball 0 R := by
    rw [thickening_closedBall (by linarith) zero_le_one, sub_add_cancel]
  obtain ⟨p, hp, δ₀, hδ₀, hδ₀1, h⟩ := exists_norm_le_lt_infDist_iUnion_image_of_norm_le hι
    (κ := Unit) (S := fun _ ↦ closedBall 0 1) (fun _ ↦ isCompact_closedBall 0 1)
    ⟨0, Set.mem_iUnion.2 ⟨(), mem_closedBall_self zero_le_one⟩⟩ (sub_pos.2 hR) C
  refine ⟨p, hp, δ₀, hδ₀, hδ₀1, fun δ hδ hδ' ↦ ⟨(h δ hδ hδ').1, fun G hG hM hdG ↦ ?_⟩⟩
  obtain ⟨w, hw, hwG⟩ := (h δ hδ hδ').2 (fun _ ↦ G) (fun _ ↦ hth ▸ hG) (fun _ ↦ hth ▸ hM)
    (fun _ ↦ hth ▸ hdG)
  rw [Set.iUnion_const] at hwG
  exact ⟨w, hw, hwG⟩

end SymplecticGeometry

end
