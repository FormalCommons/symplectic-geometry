/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import SymplecticGeometry.Analysis.Complex.Avoidance
import SymplecticGeometry.Analysis.Complex.Euclidean.Space
import SymplecticGeometry.Analysis.Complex.MvPolynomial.RealCoordinates
import SymplecticGeometry.Analysis.InnerProductSpace.Avoidance
import SymplecticGeometry.Analysis.SpecialFunctions.Log.PolylogDegree
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Avoidance along a real hyperplane

Let `σ` be finite, `i₀ : σ`, and `H = {z | (z i₀).re = 0}` the real hyperplane of
`EuclideanSpace ℂ σ`. A holomorphic map `F` from the ball of radius `R > 1` to
`EuclideanSpace ℂ σ`, bounded there, sends `closedBall 0 1 ∩ H`, of real codimension one, to a set
that misses, quantitatively, some point of every small ball about the origin: some `w` with
`‖w‖ ≤ δ` is at distance at least a constant times `δ / log (1 / δ) ^ p` from that image. The
constants depend only on the bound, `R` and `σ`, not on `F` or `δ`.

## Main results

* `SymplecticGeometry.exists_norm_le_lt_infDist_image_realHyperplane_of_norm_le`: the estimate
  for maps bounded by any `B`.
* `SymplecticGeometry.exists_infDist_image_realHyperplane_ge`: the estimate for maps bounded
  by `1`.

## Proof

The closed unit ball is covered by polydiscs, chosen once from `R` and `σ`
(`SymplecticGeometry.exists_finset_polydisc_cover`). On each, `F` is within
`K * (1 + d) * B / 2 ^ d` of a polynomial map of degree at most `d` in `z - c`
(`SymplecticGeometry.exists_mvPolynomial_norm_sub_eval_ofLp_le`, whose conjugate Wirtinger
hypothesis holds with `0`). The real and imaginary parts of that polynomial map are real
polynomials of the real coordinates of `z - c` (`MvPolynomial.exists_re_im_eval`); on `H`, the
real part of `(z - c) i₀` is the constant `-(c i₀).re`, so substituting it leaves real polynomials
of degree at most `d` in the `2 * card σ - 1` other real coordinates of `z`. The real avoidance
estimate `SymplecticGeometry.exists_forall_le_dist_eval_div_of_finite`, applied to this finite
family with denominator `1`, gives `w` at distance at least `δ / (C * d ^ a)` from all their
images, and the choice `d = ⌈3 * log (1 / δ)⌉₊`, through
`Real.eventually_mul_pow_mul_add_div_two_pow_lt`, makes the Taylor error small beside it.
This is the argument of the proof of `SymplecticGeometry.exists_isRealTransverseOn_gaussianDel_sub`
(`GaussianDel/Transverse.lean`), here for the image of a real hyperplane.

This follows Giroux–Pardon's proof of their Proposition 4.1 [GirouxPardon2017, §4], where the
image of the hyperplane is put in a real algebraic hypersurface, and Auroux's proof of his
Proposition 2 [Auroux2000], where polynomial approximations of degree `log (1 / δ)` are used.

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], §4.
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000], Proposition 2.
-/

public section

open Metric MvPolynomial TauCeti

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ]

/-- **Avoidance along a real hyperplane, for maps bounded by `B`.** Let `i₀ : σ`, `1 < R` and
`B` be real. There are an exponent `p > 0` and `δ₀ > 0` such that for every `0 < δ < δ₀` we have
`0 < log (1 / δ)`, and every map `F` holomorphic on `ball 0 R` with `‖F‖ ≤ B` there has a point
`w` with `‖w‖ ≤ δ` at distance more than `B * (δ / log (1 / δ) ^ p)` from the image under `F` of
the closed unit ball intersected with the real hyperplane `{z | (z i₀).re = 0}`. -/
theorem exists_norm_le_lt_infDist_image_realHyperplane_of_norm_le (i₀ : σ) {R : ℝ}
    (hR : 1 < R) (B : ℝ) :
    ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → 0 < Real.log (1 / δ) ∧
      ∀ F : EuclideanSpace ℂ σ → EuclideanSpace ℂ σ,
        DifferentiableOn ℂ F (ball 0 R) → (∀ z ∈ ball 0 R, ‖F z‖ ≤ B) →
        ∃ w : EuclideanSpace ℂ σ, ‖w‖ ≤ δ ∧
          B * (δ / Real.log (1 / δ) ^ p) <
            infDist w (F '' (closedBall 0 1 ∩ {z | (z i₀).re = 0})) := by
  classical
  set s := Fintype.card σ
  -- The cover by polydiscs, which depends only on `R` and `σ`.
  set ρ := (R - 1) / (s + 1)
  have hρ : 0 < ρ := div_pos (by linarith) (by positivity)
  have hρr : s * ρ < R - 1 := by
    have : (s + 1) * ρ = R - 1 := mul_div_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨T, hT, hcov⟩ :=
    exists_finset_polydisc_cover (isCompact_closedBall (0 : EuclideanSpace ℂ σ) 1) hρ hρr
  have hth : thickening (R - 1) (closedBall (0 : EuclideanSpace ℂ σ) 1) = ball 0 R := by
    rw [thickening_closedBall (by linarith) zero_le_one, sub_add_cancel]
  have hU (c : T) (z : EuclideanSpace ℂ σ) (hz : z.ofLp ∈ closedBall c.val ρ) : z ∈ ball 0 R := by
    simpa [hth] using hT c c.prop _ hz
  -- The real coordinates of the hyperplane: all but the real part of `z i₀`.
  let σ' := {t : σ ⊕ σ // t ≠ Sum.inl i₀}
  have hι : Fintype.card (σ ⊕ σ) = Fintype.card σ' + 1 := by
    have : 0 < s := Fintype.card_pos_iff.2 ⟨i₀⟩
    simp only [σ', ne_eq, Fintype.card_subtype_compl, Fintype.card_sum, Fintype.card_unique]
    omega
  -- Real avoidance for the family indexed by the polydiscs, and the choice of constants.
  obtain ⟨C₂, hC₂, a, hav⟩ := exists_forall_le_dist_eval_div_of_finite hι T
  set K : ℝ := s * 4 * 2 ^ s
  have hK : 0 ≤ K := by positivity
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (Real.eventually_mul_pow_mul_add_div_two_pow_lt (C₂ * (K + 1) * (|B| + 1))
      (Nat.lt_succ_self a))
  refine ⟨a + 1, a.succ_pos, δ₀, hδ₀, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨hL1, hlt⟩ := hδ₀' ⟨hδ, hδδ₀⟩
  refine ⟨one_pos.trans hL1, fun F hF hFB ↦ ?_⟩
  set L := Real.log (1 / δ)
  set d := ⌈3 * L⌉₊
  have hd1 : 1 ≤ d := Nat.one_le_ceil_iff.2 (by linarith)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hFB 0 (mem_ball_self (by linarith)))
  -- The Taylor polynomials of `F` on the polydiscs.
  have hFc (z : EuclideanSpace ℂ σ) (hz : z ∈ ball 0 R) : DifferentiableAt ℂ F z :=
    hF.differentiableAt (isOpen_ball.mem_nhds hz)
  choose P hPd hP using fun c : T ↦ exists_mvPolynomial_norm_sub_eval_ofLp_le (G := F)
    (c := c.val) (ρ := ρ) (M := B) le_rfl
    (fun z hz ↦ (((hF.contDiffOn_of_finiteDimensional isOpen_ball).contDiffAt
      (isOpen_ball.mem_nhds (hU c z hz))).restrict_scalars ℝ))
    (fun z hz ↦ hFB z (hU c z hz))
    (fun z hz j ↦ by simp [(hFc z (hU c z hz)).conjWirtingerDeriv_eq_zero]) d
  -- Their restrictions to the hyperplane as real polynomials of the coordinates `σ'`.
  set rc : (σ → ℂ) → σ ⊕ σ → ℝ := fun z ↦ (complexToRealEuclidean σ z).ofLp
  let g (c : σ → ℂ) (t : σ ⊕ σ) : MvPolynomial σ' ℝ :=
    if h : t = Sum.inl i₀ then C (-rc c t) else X ⟨t, h⟩ - C (rc c t)
  have hg (c : σ → ℂ) (t : σ ⊕ σ) : (g c t).totalDegree ≤ 1 := by
    by_cases h : t = Sum.inl i₀
    · simp [g, h, totalDegree_neg]
    · simp only [g, h, dite_false]
      exact (totalDegree_sub _ _).trans (by simp)
  have hgz (c : σ → ℂ) (z : EuclideanSpace ℂ σ) (hz : (z i₀).re = 0) :
      (fun t ↦ eval (fun t' : σ' ↦ rc z.ofLp t'.val) (g c t)) = rc (z.ofLp - c) := by
    funext t
    by_cases h : t = Sum.inl i₀
    · subst h
      simp [g, rc, hz]
    · rcases t with j | j <;> simp [g, h, rc]
  have hev (f : σ ⊕ σ → MvPolynomial σ' ℝ) (y : σ' → ℝ) (q : MvPolynomial (σ ⊕ σ) ℝ) :
      eval y (aeval f q) = eval (fun t ↦ eval y (f t)) q := by
    simpa [aeval_eq_eval] using comp_aeval_apply f (aeval y) q
  choose p₁ p₂ hp₁ hp₂ hpe using fun (c : T) (i : σ) ↦ exists_re_im_eval (P c i)
  let N (c : T) : σ ⊕ σ → MvPolynomial σ' ℝ :=
    Sum.elim (fun i ↦ aeval (g c.val) (p₁ c i)) (fun i ↦ aeval (g c.val) (p₂ c i))
  have hN (c : T) (t : σ ⊕ σ) : (N c t).totalDegree ≤ d := by
    rcases t with i | i
    · exact (totalDegree_aeval_le _ fun t _ ↦ hg _ t).trans
        (by simpa using (hp₁ c i).trans (hPd c i))
    · exact (totalDegree_aeval_le _ fun t _ ↦ hg _ t).trans
        (by simpa using (hp₂ c i).trans (hPd c i))
  obtain ⟨w', hw'δ, hw'⟩ := hav δ hδ d hd1 N (fun _ ↦ 1) hN (fun _ ↦ by simp)
  set e := complexToRealEuclideanIsometry σ
  refine ⟨e.symm w', (LinearIsometryEquiv.norm_map _ _).trans_le hw'δ, ?_⟩
  -- Every point of the image is far from `e.symm w'`.
  set τ := K * ((1 + d) * B / 2 ^ d)
  have hfar (z : EuclideanSpace ℂ σ) (hz : z ∈ closedBall 0 1 ∩ {z | (z i₀).re = 0}) :
      δ / (C₂ * d ^ a) - τ ≤ dist (e.symm w') (F z) := by
    obtain ⟨c, hc, hzc⟩ := hcov z hz.1
    obtain ⟨A, rfl⟩ : ∃ A : T, A.val = c := ⟨⟨c, hc⟩, rfl⟩
    set y : σ' → ℝ := fun t ↦ rc z.ofLp t.val
    have hPF := hP A z hzc
    simp only [mul_zero, zero_add, add_zero] at hPF
    have hreal : (WithLp.toLp 2 fun t ↦ eval y (N A t) / eval y (1 : MvPolynomial σ' ℝ)) =
        e (WithLp.toLp 2 fun i ↦ eval (z.ofLp - A.val) (P A i)) := by
      have hy (q : MvPolynomial (σ ⊕ σ) ℝ) :
          eval y (aeval (g A.val) q) = eval (rc (z.ofLp - A.val)) q := by
        rw [hev, hgz A.val z hz.2]
      ext t
      rcases t with i | i
      · simp only [N, Sum.elim_inl, map_one, div_one, hy]
        simp [e, (hpe A i (z.ofLp - A.val)).1, rc]
      · simp only [N, Sum.elim_inr, map_one, div_one, hy]
        simp [e, (hpe A i (z.ofLp - A.val)).2, rc]
    have h1 := hw' A y (by simp)
    rw [hreal, ← e.symm.dist_map, e.symm_apply_apply] at h1
    have h2 := dist_triangle (e.symm w') (F z) (WithLp.toLp 2 fun i ↦ eval (z.ofLp - A.val) (P A i))
    rw [dist_eq_norm (F z)] at h2
    linarith
  -- The comparison of constants.
  set u := δ / L ^ (a + 1)
  set v := ((d : ℝ) + 1) / 2 ^ d
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have hτ : τ = K * B * v := by simp only [τ, v]; ring
  have hdd : (d : ℝ) ^ a ≤ ((d : ℝ) + 1) ^ a := pow_le_pow_left₀ (by positivity) (by linarith) a
  have habs : |B| = B := abs_of_nonneg hB
  have hmain : B * u + K * B * v < δ / (C₂ * d ^ a) := by
    rw [lt_div_iff₀ (by positivity)]
    have h3 : B * u + K * B * v ≤ (K + 1) * (|B| + 1) * (u + v) := by
      rw [habs]
      nlinarith [mul_nonneg hK hu, mul_nonneg hB hu, mul_nonneg hB hv, mul_nonneg hK hv,
        mul_nonneg (mul_nonneg hK hB) hu]
    calc (B * u + K * B * v) * (C₂ * d ^ a) ≤
          ((K + 1) * (|B| + 1) * (u + v)) * (C₂ * ((d : ℝ) + 1) ^ a) := by
          gcongr
      _ = C₂ * (K + 1) * (|B| + 1) * ((d : ℝ) + 1) ^ a * (u + v) := by ring
      _ < δ := hlt
  have hne : (F '' (closedBall 0 1 ∩ {z | (z i₀).re = 0})).Nonempty :=
    ⟨F 0, 0, ⟨mem_closedBall_self zero_le_one, by simp⟩, rfl⟩
  refine lt_of_lt_of_le (b := δ / (C₂ * d ^ a) - τ) (by rw [hτ]; linarith) ?_
  refine (le_infDist hne).2 ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hfar z hz

/-- **Avoidance along a real hyperplane.** Let `i₀ : σ` and `1 < R`. There are `c > 0`, an
exponent `p` and `δ₀ > 0` such that for every `0 < δ < δ₀`, every map `F` holomorphic on
`ball 0 R` with `‖F‖ ≤ 1` there has a point `w` with `‖w‖ ≤ δ` at distance at least
`c * δ / log (1 / δ) ^ p` from the image under `F` of the closed unit ball intersected with the
real hyperplane `{z | (z i₀).re = 0}`. -/
theorem exists_infDist_image_realHyperplane_ge (i₀ : σ) {R : ℝ} (hR : 1 < R) :
    ∃ c > 0, ∃ p : ℕ, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ F : EuclideanSpace ℂ σ → EuclideanSpace ℂ σ,
        DifferentiableOn ℂ F (ball 0 R) → (∀ z ∈ ball 0 R, ‖F z‖ ≤ 1) →
        ∃ w : EuclideanSpace ℂ σ, ‖w‖ ≤ δ ∧
          c * δ / Real.log (1 / δ) ^ p ≤
            infDist w (F '' (closedBall 0 1 ∩ {z | (z i₀).re = 0})) := by
  obtain ⟨p, -, δ₀, hδ₀, h⟩ := exists_norm_le_lt_infDist_image_realHyperplane_of_norm_le i₀ hR 1
  refine ⟨1, one_pos, p, δ₀, hδ₀, fun δ hδ hδ₀' F hF hFB ↦ ?_⟩
  obtain ⟨w, hw, hwF⟩ := (h δ hδ hδ₀').2 F hF hFB
  exact ⟨w, hw, by rw [one_mul] at hwF ⊢; exact hwF.le⟩

end SymplecticGeometry

end
