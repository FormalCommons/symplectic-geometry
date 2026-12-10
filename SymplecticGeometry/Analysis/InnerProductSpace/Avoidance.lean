/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.InnerProductSpace.RealAlgebraicTube
import SymplecticGeometry.RingTheory.MvPolynomial.ImageHypersurface

/-!
# Real avoidance for rational images

Let `card ι = card σ + 1`. A rational map `x ↦ (N i (x) / q(x))ᵢ` from `ℝ^σ` to
`EuclideanSpace ℝ ι`, with numerators and denominator of total degree at most `d ≥ 1`, stays
quantitatively away from some point of every ball about the origin: there are `C > 0` and `a`,
depending only on `card σ`, such that for every `δ > 0` some `w` with `‖w‖ ≤ δ` lies at distance
at least `δ / (C * d ^ a)` from every value `N x / q x` with `q x ≠ 0`.

## Main results

* `SymplecticGeometry.exists_forall_le_dist_eval_div_of_finite`: the estimate for the rational
  maps `N k / q k` of a finite family, indexed by `k : κ`, at once, with `C` and `a` depending
  only on `card σ` and `card κ`.
* `SymplecticGeometry.exists_forall_le_dist_eval_div`: the estimate for one rational map.

## Proof

By `SymplecticGeometry.exists_mvPolynomial_ne_zero_eval_div_eq_zero`, the image of `N k / q k`
lies in the zero set of a nonzero polynomial `Q k` of total degree at most
`(n + 2)! * (d + 1) ^ (n + 1) ≤ (n + 2)! * 2 ^ (n + 1) * d ^ (n + 1)`, where `n = card σ`. All
the images lie in the zero set of the product `Q` of these polynomials. If every `w` in the
closed ball of radius `δ` were within `t = δ / (C * d ^ a)` of some value of some `N k / q k`, the
open ball of radius `δ` would lie in the `t`-thickening of the zero set of `Q`, and
`MvPolynomial.le_eight_mul_sq_mul_of_ball_subset_thickening` would give
`δ ≤ 8 * (totalDegree Q) ^ 2 * t`, which the choice `a = 2 * (n + 1)` and `C` large rules out.

This is the real counterpart of the algebraic part of the proof of
`SymplecticGeometry.exists_infDist_iUnion_image_ge`, Auroux's avoidance estimate [Auroux2000],
where the measure bound for complex tubes is replaced by the real bound above. In the library it
is the avoidance step of the real transversality estimate in the local step of Giroux's Lemma 14
[Giroux2017, Section B]. Giroux obtains that estimate from the quantitative Sard theorem of
[Donaldson1999, Section 5] in its real form, due to J.-P. Mohsen (arXiv:1307.0837, Section 6).
`GaussianDel/Transverse.lean` proves it instead by an algebraic route: the bad parameters lie
near the images of real rational maps, and this file gives a small parameter that stays away
from all of those images.

## References

* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000], Proposition 2.
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999], Section 5.
* J.-P. Mohsen, *Transversalité quantitative en géométrie symplectique : sous-variétés et
  hypersurfaces*, arXiv:1307.0837, Section 6.
-/

public section

open Metric MvPolynomial

namespace SymplecticGeometry

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- **Real avoidance for finitely many rational images.** Let `card ι = card σ + 1` and let `κ`
be finite. There are `C > 0` and `a` such that for every `δ > 0`, every `d ≥ 1` and all real
polynomials `N k i` and `q k` in the variables `σ` of total degree at most `d`, some
`w : EuclideanSpace ℝ ι` with `‖w‖ ≤ δ` lies at distance at least `δ / (C * d ^ a)` from
`(N k i (x) / q k (x))ᵢ` for every `k` and every `x` with `q k (x) ≠ 0`. -/
theorem exists_forall_le_dist_eval_div_of_finite (hι : Fintype.card ι = Fintype.card σ + 1)
    (κ : Type*) [Finite κ] :
    ∃ C > 0, ∃ a : ℕ, ∀ δ, 0 < δ → ∀ d : ℕ, 1 ≤ d →
      ∀ (N : κ → ι → MvPolynomial σ ℝ) (q : κ → MvPolynomial σ ℝ),
        (∀ k i, (N k i).totalDegree ≤ d) → (∀ k, (q k).totalDegree ≤ d) →
        ∃ w : EuclideanSpace ℝ ι, ‖w‖ ≤ δ ∧ ∀ k, ∀ x : σ → ℝ, eval x (q k) ≠ 0 →
          δ / (C * d ^ a) ≤ dist w (WithLp.toLp 2 fun i ↦ eval x (N k i) / eval x (q k)) := by
  cases nonempty_fintype κ
  set n := Fintype.card σ
  set B : ℕ := (Fintype.card κ + 1) * ((n + 2).factorial * 2 ^ (n + 1))
  have hB : (0 : ℝ) < B := by positivity
  refine ⟨16 * (B : ℝ) ^ 2, by positivity, 2 * (n + 1),
    fun δ hδ d hd N q hN hq ↦ ?_⟩
  choose Q hQ0 hQd hQ using fun k ↦
    exists_mvPolynomial_ne_zero_eval_div_eq_zero hι (N k) (q k) (hN k) (hq k)
  -- The degree of the product of the relations.
  set D := B * d ^ (n + 1)
  have hQD : (∏ k, Q k).totalDegree ≤ D :=
    calc _ ≤ ∑ k, (Q k).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _k : κ, (n + 2).factorial * (2 ^ (n + 1) * d ^ (n + 1)) := by
          refine Finset.sum_le_sum fun k _ ↦ (hQd k).trans (Nat.mul_le_mul_left _ ?_)
          rw [← mul_pow]
          exact Nat.pow_le_pow_left (by omega) _
      _ ≤ D := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, D, B]
          nlinarith [Nat.zero_le ((n + 2).factorial * (2 ^ (n + 1) * d ^ (n + 1)))]
  by_contra! hcon
  -- Otherwise the ball of radius `δ` lies in a thin tube around the zero set of the product.
  set t := δ / (16 * (B : ℝ) ^ 2 * (d : ℝ) ^ (2 * (n + 1)))
  have hsub : ball (0 : EuclideanSpace ℝ ι) δ ⊆
      thickening t {y : EuclideanSpace ℝ ι | eval y.ofLp (∏ k, Q k) = 0} := by
    intro w hw
    obtain ⟨k, x, hx, hlt⟩ := hcon w (mem_ball_zero_iff.1 hw).le
    refine mem_thickening_iff.2 ⟨_, ?_, hlt⟩
    simp only [Set.mem_ofPred_eq, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (hQ k x hx)
  have hmain := le_eight_mul_sq_mul_of_ball_subset_thickening
    (Finset.prod_ne_zero_iff.2 fun k _ ↦ hQ0 k) hQD hδ hsub
  have hDB : (D : ℝ) = B * (d : ℝ) ^ (n + 1) := by simp [D]
  have ht : 8 * (D : ℝ) ^ 2 * t = δ / 2 := by
    simp only [t, hDB, pow_mul']
    field_simp
    ring
  linarith

/-- **Real avoidance for rational images.** Let `card ι = card σ + 1`. There are `C > 0` and `a`
such that for every `δ > 0`, every `d ≥ 1` and all real polynomials `N i` and `q` in the variables
`σ` of total degree at most `d`, some `w : EuclideanSpace ℝ ι` with `‖w‖ ≤ δ` lies at distance at
least `δ / (C * d ^ a)` from `(N i (x) / q (x))ᵢ` for every `x` with `q (x) ≠ 0`. -/
theorem exists_forall_le_dist_eval_div (hι : Fintype.card ι = Fintype.card σ + 1) :
    ∃ C > 0, ∃ a : ℕ, ∀ δ, 0 < δ → ∀ d : ℕ, 1 ≤ d →
      ∀ (N : ι → MvPolynomial σ ℝ) (q : MvPolynomial σ ℝ),
        (∀ i, (N i).totalDegree ≤ d) → q.totalDegree ≤ d →
        ∃ w : EuclideanSpace ℝ ι, ‖w‖ ≤ δ ∧ ∀ x : σ → ℝ, eval x q ≠ 0 →
          δ / (C * d ^ a) ≤ dist w (WithLp.toLp 2 fun i ↦ eval x (N i) / eval x q) := by
  obtain ⟨C, hC, a, h⟩ := exists_forall_le_dist_eval_div_of_finite hι Unit
  refine ⟨C, hC, a, fun δ hδ d hd N q hN hq ↦ ?_⟩
  obtain ⟨w, hw, hdist⟩ := h δ hδ d hd (fun _ ↦ N) (fun _ ↦ q) (fun _ ↦ hN) (fun _ ↦ hq)
  exact ⟨w, hw, hdist ()⟩

end SymplecticGeometry

end
