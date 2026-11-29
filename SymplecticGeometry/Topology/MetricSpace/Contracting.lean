/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Fixed points of maps that are non-expanding on a ball

Let `g` be a self-map of a metric space and `a` a point such that, on `closedBall a ρ`,
`2 ρ d(g x, g y) ≤ (d(x, a) + d(y, a)) d(x, y)`, and such that `2 d(g a, a) ≤ ρ`. The
Lipschitz constant `(d(x, a) + d(y, a)) / (2 ρ)` of `g` reaches `1` on the sphere of radius `ρ`,
so Banach's fixed point theorem (`ContractingWith.exists_fixedPoint`) does not apply. Still,
`g` has at most one fixed point in `closedBall a ρ`, and it has one in
`closedBall a (2 d(g a, a))` if the space is complete.

This is the metric core of Kantorovich's theorem on Newton's method in the critical case
`h = 1 / 2`: the simplified Newton map `x ↦ x - Df(a)⁻¹ f x` of a map whose derivative is
`c`-Lipschitz at `a`, `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖`, satisfies these hypotheses when
`‖Df(a)⁻¹‖ c ρ ≤ 1` and `2 ‖Df(a)⁻¹ f a‖ ≤ ρ`.

## Main results

* `SymplecticGeometry.exists_isFixedPt_mem_closedBall_of_two_mul_mul_dist_le`: existence, in a
  complete space.
* `Function.IsFixedPt.eq_of_two_mul_mul_dist_le`: uniqueness in `closedBall a ρ`.
* `SymplecticGeometry.lipschitzOnWith_one_of_two_mul_mul_dist_le`: such a map is `1`-Lipschitz
  on `closedBall a ρ`.

## Implementation notes

Existence follows the classical majorant argument for Kantorovich's theorem
[Ortega–Rheinboldt, Chapter 12]: the real sequence `t₀ = 0`, `t_{k+1} = η + t_k² / (2 ρ)`, with
`η = d(g a, a)`, stays below `2 η` and bounds the steps `d(g^[k] a, g^[k+1] a) ≤ t_{k+1} - t_k`,
so the iterates of `a` are a Cauchy sequence.

Uniqueness adapts the classical uniqueness argument at `h = 1 / 2`, which compares a second
fixed point with the iterates of `a`, with explicit bounds of our own:
`d(g^[k] a, a) ≤ ρ k / (k + 1)` and `d(z, g^[k] a)² ≤ ρ² / (k + 1)` for a fixed point `z` in
the ball, so that two fixed points are within `2 ρ / √(k + 1)` of each other for every `k`.

## References

* J. M. Ortega, W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*, Academic Press, 1970, Chapter 12.
* W. B. Gragg, R. A. Tapia, *Optimal error bounds for the Newton–Kantorovich theorem*,
  SIAM J. Numer. Anal. 11 (1974), 10–13.
-/

public section

open Metric Set Function Filter
open scoped Topology

variable {X : Type*} [MetricSpace X]

namespace SymplecticGeometry

/-- The first step of `Function.IsFixedPt.eq_of_two_mul_mul_dist_le`: the iterates of `a` satisfy
`d(g^[k] a, a) ≤ ρ k / (k + 1)`. -/
private lemma dist_iterate_mul_le {g : X → X} {a : X} {ρ : ℝ}
    (hg : ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ,
      2 * ρ * dist (g x) (g y) ≤ (dist x a + dist y a) * dist x y)
    (hga : 2 * dist (g a) a ≤ ρ) (hρ : 0 < ρ) (k : ℕ) :
    dist (g^[k] a) a * (k + 1) ≤ ρ * k := by
  induction k with
  | zero => simp
  | succ k hn =>
    rw [iterate_succ_apply']
    set p := g^[k] a
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hn0 := dist_nonneg (x := p) (y := a)
    have hp : p ∈ closedBall a ρ := mem_closedBall.2 (by nlinarith)
    push_cast
    -- `d(g p, a) ≤ d(g a, a) + d(g p, g a) ≤ ρ / 2 + d(p, a)² / (2 ρ)`.
    have h1 := hg p hp a (mem_closedBall_self hρ.le)
    rw [dist_self, add_zero] at h1
    have h2 : dist (g p) a ≤ dist (g p) (g a) + dist (g a) a := dist_triangle _ _ _
    have h3 : dist p a ^ 2 * (k + 2) * k ≤ (ρ * k) ^ 2 := by
      calc dist p a ^ 2 * (k + 2) * k ≤ dist p a ^ 2 * (k + 1) ^ 2 := by
            rw [mul_assoc]; gcongr; nlinarith
        _ = (dist p a * (k + 1)) ^ 2 := by ring
        _ ≤ (ρ * k) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
    have h4 : dist p a ^ 2 * (k + 2) ≤ ρ ^ 2 * k := by
      rcases hk.eq_or_lt with hk0 | _
      · rw [← hk0] at hn ⊢
        have : dist p a = 0 := by nlinarith
        simp [this]
      · nlinarith
    have h5 : 2 * ρ * dist (g p) a ≤ ρ ^ 2 + dist p a ^ 2 := by nlinarith
    have h6 : ρ * (dist (g p) a * (k + 1 + 1)) ≤ ρ * (ρ * (k + 1)) := by nlinarith
    exact le_of_mul_le_mul_left h6 hρ

/-- The second step of `Function.IsFixedPt.eq_of_two_mul_mul_dist_le`: a fixed point `z` of `g` in
`closedBall a ρ` satisfies `d(z, g^[k] a)² ≤ ρ² / (k + 1)`. -/
private lemma sq_dist_iterate_mul_le {g : X → X} {a : X} {ρ : ℝ}
    (hg : ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ,
      2 * ρ * dist (g x) (g y) ≤ (dist x a + dist y a) * dist x y)
    (hga : 2 * dist (g a) a ≤ ρ) (hρ : 0 < ρ) {z : X} (hz : z ∈ closedBall a ρ)
    (hgz : IsFixedPt g z) (k : ℕ) :
    dist z (g^[k] a) ^ 2 * (k + 1) ≤ ρ ^ 2 := by
  induction k with
  | zero => simpa using pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 hz) 2
  | succ k he =>
    have hn := dist_iterate_mul_le hg hga hρ k
    rw [iterate_succ_apply']
    set p := g^[k] a
    have hp : p ∈ closedBall a ρ := mem_closedBall.2 (by nlinarith)
    have hzρ := mem_closedBall.1 hz
    push_cast
    -- `d(z, g p) = d(g z, g p) ≤ (ρ + d(p, a)) / (2 ρ) d(z, p)`.
    have h1 := hg z hz p hp
    rw [hgz.eq] at h1
    have he0 := dist_nonneg (x := z) (y := p)
    have h2 : 2 * (k + 1) * dist z (g p) ≤ (2 * k + 1) * dist z p := by
      have : (dist z a + dist p a) * (k + 1) ≤ ρ * (2 * k + 1) := by nlinarith
      have : ρ * (2 * (k + 1) * dist z (g p)) ≤ ρ * ((2 * k + 1) * dist z p) := by nlinarith
      exact le_of_mul_le_mul_left this hρ
    have h3 : (2 * (k + 1) * dist z (g p)) ^ 2 ≤ ((2 * k + 1) * dist z p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have h4 : (2 * (k : ℝ) + 1) ^ 2 * (k + 2) ≤ 4 * (k + 1) ^ 3 := by nlinarith
    have h5 : ((2 * k + 1) * dist z p) ^ 2 * (k + 2) ≤ 4 * (k + 1) ^ 2 * ρ ^ 2 := by
      calc ((2 * k + 1) * dist z p) ^ 2 * (k + 2)
          = (2 * k + 1) ^ 2 * (k + 2) * dist z p ^ 2 := by ring
        _ ≤ 4 * (k + 1) ^ 3 * dist z p ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 4 * (k + 1) ^ 2 * (dist z p ^ 2 * (k + 1)) := by ring
        _ ≤ 4 * (k + 1) ^ 2 * ρ ^ 2 := by gcongr
    have h6 : 4 * (k + 1) ^ 2 * (dist z (g p) ^ 2 * (k + 1 + 1)) ≤ 4 * (k + 1) ^ 2 * ρ ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_left h6 (by positivity)

/-- The majorant sequence `t₀ = 0`, `t_{k+1} = η + t_k² / (2 ρ)` of
`exists_isFixedPt_mem_closedBall_of_two_mul_mul_dist_le` stays in `[0, 2 η]`. -/
private lemma iterate_majorant_mem_Icc {η ρ : ℝ} (hη : 0 ≤ η) (hηρ : 2 * η ≤ ρ) (hρ : 0 < ρ)
    (k : ℕ) :
    (fun s ↦ η + s ^ 2 / (2 * ρ))^[k] 0 ∈ Icc 0 (2 * η) := by
  induction k with
  | zero => simp [hη]
  | succ k ih =>
    rw [iterate_succ_apply']
    have : ((fun s ↦ η + s ^ 2 / (2 * ρ))^[k] 0) ^ 2 / (2 * ρ) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [ih.1, ih.2]
    exact ⟨add_nonneg hη (by positivity), by linarith⟩

/-- The iterates of `a` in `exists_isFixedPt_mem_closedBall_of_two_mul_mul_dist_le` are bounded
by the majorant sequence `t₀ = 0`, `t_{k+1} = η + t_k² / (2 ρ)`, with `η = d(g a, a)`:
`d(g^[k] a, a) ≤ t_k` and `d(g^[k] a, g^[k+1] a) ≤ t_{k+1} - t_k`. -/
private lemma dist_iterate_le_majorant {g : X → X} {a : X} {ρ : ℝ}
    (hg : ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ,
      2 * ρ * dist (g x) (g y) ≤ (dist x a + dist y a) * dist x y)
    (hga : 2 * dist (g a) a ≤ ρ) (hρ : 0 < ρ) (k : ℕ) :
    dist (g^[k] a) a ≤ (fun s ↦ dist (g a) a + s ^ 2 / (2 * ρ))^[k] 0 ∧
      dist (g^[k] a) (g^[k + 1] a) ≤ (fun s ↦ dist (g a) a + s ^ 2 / (2 * ρ))^[k + 1] 0 -
        (fun s ↦ dist (g a) a + s ^ 2 / (2 * ρ))^[k] 0 := by
  set t : ℕ → ℝ := fun k ↦ (fun s ↦ dist (g a) a + s ^ 2 / (2 * ρ))^[k] 0
  have hts (k : ℕ) : t (k + 1) = dist (g a) a + t k ^ 2 / (2 * ρ) := iterate_succ_apply' _ _ _
  have ht (k : ℕ) := iterate_majorant_mem_Icc dist_nonneg hga hρ k
  set x : ℕ → X := fun k ↦ g^[k] a
  have hxs (k : ℕ) : x (k + 1) = g (x k) := iterate_succ_apply' _ _ _
  have hmem {k : ℕ} (hk : dist (x k) a ≤ t k) : x k ∈ closedBall a ρ :=
    mem_closedBall.2 (by linarith [(ht k).2])
  induction k with
  | zero => simp [dist_comm a]
  | succ k ih =>
    obtain ⟨h0, h2⟩ := ih
    have h1 : dist (x (k + 1)) a ≤ t (k + 1) := by
      linarith [dist_triangle_left (x (k + 1)) a (x k)]
    refine ⟨h1, ?_⟩
    have key := hg _ (hmem h1) _ (hmem h0)
    rw [← hxs, ← hxs, dist_comm (x (k + 1)) (x k)] at key
    have hd : 2 * ρ * dist (x (k + 1)) (x (k + 1 + 1)) ≤ t (k + 1) ^ 2 - t k ^ 2 := by
      rw [dist_comm]
      calc _ ≤ (dist (x (k + 1)) a + dist (x k) a) * dist (x k) (x (k + 1)) := key
        _ ≤ (t (k + 1) + t k) * (t (k + 1) - t k) := by
          gcongr
          · linarith [(ht k).1, (ht (k + 1)).1]
        _ = _ := by ring
    have hdiff : t (k + 1 + 1) - t (k + 1) = (t (k + 1) ^ 2 - t k ^ 2) / (2 * ρ) := by
      rw [hts (k + 1), hts k]
      ring
    rw [hdiff, le_div_iff₀ (by positivity), mul_comm]
    exact hd

/-- A self-map `g` of a metric space with `2 ρ d(g x, g y) ≤ (d(x, a) + d(y, a)) d(x, y)` for
`x`, `y` in `closedBall a ρ` is `1`-Lipschitz on `closedBall a ρ`. -/
theorem lipschitzOnWith_one_of_two_mul_mul_dist_le {g : X → X} {a : X} {ρ : ℝ}
    (hg : ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ,
      2 * ρ * dist (g x) (g y) ≤ (dist x a + dist y a) * dist x y) :
    LipschitzOnWith 1 g (closedBall a ρ) := by
  refine LipschitzOnWith.mk_one fun x hx y hy ↦ ?_
  have hxa := mem_closedBall.1 hx
  have hya := mem_closedBall.1 hy
  rcases (dist_nonneg.trans hxa).eq_or_lt with rfl | hρ
  · rw [dist_le_zero.1 hxa, dist_le_zero.1 hya]
    simp
  have h := hg x hx y hy
  have : 2 * ρ * dist (g x) (g y) ≤ 2 * ρ * dist x y := by
    nlinarith [dist_nonneg (x := x) (y := y)]
  exact le_of_mul_le_mul_left this (by positivity)

/-- Let `g` be a self-map of a complete metric space such that
`2 ρ d(g x, g y) ≤ (d(x, a) + d(y, a)) d(x, y)` for `x`, `y` in `closedBall a ρ`, and
`2 d(g a, a) ≤ ρ`. Then `g` has a fixed point in `closedBall a (2 d(g a, a))`. -/
theorem exists_isFixedPt_mem_closedBall_of_two_mul_mul_dist_le [CompleteSpace X] {g : X → X}
    {a : X} {ρ : ℝ}
    (hg : ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ,
      2 * ρ * dist (g x) (g y) ≤ (dist x a + dist y a) * dist x y)
    (hga : 2 * dist (g a) a ≤ ρ) :
    ∃ z ∈ closedBall a (2 * dist (g a) a), IsFixedPt g z := by
  set η := dist (g a) a
  have hη : 0 ≤ η := dist_nonneg
  rcases (hη.trans (by linarith) : 0 ≤ ρ).eq_or_lt with rfl | hρ
  · exact ⟨a, mem_closedBall_self (by positivity), dist_le_zero.1 (by linarith)⟩
  set t : ℕ → ℝ := fun k ↦ (fun s ↦ η + s ^ 2 / (2 * ρ))^[k] 0
  have ht (k : ℕ) : t k ∈ Icc 0 (2 * η) := iterate_majorant_mem_Icc hη hga hρ k
  have ht0 : t 0 = 0 := iterate_zero_apply _ _
  have hx (k : ℕ) := dist_iterate_le_majorant hg hga hρ k
  -- The iterates of `a` form a Cauchy sequence, whose limit `z` lies in `closedBall a (2 η)`.
  have hsum : Summable fun k ↦ dist (g^[k] a) (g^[k + 1] a) := by
    refine summable_of_sum_range_le (c := 2 * η) (fun _ ↦ dist_nonneg) fun n ↦ ?_
    calc ∑ i ∈ Finset.range n, dist (g^[i] a) (g^[i + 1] a)
        ≤ ∑ i ∈ Finset.range n, (t (i + 1) - t i) := Finset.sum_le_sum fun i _ ↦ (hx i).2
      _ = t n := by rw [Finset.sum_range_sub, ht0, sub_zero]
      _ ≤ 2 * η := (ht n).2
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  have hzK : z ∈ closedBall a (2 * η) :=
    isClosed_closedBall.mem_of_tendsto hz (Eventually.of_forall fun k ↦ (hx k).1.trans (ht k).2)
  have hsub : closedBall a (2 * η) ⊆ closedBall a ρ := closedBall_subset_closedBall hga
  refine ⟨z, hzK, tendsto_nhds_unique ?_ (hz.comp (tendsto_add_atTop_nat 1))⟩
  -- `g` is continuous on `closedBall a ρ`, so `g (g^[k] a)` tends to `g z`.
  have hcont := ((lipschitzOnWith_one_of_two_mul_mul_dist_le hg).continuousOn z (hsub hzK)).tendsto
  have hmem : Tendsto (fun k ↦ g^[k] a) atTop (𝓝[closedBall a ρ] z) :=
    tendsto_nhdsWithin_iff.2
      ⟨hz, Eventually.of_forall fun k ↦ hsub (mem_closedBall.2 ((hx k).1.trans (ht k).2))⟩
  simpa only [comp_def, iterate_succ_apply'] using hcont.comp hmem

end SymplecticGeometry

/-- Let `g` be a self-map of a metric space such that
`2 ρ d(g x, g y) ≤ (d(x, a) + d(y, a)) d(x, y)` for `x`, `y` in `closedBall a ρ`, and
`2 d(g a, a) ≤ ρ`. Then `g` has at most one fixed point in `closedBall a ρ`. -/
theorem Function.IsFixedPt.eq_of_two_mul_mul_dist_le {g : X → X} {a : X} {ρ : ℝ} {x y : X}
    (hgx : IsFixedPt g x) (hgy : IsFixedPt g y)
    (hg : ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ,
      2 * ρ * dist (g x) (g y) ≤ (dist x a + dist y a) * dist x y)
    (hga : 2 * dist (g a) a ≤ ρ) (hx : x ∈ closedBall a ρ) (hy : y ∈ closedBall a ρ) :
    x = y := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans (mem_closedBall.1 hx)
  rcases hρ.eq_or_lt with rfl | hρ
  · rw [closedBall_zero, mem_singleton_iff] at hx hy
    rw [hx, hy]
  -- Both fixed points lie within `ρ / √(k + 1)` of `g^[k] a`, for every `k`.
  have hxy (k : ℕ) : dist x y ^ 2 * (k + 1) ≤ 4 * ρ ^ 2 := by
    have h1 := SymplecticGeometry.sq_dist_iterate_mul_le hg hga hρ hx hgx k
    have h2 := SymplecticGeometry.sq_dist_iterate_mul_le hg hga hρ hy hgy k
    have h3 : dist x y ≤ dist x (g^[k] a) + dist y (g^[k] a) := dist_triangle_right _ _ _
    have h4 : dist x y ^ 2 ≤ 2 * (dist x (g^[k] a) ^ 2 + dist y (g^[k] a) ^ 2) := by
      nlinarith [sq_nonneg (dist x (g^[k] a) - dist y (g^[k] a)), dist_nonneg (x := x) (y := y)]
    nlinarith
  by_contra hne
  have ht : 0 < dist x y ^ 2 := by
    have := dist_pos.2 hne
    positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * ρ ^ 2 / dist x y ^ 2)
  rw [div_lt_iff₀ ht] at hk
  nlinarith [hxy k]

end
