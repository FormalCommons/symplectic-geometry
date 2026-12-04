/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import SymplecticGeometry.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat

/-!
# Functions vanishing to a given order on a set

Let `D : E → F` be `C^(N + 1)` on an open set `U` of a finite-dimensional real normed space,
with derivatives of order at most `N` zero at the points of a set `Z` that lie in `U`. Near a
compact set `K ⊆ Z` with `K ⊆ U`, the derivative of order `j ≤ N + 1` of `D` is then bounded by
a multiple of `infDist x Z ^ (N + 1 - j)`
(`IsCompact.exists_eventually_norm_iteratedFDeriv_le_mul_infDist_pow`).
For `N = 1` and `j ≤ 1` this is, in terms of iterated derivatives, the bound
`IsCompact.exists_eventually_norm_le_mul_infDist_sq_and_norm_fderiv_le_mul_infDist` of
`SymplecticGeometry.Analysis.Calculus.FDeriv.FirstOrderVanishing`.

The proof compares `x` with a nearest point `z` of `closure Z`
(`Metric.exists_mem_closure_dist_eq_infDist_of_mem_thickening`), at which the derivatives of
order at most `N` vanish by continuity, and applies Tau Ceti's
`TauCeti.norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero` on a ball about `z`, with the bound
on the derivative of order `N + 1` over a compact neighbourhood of `K`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]:
  the proof of Proposition 5.55 uses such estimates.
-/

public section

open Filter Metric Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A function vanishing to order `N + 1` on a set.** Let `D` be `C^(N + 1)` on an open set
`U` of a finite-dimensional real normed space, with `iteratedFDeriv ℝ j D z = 0` for all
`z ∈ Z ∩ U` and `j ≤ N`. If `K ⊆ Z` is compact and `K ⊆ U`, there is `C` such that
`‖iteratedFDeriv ℝ j D x‖ ≤ C * infDist x Z ^ (N + 1 - j)` for all `x` near `K` and `j ≤ N + 1`. -/
theorem IsCompact.exists_eventually_norm_iteratedFDeriv_le_mul_infDist_pow
    {N : ℕ} {D : E → F} {Z K U : Set E} (hK : IsCompact K) (hKZ : K ⊆ Z) (hU : IsOpen U)
    (hKU : K ⊆ U) (hD : ContDiffOn ℝ (N + 1) D U)
    (h0 : ∀ z ∈ Z ∩ U, ∀ j ≤ N, iteratedFDeriv ℝ j D z = 0) :
    ∃ C, ∀ᶠ x in 𝓝ˢ K, ∀ j ≤ N + 1,
      ‖iteratedFDeriv ℝ j D x‖ ≤ C * infDist x Z ^ (N + 1 - j) := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hDU : ∀ w ∈ U, ContDiffAt ℝ (N + 1 : ℕ) D w := fun w hw ↦
    hD.contDiffAt (hU.mem_nhds hw)
  obtain ⟨M, hM⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn
    fun w hw ↦ ((hDU w (hδU hw)).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  refine ⟨M, eventually_of_mem (thickening_mem_nhdsSet K (by positivity : 0 < δ / 3))
    fun x hx j hj ↦ ?_⟩
  obtain ⟨z, hzZ, hxz, hd, hzK⟩ :=
    Metric.exists_mem_closure_dist_eq_infDist_of_mem_thickening hKZ hx
  -- The ball of radius `δ / 3` about `z` lies within `δ` of `K`.
  have hball : ball z (δ / 3) ⊆ cthickening δ K := fun w hw ↦ by
    obtain ⟨k, hk, hzk⟩ := mem_thickening_iff.1 hzK
    refine thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨k, hk, ?_⟩)
    linarith [dist_triangle w z k, mem_ball.1 hw]
  have hzb : z ∈ ball z (δ / 3) := mem_ball_self (by positivity)
  have hxb : x ∈ ball z (δ / 3) := mem_ball.2 hd
  -- The derivatives of order at most `N` vanish at `z ∈ closure Z` by continuity.
  have hzU : z ∈ U := hδU (hball hzb)
  have hz0 : ∀ i ≤ N, iteratedFDeriv ℝ i D z = 0 := fun i hi ↦
    ((hDU z hzU).continuousAt_iteratedFDeriv (by exact_mod_cast hi.trans (Nat.le_succ N))
      ).continuousWithinAt.eq_const_of_mem_closure (hU.inter_closure ⟨hzU, hzZ⟩)
      fun y hy ↦ h0 y ⟨hy.2, hy.1⟩ i hi
  rcases hj.eq_or_lt with rfl | hj
  · simpa using hM x (hball hxb)
  have h := TauCeti.norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero (s := ball z (δ / 3))
    (k := N) (fun w hw ↦ hDU w (hδU (hball hw))) (convex_ball z _) hzb
    (fun w hw ↦ hM w (hball hw)) (fun i _ hi ↦ hz0 i hi) (N - j) (by omega) x hxb
  rwa [Nat.sub_sub_self (by omega), hz0 j (by omega), sub_zero, ← dist_eq_norm, hxz,
    show N - j + 1 = N + 1 - j by omega] at h
