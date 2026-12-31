/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import SymplecticGeometry.Topology.MetricSpace.Ball

/-!
# Smooth bump functions: vanishing outside the outer ball, and disjoint cutoffs

A bump function `f : ContDiffBump c` is `0` on a neighbourhood of every point `x` with
`f.rOut < dist x c` (`ContDiffBump.eventuallyEq_zero_of_rOut_lt_dist`), since such a point lies
outside `tsupport f = closedBall c f.rOut`. This complements Mathlib's
`ContDiffBump.eventuallyEq_one_of_mem_ball` and the pointwise `ContDiffBump.zero_of_le_dist`.
In a nontrivial space, a Lipschitz constant `L` of `f` satisfies `1 ≤ L * (f.rOut - f.rIn)`
(`ContDiffBump.one_le_mul_sub_of_lipschitzWith`).

At finitely many distinct points, bump functions of a common small radius give smooth cutoffs
with values in `[0, 1]`, each equal to `1` near its point and to `0` near each of the other
points, supported in a given neighbourhood of its point, and with pairwise disjoint supports
(`SymplecticGeometry.exists_contDiff_pairwise_disjoint_tsupport`).
-/

public section

open Filter Metric
open scoped Topology ContDiff NNReal

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E] {c x : E}
  (f : ContDiffBump c)

/-- A bump function vanishes on a neighbourhood of every point outside its closed outer ball. -/
theorem eventuallyEq_zero_of_rOut_lt_dist (h : f.rOut < dist x c) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 <| by
    rwa [f.tsupport_eq, mem_closedBall, not_le]

/-- A Lipschitz constant `L` of a bump function `f` is at least `1 / (f.rOut - f.rIn)` in a
nontrivial space: along a ray from `c`, `f` falls from `1` to `0` over a segment of length
`f.rOut - f.rIn`. -/
theorem one_le_mul_sub_of_lipschitzWith [Nontrivial E] {L : ℝ≥0} (hL : LipschitzWith L f) :
    1 ≤ L * (f.rOut - f.rIn) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have h1 : f (c + f.rIn • v) = 1 :=
    f.one_of_mem_closedBall (by simp [dist_eq_norm, norm_smul, hv, abs_of_pos f.rIn_pos])
  have h0 : f (c + f.rOut • v) = 0 :=
    f.zero_of_le_dist (by simp [dist_eq_norm, norm_smul, hv, abs_of_pos f.rOut_pos])
  have := hL.dist_le_mul (c + f.rIn • v) (c + f.rOut • v)
  rw [h1, h0, dist_add_left, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm f.rIn,
    abs_of_pos (sub_pos.2 f.rIn_lt_rOut)] at this
  simpa using this

end ContDiffBump

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]

/-- Smooth cutoffs at finitely many distinct points `p i`: for neighbourhoods `N i` of the
`p i`, there are smooth functions `χ i` with values in `[0, 1]`, each equal to `1` on a
neighbourhood of `p i` and to `0` on a neighbourhood of each `p j` with `j ≠ i`, with
`tsupport (χ i) ⊆ N i`, and with pairwise disjoint topological supports. -/
theorem exists_contDiff_pairwise_disjoint_tsupport {ι : Type*} [Finite ι] {p : ι → E}
    (hp : Function.Injective p) {N : ι → Set E} (hN : ∀ i, N i ∈ 𝓝 (p i)) :
    ∃ χ : ι → E → ℝ, (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i x, χ i x ∈ Set.Icc 0 1) ∧
      (∀ i, χ i =ᶠ[𝓝 (p i)] 1) ∧ (∀ i j, i ≠ j → χ j =ᶠ[𝓝 (p i)] 0) ∧
      (∀ i, tsupport (χ i) ⊆ N i) ∧
      Pairwise (Function.onFun Disjoint fun i ↦ tsupport (χ i)) := by
  have := Fintype.ofFinite ι
  obtain ⟨r, hr0 : 0 < r, hN', hd⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
    ((eventually_all.2 fun i ↦ eventually_closedBall_subset (hN i)).and
      (hp.injOn (s := (Finset.univ : Finset ι))).eventually_pairwiseDisjoint_closedBall))).exists
    (f := 𝓝[>] (0 : ℝ))
  have hd : ∀ i j, i ≠ j → Disjoint (closedBall (p i) r) (closedBall (p j) r) :=
    fun i j ↦ hd (by simp) (by simp)
  let f : ∀ i, ContDiffBump (p i) := fun _ ↦ ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  refine ⟨fun i ↦ f i, fun i ↦ (f i).contDiff, fun i _ ↦ ⟨(f i).nonneg, (f i).le_one⟩,
    fun i ↦ (f i).eventuallyEq_one, fun i j hij ↦ (f j).eventuallyEq_zero_of_rOut_lt_dist ?_,
    fun i ↦ (f i).tsupport_eq.trans_subset (hN' i), fun i j hij ↦ ?_⟩
  · exact not_le.1 fun h ↦
      (hd i j hij).notMem_of_mem_left (mem_closedBall_self hr0.le) (mem_closedBall.2 h)
  simpa only [Function.onFun, ContDiffBump.tsupport_eq] using hd i j hij

end SymplecticGeometry

end
