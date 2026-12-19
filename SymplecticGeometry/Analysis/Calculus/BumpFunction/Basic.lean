/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Smooth bump functions: vanishing outside the outer ball, and disjoint cutoffs

A bump function `f : ContDiffBump c` is `0` on a neighbourhood of every point `x` with
`f.rOut < dist x c` (`ContDiffBump.eventuallyEq_zero_of_rOut_lt_dist`), since such a point lies
outside `tsupport f = closedBall c f.rOut`. This complements Mathlib's
`ContDiffBump.eventuallyEq_one_of_mem_ball` and the pointwise `ContDiffBump.zero_of_le_dist`.

At finitely many distinct points, bump functions of a common small radius give smooth cutoffs
with values in `[0, 1]`, each equal to `1` near its point, supported in a given neighbourhood of
it, and with pairwise disjoint supports
(`SymplecticGeometry.exists_contDiff_pairwise_disjoint_tsupport`).
-/

public section

open Filter Metric
open scoped Topology ContDiff

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E] {c x : E}
  (f : ContDiffBump c)

/-- A bump function vanishes on a neighbourhood of every point outside its closed outer ball. -/
theorem eventuallyEq_zero_of_rOut_lt_dist (h : f.rOut < dist x c) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 <| by
    rwa [f.tsupport_eq, mem_closedBall, not_le]

end ContDiffBump

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]

/-- Smooth cutoffs at finitely many distinct points `p i`: for neighbourhoods `N i` of the
`p i`, there are smooth functions `χ i` with values in `[0, 1]`, each equal to `1` on a
neighbourhood of `p i`, with `tsupport (χ i) ⊆ N i`, and with pairwise disjoint topological
supports. -/
theorem exists_contDiff_pairwise_disjoint_tsupport {ι : Type*} [Finite ι] {p : ι → E}
    (hp : Function.Injective p) {N : ι → Set E} (hN : ∀ i, N i ∈ 𝓝 (p i)) :
    ∃ χ : ι → E → ℝ, (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i x, χ i x ∈ Set.Icc 0 1) ∧
      (∀ i, χ i =ᶠ[𝓝 (p i)] 1) ∧ (∀ i, tsupport (χ i) ⊆ N i) ∧
      Pairwise (Function.onFun Disjoint fun i ↦ tsupport (χ i)) := by
  have hr : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, closedBall (p i) r ⊆ N i ∧
      ∀ j, i ≠ j → r + r < dist (p i) (p j) := by
    refine eventually_all.2 fun i ↦ (eventually_closedBall_subset (hN i)).and
      (eventually_all.2 fun j ↦ ?_)
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    · have h0 : Tendsto (fun r : ℝ ↦ r + r) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id.add tendsto_id : Tendsto (fun r : ℝ ↦ r + r) (𝓝 0) (𝓝 (0 + 0)))
      filter_upwards [h0.eventually (eventually_lt_nhds (dist_pos.2 (hp.ne hij)))] with r hr _
        using hr
  obtain ⟨r, hr, hr0 : 0 < r⟩ :=
    ((hr.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  let f : ∀ i, ContDiffBump (p i) := fun _ ↦ ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hf : ∀ i, tsupport (f i) = closedBall (p i) r := fun i ↦ (f i).tsupport_eq
  refine ⟨fun i ↦ f i, fun i ↦ (f i).contDiff, fun i _ ↦ ⟨(f i).nonneg, (f i).le_one⟩,
    fun i ↦ (f i).eventuallyEq_one, fun i ↦ (hf i).trans_subset (hr i).1, fun i j hij ↦ ?_⟩
  simp only [Function.onFun, hf]
  exact closedBall_disjoint_closedBall ((hr i).2 j hij)

end SymplecticGeometry

end
