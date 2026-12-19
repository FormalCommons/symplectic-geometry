/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Smooth bump functions with shrinking supports, and cutoffs away from a finite set

At every point `c` of a finite-dimensional Hausdorff manifold there is a sequence of smooth bump
functions centred at `c` whose topological supports shrink to `{c}`: every other point lies
outside them from some index on (`SmoothBumpFunction.exists_seq_eventually_notMem_tsupport`). We
take outer radii `rOut / (n + 1)` in the extended chart at `c`.

For a finite set `Z`, the products over `z ∈ Z` of `1 - f z k`, with `f z` such a sequence at `z`,
are functions `χ k` with values in `[0, 1]` that vanish on a neighbourhood of `Z` and, at every
point off `Z`, equal `1` for all large `k`
(`Set.Finite.exists_seq_contMDiff_eventually_zero_eventually_one`). On a `C^n` manifold, `n ≤ ∞`,
they are `C^n`, by Tau Ceti's `SmoothBumpFunction.contMDiff_of_isManifold`.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]

namespace SmoothBumpFunction

variable (I) in
/-- At a point `c` of a finite-dimensional Hausdorff manifold there are smooth bump functions
`f n` centred at `c` whose topological supports shrink to `{c}`: every point `x ≠ c` lies outside
`tsupport (f n)` for all large `n`. -/
theorem exists_seq_eventually_notMem_tsupport (c : M) :
    ∃ f : ℕ → SmoothBumpFunction I c, ∀ x ≠ c, ∀ᶠ n in atTop, x ∉ tsupport (f n) := by
  obtain f₀ : SmoothBumpFunction I c := Classical.arbitrary _
  have hr : ∀ n : ℕ, 0 < f₀.rOut / (n + 1) := fun n ↦ div_pos f₀.rOut_pos n.cast_add_one_pos
  let f : ℕ → SmoothBumpFunction I c := fun n ↦
    { rIn := f₀.rOut / (n + 1) / 2
      rOut := f₀.rOut / (n + 1)
      rIn_pos := half_pos (hr n)
      rIn_lt_rOut := half_lt_self (hr n)
      closedBall_subset := (inter_subset_inter_left _ (closedBall_subset_closedBall
        (div_le_self f₀.rOut_pos.le (le_add_of_nonneg_left n.cast_nonneg)))).trans
          f₀.closedBall_subset }
  refine ⟨f, fun x hxc ↦ ?_⟩
  by_cases hx : x ∈ (extChartAt I c).source
  swap
  · exact Eventually.of_forall fun n hxn ↦ hx ((f n).tsupport_subset_extChartAt_source hxn)
  have hd : 0 < dist (extChartAt I c x) (extChartAt I c c) :=
    dist_pos.2 fun h ↦ hxc ((extChartAt I c).injOn hx (mem_extChartAt_source c) h)
  have hlim :
      ∀ᶠ n : ℕ in atTop, f₀.rOut / (n + 1) < dist (extChartAt I c x) (extChartAt I c c) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat f₀.rOut).comp
      (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hd)
  filter_upwards [hlim] with n hn hxn
  obtain ⟨y, hy, rfl⟩ := (f n).tsupport_subset_symm_image_closedBall hxn
  rw [(extChartAt I c).right_inv ((f n).closedBall_subset hy)] at hn
  exact (mem_closedBall.1 hy.1).not_gt hn

end SmoothBumpFunction

/-- Smooth cutoffs away from a finite set: for a finite set `Z` of a finite-dimensional Hausdorff
`C^n` manifold, `n ≤ ∞`, there are `C^n` functions `χ k` with values in `[0, 1]`, each vanishing on
a neighbourhood of `Z`, such that at every point off `Z` the values `χ k x` equal `1` for all large
`k`. -/
theorem Set.Finite.exists_seq_contMDiff_eventually_zero_eventually_one {n : ℕ∞ω}
    [ENat.LEInfty n] [IsManifold I n M] {Z : Set M} (hZ : Z.Finite) :
    ∃ χ : ℕ → M → ℝ, (∀ k, CMDiff n (χ k)) ∧ (∀ k x, χ k x ∈ Icc 0 1) ∧
      (∀ k, ∀ᶠ x in 𝓝ˢ Z, χ k x = 0) ∧ ∀ x ∉ Z, ∀ᶠ k in atTop, χ k x = 1 := by
  choose f hf using SmoothBumpFunction.exists_seq_eventually_notMem_tsupport (M := M) I
  refine ⟨fun k x ↦ ∏ z ∈ hZ.toFinset, (1 - f z k x), fun k ↦ ?_, fun k x ↦ ?_, fun k ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact contMDiff_finsetProd fun z _ ↦ contMDiff_const.sub (f z k).contMDiff_of_isManifold
  · exact ⟨Finset.prod_nonneg fun z _ ↦ sub_nonneg.2 (f z k).le_one,
      Finset.prod_le_one₀ (fun z _ ↦ sub_nonneg.2 (f z k).le_one)
        fun z _ ↦ sub_le_self _ (f z k).nonneg⟩
  · refine eventually_nhdsSet_iff_forall.2 fun z hz ↦ ?_
    filter_upwards [(f z k).eventuallyEq_one] with y hy
    exact Finset.prod_eq_zero (hZ.mem_toFinset.2 hz) (by simp [hy])
  · filter_upwards [(Finset.eventually_all hZ.toFinset).2 fun z hz ↦
      hf z x fun h ↦ hx (h ▸ hZ.mem_toFinset.1 hz)] with k hk
    exact Finset.prod_eq_one fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport (hk z hz)]

end
