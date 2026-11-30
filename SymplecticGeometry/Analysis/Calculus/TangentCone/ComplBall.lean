/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Unique differentiability on the complement of an open ball

In a real normed space, the complement of an open ball is a set of unique differentiability
(`uniqueDiffOn_compl_ball`). At a point `z` of the sphere, a norming functional `g` of `z - c`
(Hahn–Banach, `exists_dual_vector`) gives the closed half-space `{w | ‖z - c‖ ≤ g (w - c)}`,
which lies outside the open ball, is convex, has nonempty interior and contains `z`, so it is a
set of unique differentiability at `z` by `uniqueDiffWithinAt_convex`. Points off the sphere are
interior points.

So a function that is differentiable at a point `z` of the sphere is determined to first order at
`z` by its values outside the ball: two such functions that agree there near `z` have the same
derivative at `z`.
-/

public section

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The complement of an open ball in a real normed space is a set of unique
differentiability. -/
theorem uniqueDiffOn_compl_ball (c : E) (r : ℝ) : UniqueDiffOn ℝ (ball c r)ᶜ := by
  intro z hz
  rw [mem_compl_iff, mem_ball, not_lt] at hz
  by_cases hzc : ‖z - c‖ = 0
  · -- Then `r ≤ 0`, the ball is empty and its complement is everything.
    have hr : r ≤ 0 := by rwa [dist_eq_norm, hzc] at hz
    rw [ball_eq_empty.2 hr, compl_empty]
    exact uniqueDiffWithinAt_univ
  obtain ⟨g, hg, hgz⟩ := exists_dual_vector ℝ (z - c) hzc
  rw [map_sub, RCLike.ofReal_real_eq_id, id_eq] at hgz
  set H : Set E := {w | ‖z - c‖ + g c ≤ g w}
  have hHsub : H ⊆ (ball c r)ᶜ := fun w (hw : _ ≤ _) ↦ by
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm]
    have h := (le_abs_self _).trans ((g.le_opNorm (w - c)).trans_eq (by rw [hg, one_mul]))
    rw [map_sub] at h
    rw [dist_eq_norm] at hz
    linarith
  have hconv : Convex ℝ H := convex_halfSpace_ge g.toLinearMap.isLinear _
  have hint : (interior H).Nonempty := by
    refine ⟨c + (2 : ℝ) • (z - c), interior_mono (s := {w | ‖z - c‖ + g c < g w})
      (fun w (hw : _ < _) ↦ le_of_lt hw) ?_⟩
    rw [(isOpen_lt continuous_const g.continuous).interior_eq]
    have : 0 < ‖z - c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzc)
    simp only [mem_ofPred_eq, map_add, map_smul, map_sub, smul_eq_mul]
    linarith
  have hzH : z ∈ H := show _ ≤ _ by linarith
  exact (uniqueDiffWithinAt_convex hconv hint (subset_closure hzH)).mono hHsub

end
