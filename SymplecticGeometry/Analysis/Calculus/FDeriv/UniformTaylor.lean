/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Holder.Interpolation

/-!
# A uniform second-order Taylor bound near a compact set

Let `f` be `C²` on an open set `s` of a finite-dimensional real normed space, and let `K ⊆ s` be
compact. Then `f` is uniformly close to its first-order Taylor polynomial near the points of `K`:
there are `r > 0` and `C > 0` with
`‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2` for `x ∈ K` and `‖y - x‖ < r`
(`IsCompact.exists_pos_norm_sub_sub_fderiv_le_mul_norm_sub_sq`).

The proof bounds the second derivative on a compact thickening of `K` inside `s`, so that the
mean value inequality makes `fderiv ℝ f` Lipschitz, with one constant, on the balls of a fixed
radius about the points of `K`; Tau Ceti's Taylor bound for a function with Hölder derivative,
`HolderOnWith.norm_sub_fderiv_le_of_mem_ball`, with exponent `1`, then gives the estimate on each
such ball.
-/

public section

open Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A uniform second-order Taylor bound.** Let `f` be `C²` on an open set `s` of a
finite-dimensional real normed space, and let `K ⊆ s` be compact. There are `r > 0` and `C > 0`
such that `‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2` for every `x ∈ K` and every `y`
with `‖y - x‖ < r`. -/
theorem IsCompact.exists_pos_norm_sub_sub_fderiv_le_mul_norm_sub_sq
    {f : E → F} {K s : Set E} (hK : IsCompact K) (hs : IsOpen s) (hKs : K ⊆ s)
    (hf : ContDiffOn ℝ 2 f s) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ K, ∀ y, ‖y - x‖ < r →
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_cthickening_subset_open hs hKs
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) s := hf.fderiv_of_isOpen hs (by norm_num)
  obtain ⟨M, hM⟩ := hK.cthickening.exists_bound_of_continuousOn
    ((h1.continuousOn_fderiv_of_isOpen hs le_rfl).mono hδs)
  set C := max M 1
  refine ⟨δ, hδ, C, by positivity, fun x hx y hy ↦ ?_⟩
  have hBK : ball x δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening hx δ)
  -- On `ball x δ`, the derivative of `f` is `C`-Lipschitz, by the bound on the second derivative.
  have hlip : LipschitzOnWith C.toNNReal (fderiv ℝ f) (ball x δ) :=
    (convex_ball x δ).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun v hv ↦ (h1.contDiffAt (hs.mem_nhds (hδs (hBK hv)))).differentiableAt one_ne_zero)
      fun v hv ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
        exact (hM v (hBK hv)).trans (le_max_left _ _)
  have := hlip.holderOnWith.norm_sub_fderiv_le_of_mem_ball
    (fun v hv ↦ ((hf.contDiffAt (hs.mem_nhds (hδs (hBK hv)))).differentiableAt
      two_ne_zero).differentiableWithinAt) (by rwa [mem_ball, dist_eq_norm])
  rwa [Real.coe_toNNReal _ (by positivity), NNReal.coe_one, Real.rpow_one, mul_assoc, ← sq] at this

end
