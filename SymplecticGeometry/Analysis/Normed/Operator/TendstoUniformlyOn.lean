/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Unpacking uniform `C¹` convergence along the second coordinate

Let `f s t` be points of a normed space `E` and `D s t : ℝ × ℝ →L[ℝ] E` linear maps, indexed by
`s` along a filter and by `t` in a set `S`. If
`‖f s t - g t‖ + ‖D s t - dt ⊗ dg t‖ → 0` uniformly on `S`, where `dt ⊗ v` is the map
`(r, t) ↦ t • v`, then for `s` far out both `f s t` and the value `D s t (0, 1)` are uniformly
close to `g t` and to `dg t`. This is how the `C¹` convergence of the loops of a cylinder
`u (s, ·)` to a loop `x`, read in a chart, is used pointwise.

## Main results

* `TendstoUniformlyOn.eventually_norm_sub_le_and_norm_apply_sub_le`: the statement above.
-/

public section

open Filter

variable {α ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `‖f s t - g t‖ + ‖D s t - dt ⊗ dg t‖ → 0` uniformly on `S` along `l`, then for every
`ε > 0`, for `s` far out along `l`, `‖f s t - g t‖ ≤ ε` and `‖D s t (0, 1) - dg t‖ ≤ ε` for all
`t ∈ S`. -/
theorem TendstoUniformlyOn.eventually_norm_sub_le_and_norm_apply_sub_le {S : Set ι}
    {l : Filter α} {f : α → ι → E} {g dg : ι → E} {D : α → ι → ℝ × ℝ →L[ℝ] E}
    (h : TendstoUniformlyOn (fun s t ↦ ‖f s t - g t‖ +
      ‖D s t - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dg t)‖) 0 l S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ S, ‖f s t - g t‖ ≤ ε ∧ ‖D s t (0, 1) - dg t‖ ≤ ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with s hs t ht
  have h := hs t ht
  rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (by positivity)] at h
  have hD : D s t (0, 1) - dg t =
      (D s t - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dg t)) (0, 1) := by simp
  have hn := (D s t - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dg t)).le_opNorm (0, 1)
  rw [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one] at hn
  exact ⟨by linarith [norm_nonneg (D s t - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dg t))],
    by rw [hD]; linarith [norm_nonneg (f s t - g t)]⟩

end
