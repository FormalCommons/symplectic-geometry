/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import SymplecticGeometry.Topology.UniformSpace.HeineCantor

/-!
# Dilates of a map continuous on a closed ball

Let `E` be a proper real normed space and `u` a map on `E` that is continuous on the closed ball
`closedBall 0 ρ`. For `0 ≤ c ≤ 1` the dilation `x ↦ c • x` maps this ball into itself, and the
dilates `u (c • ·)` tend to `u` uniformly on the ball as `c` tends to `1` from below
(`ContinuousOn.tendstoUniformlyOn_comp_smul_closedBall`). This is uniform continuity on the
compact set `[0, 1] × closedBall 0 ρ`, in the form of
`IsCompact.tendstoUniformlyOn_nhdsWithin_of_continuousOn`.
-/

public section

open Filter Metric Set Topology

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [UniformSpace F]

/-- Let `E` be a proper real normed space and `u : E → F` continuous on `closedBall 0 ρ`. Then
the dilates `u (c • ·)` tend to `u` uniformly on `closedBall 0 ρ` as the real factor `c` tends
to `1` from below. -/
theorem ContinuousOn.tendstoUniformlyOn_comp_smul_closedBall [ProperSpace E] {u : E → F}
    {ρ : ℝ} (hu : ContinuousOn u (closedBall 0 ρ)) :
    TendstoUniformlyOn (fun (c : ℝ) x ↦ u (c • x)) u (𝓝[≤] 1) (closedBall 0 ρ) := by
  have hmaps : MapsTo (fun p : ℝ × E ↦ p.1 • p.2) (Icc 0 1 ×ˢ closedBall 0 ρ)
      (closedBall 0 ρ) := fun p hp ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.1.2).trans (mem_closedBall_zero_iff.1 hp.2)
  have h := (isCompact_closedBall (0 : E) ρ).tendstoUniformlyOn_nhdsWithin_of_continuousOn
    (f := fun (c : ℝ) x ↦ u (c • x)) (hu.comp (by fun_prop) hmaps)
    (right_mem_Icc.2 zero_le_one)
  simp only [one_smul] at h
  rwa [nhdsWithin_Icc_eq_nhdsLE zero_lt_one] at h

end
