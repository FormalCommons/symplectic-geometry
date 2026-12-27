/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# The chart at `∞` of the projective line: topology

Tau Ceti's chart `OnePoint.invChart` of `OnePoint 𝕜` reads `∞` as `0` and a finite point `z ≠ 0`
as `z⁻¹`. This file records two topological facts about its inverse, with few imports: it is an
open embedding of `𝕜`, and for `0 < r` the closed ball of radius `r` in the affine chart and the
closed ball of radius `r⁻¹` in the chart at `∞` cover `OnePoint 𝕜`.

## Main results

* `OnePoint.isOpenEmbedding_invChart_symm`: the inverse of the chart at `∞` is an open embedding.
* `OnePoint.image_coe_closedBall_union_image_invChart_symm_closedBall`: the two closed balls of
  reciprocal radii, one in each chart, cover `OnePoint 𝕜`.
-/

public section

namespace OnePoint

open Metric Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

/-- The inverse of the chart `OnePoint.invChart` at `∞` is an open embedding of `𝕜` into
`OnePoint 𝕜`. -/
theorem isOpenEmbedding_invChart_symm :
    IsOpenEmbedding (invChart.symm : 𝕜 → OnePoint 𝕜) :=
  invChart.symm.isOpenEmbedding (by rw [OpenPartialHomeomorph.symm_source, invChart_target])

/-- **The two charts cover the projective line by closed balls.** For `0 < r`, every point of
`OnePoint 𝕜` is a point `c` of the affine chart with `‖c‖ ≤ r`, or the image under
`OnePoint.invChart.symm` of a point `w` with `‖w‖ ≤ r⁻¹`. -/
theorem image_coe_closedBall_union_image_invChart_symm_closedBall {r : ℝ} (hr : 0 < r) :
    ((↑) : 𝕜 → OnePoint 𝕜) '' closedBall 0 r ∪ invChart.symm '' closedBall 0 r⁻¹ = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  induction p using OnePoint.rec with
  | infty => exact Or.inr ⟨0, mem_closedBall_self (inv_pos.2 hr).le, invChart_symm_zero⟩
  | coe c =>
    by_cases hc : ‖c‖ ≤ r
    · exact Or.inl ⟨c, mem_closedBall_zero_iff.2 hc, rfl⟩
    · have hc0 : c ≠ 0 := by
        rintro rfl
        exact hc (by simpa using hr.le)
      refine Or.inr ⟨c⁻¹, ?_, by rw [invChart_symm_of_ne_zero (inv_ne_zero hc0), inv_inv]⟩
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_anti₀ hr (not_le.1 hc).le

end OnePoint

end
