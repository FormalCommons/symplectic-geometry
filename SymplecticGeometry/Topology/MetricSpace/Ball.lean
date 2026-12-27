/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The open ball, the sphere and the closed ball

In a pseudometric space, the closed ball is the union of the open ball and the sphere of the same
centre and radius (`Metric.ball_union_sphere`). This file draws two consequences.

As subsets of the closed ball, the open ball and the sphere are complements of each other, and so
the sphere is homeomorphic to the complement of the open ball in the closed ball, by its
inclusion.

A bijection of a pseudometric space that maps an open ball onto itself and fixes the sphere of
the same centre and radius pointwise maps the closed ball onto itself.

In a metric space, the closed balls of a small enough common radius about finitely many distinct
points are pairwise disjoint.

## Main results

* `Metric.range_inclusion_ball_eq_compl`: the open ball is the complement of the sphere in the
  closed ball, as ranges of inclusions.
* `Metric.sphereHomeomorphComplRangeInclusionBall`: the sphere is homeomorphic to the complement
  of the open ball in the closed ball.
* `Equiv.image_closedBall_eq_of_eqOn_sphere`: the closed ball is mapped onto itself.
* `Set.InjOn.eventually_pairwiseDisjoint_closedBall`: small closed balls about distinct points
  are pairwise disjoint.
-/

public section

noncomputable section

open Set Metric Topology

namespace Metric

/-- In a pseudometric space, the open ball is the complement of the sphere in the closed ball. -/
theorem range_inclusion_ball_eq_compl {α : Type*} [PseudoMetricSpace α] (x : α) (r : ℝ) :
    range (inclusion (ball_subset_closedBall : ball x r ⊆ closedBall x r)) =
      (range (inclusion (sphere_subset_closedBall : sphere x r ⊆ closedBall x r)))ᶜ := by
  ext w
  have hw := mem_closedBall.1 w.property
  simp only [range_inclusion, mem_ofPred_eq, mem_compl_iff, mem_ball, mem_sphere]
  exact ⟨ne_of_lt, fun h ↦ lt_of_le_of_ne hw h⟩

/-- In a pseudometric space, the sphere is homeomorphic to the complement of the open ball in the
closed ball, by the inclusion of the sphere in the closed ball, whose range is that complement
(`Metric.range_inclusion_ball_eq_compl`). -/
def sphereHomeomorphComplRangeInclusionBall {α : Type*} [PseudoMetricSpace α] (x : α) (r : ℝ) :
    sphere x r ≃ₜ ((range (inclusion (ball_subset_closedBall : ball x r ⊆ closedBall x r)))ᶜ :
      Set (closedBall x r)) :=
  (IsEmbedding.inclusion sphere_subset_closedBall).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_inclusion_ball_eq_compl, compl_compl]))

/-- `Metric.sphereHomeomorphComplRangeInclusionBall` sends a point of the sphere to itself. -/
@[simp]
theorem coe_coe_sphereHomeomorphComplRangeInclusionBall_apply {α : Type*} [PseudoMetricSpace α]
    (x : α) (r : ℝ) (z : sphere x r) :
    ((sphereHomeomorphComplRangeInclusionBall x r z : closedBall x r) : α) = z :=
  (rfl)

/-- The inverse of `Metric.sphereHomeomorphComplRangeInclusionBall` sends a point of the closed
ball off the open ball to itself, as a point of the sphere. -/
@[simp]
theorem coe_coe_sphereHomeomorphComplRangeInclusionBall_symm_apply {α : Type*}
    [PseudoMetricSpace α] (x : α) (r : ℝ)
    (w : ((range (inclusion (ball_subset_closedBall : ball x r ⊆ closedBall x r)))ᶜ :
      Set (closedBall x r))) :
    (((sphereHomeomorphComplRangeInclusionBall x r).symm w : sphere x r) : α) =
      ((w : closedBall x r) : α) := by
  conv_rhs => rw [← (sphereHomeomorphComplRangeInclusionBall x r).apply_symm_apply w]
  rw [coe_coe_sphereHomeomorphComplRangeInclusionBall_apply]

end Metric

/-- A bijection of a pseudometric space that maps the open ball `ball a r` onto itself
(`σ x ∈ ball a r ↔ x ∈ ball a r`) and fixes the sphere `sphere a r` pointwise maps the closed
ball `closedBall a r` onto itself. -/
theorem Equiv.image_closedBall_eq_of_eqOn_sphere {X : Type*} [PseudoMetricSpace X]
    (σ : X ≃ X) {a : X} {r : ℝ} (hball : ∀ x, σ x ∈ ball a r ↔ x ∈ ball a r)
    (hsphere : EqOn σ id (sphere a r)) : σ '' closedBall a r = closedBall a r := by
  have hb : σ '' ball a r = ball a r := by
    rw [σ.image_eq_preimage_symm]
    ext y
    simpa using (hball (σ.symm y)).symm
  rw [← ball_union_sphere, image_union, hb, hsphere.image_eq_self]

/-- In a metric space, if `c` is injective on a finset `s`, then for every small enough radius
`r` the closed balls `closedBall (c i) r`, `i ∈ s`, are pairwise disjoint. -/
theorem Set.InjOn.eventually_pairwiseDisjoint_closedBall {α ι : Type*} [MetricSpace α]
    {c : ι → α} {s : Finset ι} (hc : InjOn c s) :
    ∀ᶠ r in 𝓝 (0 : ℝ), (s : Set ι).PairwiseDisjoint fun i => closedBall (c i) r := by
  have : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r + r < dist (c i) (c j) :=
    (Filter.eventually_all_finset s).2 fun i hi => (Filter.eventually_all_finset s).2 fun j hj =>
      Filter.eventually_imp_distrib_left.2 fun hij =>
        (eventually_lt_nhds (half_pos (dist_pos.2 fun h => hij (hc hi hj h)))).mono
          fun _ _ => by linarith
  filter_upwards [this] with r hr i hi j hj hij
  exact closedBall_disjoint_closedBall (hr i hi j hj hij)

end

end
