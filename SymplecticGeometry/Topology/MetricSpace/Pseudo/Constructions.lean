/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Balls in products

A product of pseudometric spaces carries the sup distance, so a ball in it is the product of
balls of the same radius in the factors (`Metric.ball_prod_same`, `Metric.closedBall_prod_same`).
This file records that such a product of closed balls grows with the radius, and that a ball of
`α × ℝ` lies in a horizontal strip.

## Main results

* `Metric.closedBall_prod_closedBall_subset_of_le`: for `r ≤ r'`, the product
  `closedBall x r ×ˢ closedBall y r` lies in `closedBall x r' ×ˢ closedBall y r'`.
* `Metric.ball_subset_univ_prod_Ioo_sub_add`: a ball of radius `r` about `z` in `α × ℝ` lies in
  the strip `α × (z.2 - r, z.2 + r)`.

The latter is the open-interval form, about any point, of the private lemma
`TauCeti.ball_subset_univ_prod_Ico_sub_add` of Tau Ceti's
`TauCeti/MeasureTheory/Integral/Bochner/PeriodicStrip.lean`, and is proved in the same way.
-/

public section

/-- The product `closedBall x r ×ˢ closedBall y r` of closed balls of the same radius grows with
the radius. -/
theorem Metric.closedBall_prod_closedBall_subset_of_le {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {x : α} {y : β} {r r' : ℝ} (h : r ≤ r') :
    Metric.closedBall x r ×ˢ Metric.closedBall y r ⊆
      Metric.closedBall x r' ×ˢ Metric.closedBall y r' :=
  Set.prod_mono (Metric.closedBall_subset_closedBall h) (Metric.closedBall_subset_closedBall h)

/-- A ball of radius `r` about a point `z` of `α × ℝ` lies in the strip `α × (z.2 - r, z.2 + r)`,
for the sup distance of the product. -/
theorem Metric.ball_subset_univ_prod_Ioo_sub_add {α : Type*} [PseudoMetricSpace α] (z : α × ℝ)
    (r : ℝ) : Metric.ball z r ⊆ Set.univ ×ˢ Set.Ioo (z.2 - r) (z.2 + r) := by
  obtain ⟨x, a⟩ := z
  rw [← ball_prod_same, Real.ball_eq_Ioo]
  exact Set.prod_mono (Set.subset_univ _) subset_rfl

end
