/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Balls in a product with the real line

The product `α × ℝ` of a pseudometric space with the real line carries the sup distance, so a
ball in it is the product of a ball of `α` and an open interval of `ℝ`. This file records the
consequence that a ball lies in a horizontal strip.

## Main results

* `Metric.ball_subset_univ_prod_Ioo_sub_add`: a ball of radius `r` about `z` in `α × ℝ` lies in
  the strip `α × (z.2 - r, z.2 + r)`.

The lemma is the open-interval form, about any point, of the private lemma
`TauCeti.ball_subset_univ_prod_Ico_sub_add` of Tau Ceti's
`TauCeti/MeasureTheory/Integral/Bochner/PeriodicStrip.lean`, and is proved in the same way.
-/

public section

/-- A ball of radius `r` about a point `z` of `α × ℝ` lies in the strip `α × (z.2 - r, z.2 + r)`,
for the sup distance of the product. -/
theorem Metric.ball_subset_univ_prod_Ioo_sub_add {α : Type*} [PseudoMetricSpace α] (z : α × ℝ)
    (r : ℝ) : Metric.ball z r ⊆ Set.univ ×ˢ Set.Ioo (z.2 - r) (z.2 + r) := by
  obtain ⟨x, a⟩ := z
  rw [← ball_prod_same, Real.ball_eq_Ioo]
  exact Set.prod_mono (Set.subset_univ _) subset_rfl

end
