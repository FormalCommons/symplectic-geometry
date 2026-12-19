/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The Hausdorff distance between images of one set under two maps

If two maps `f` and `g` are pointwise within extended distance `r` of each other on a set `s`,
then the images `f '' s` and `g '' s` are within Hausdorff extended distance `r`
(`Metric.hausdorffEDist_image_le_of_forall_edist_le`).
-/

public section

open Set

namespace Metric

variable {α β : Type*} [PseudoEMetricSpace β]

/-- If `edist (f a) (g a) ≤ r` for every `a ∈ s`, then the images of `s` under `f` and `g` are
within Hausdorff extended distance `r`. -/
theorem hausdorffEDist_image_le_of_forall_edist_le {f g : α → β} {s : Set α} {r : ENNReal}
    (h : ∀ a ∈ s, edist (f a) (g a) ≤ r) : hausdorffEDist (f '' s) (g '' s) ≤ r :=
  hausdorffEDist_le_of_mem_edist
    (forall_mem_image.2 fun a ha ↦ ⟨g a, mem_image_of_mem g ha, h a ha⟩)
    (forall_mem_image.2 fun a ha ↦
      ⟨f a, mem_image_of_mem f ha, by rw [edist_comm]; exact h a ha⟩)

end Metric

end
