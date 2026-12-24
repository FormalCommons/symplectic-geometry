/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Integrals over small punctured balls

A function that is integrable near a point `z` of a metric space has small integral over small
punctured balls about `z`.

## Main results

* `MeasureTheory.IntegrableAtFilter.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`: if `f`
  is integrable at the filter `𝓝 z`, then `∫ y in ball z r \ {z}, f y ∂μ` tends to `0` as
  `r → 0⁺`.

The proof finds a ball about `z` on which `f` is integrable and applies Tau Ceti's
`TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`, which takes integrability on a
punctured ball.
-/

public section

open Filter Metric Set Topology

namespace MeasureTheory.IntegrableAtFilter

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- If `f` is integrable near `z`, its integral over the punctured balls `B_r(z) \ {z}` tends to
`0` as `r → 0⁺`. -/
theorem tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero {f : X → ℝ} {z : X}
    (hf : IntegrableAtFilter f (𝓝 z) μ) :
    Tendsto (fun r ↦ ∫ y in ball z r \ {z}, f y ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨t, ht, hft⟩ := hf
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  exact TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero hr
    (hft.mono_set (sdiff_subset.trans hrt))

end MeasureTheory.IntegrableAtFilter

end
