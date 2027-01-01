/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The measure `‖f‖ ^ p μ` of a function that is `Lᵖ` near every point

For `0 < p < ∞` and a function `f` that is `Lᵖ` on a neighbourhood of every point, the measure
`‖f‖ ^ p μ` is locally finite (`MeasureTheory.isLocallyFiniteMeasure_withDensity_eNorm_rpow`).
If moreover `μ` is locally finite, so is `‖f - c‖ ^ p μ` for every constant `c`
(`MeasureTheory.isLocallyFiniteMeasure_withDensity_eNorm_sub_rpow`).

These are the `Lᵖ` forms of Tau Ceti's
`MeasureTheory.LocallyIntegrable.isLocallyFiniteMeasure_withDensity_eNorm`, whose proof the first
one adapts: it passes to an open neighbourhood, where the measure `‖f‖ ^ p μ` is the integral of
`‖f‖ ^ p`.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {p : ℝ≥0∞}

/-- For `0 < p < ∞` and `f` that is `Lᵖ` on a neighbourhood of every point, the measure
`‖f‖ ^ p μ` is locally finite. The measure `μ` itself need not be. -/
theorem isLocallyFiniteMeasure_withDensity_eNorm_rpow {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : X → ε}
    (hf : ∀ x, ∃ s ∈ 𝓝 x, MemLp f p (μ.restrict s)) :
    IsLocallyFiniteMeasure (μ.withDensity fun x => ‖f x‖ₑ ^ p.toReal) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, hfs⟩ := hf x
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 hs
  refine ⟨U, hU.mem_nhds hxU, ?_⟩
  rw [withDensity_apply _ hU.measurableSet]
  exact lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp
    (hfs.mono_measure (Measure.restrict_mono hUs le_rfl)).eLpNorm_lt_top

/-- For a locally finite measure `μ`, `0 < p < ∞` and `f` that is `Lᵖ` on a neighbourhood of
every point, the measure `‖f - c‖ ^ p μ` is locally finite for every constant `c`. -/
theorem isLocallyFiniteMeasure_withDensity_eNorm_sub_rpow {E : Type*} [NormedAddCommGroup E]
    [IsLocallyFiniteMeasure μ] (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : X → E}
    (hf : ∀ x, ∃ s ∈ 𝓝 x, MemLp f p (μ.restrict s)) (c : E) :
    IsLocallyFiniteMeasure (μ.withDensity fun x => ‖f x - c‖ₑ ^ p.toReal) := by
  refine isLocallyFiniteMeasure_withDensity_eNorm_rpow hp0 hp fun x => ?_
  obtain ⟨s, hs, hfs⟩ := hf x
  obtain ⟨t, ht, htμ⟩ := μ.finiteAt_nhds x
  refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
  have : IsFiniteMeasure (μ.restrict (s ∩ t)) :=
    isFiniteMeasure_restrict.2 ((measure_mono inter_subset_right).trans_lt htμ).ne
  exact (hfs.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).sub (memLp_const c)

end MeasureTheory

end
