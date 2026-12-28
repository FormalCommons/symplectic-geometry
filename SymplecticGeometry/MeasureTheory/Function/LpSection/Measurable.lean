/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Basic

/-!
# Measurable sections: absolutely continuous measures and continuity on a measurable set

Two facts about Tau Ceti's a.e.-strongly measurable sections of a vector bundle
(`TauCeti.AEStronglyMeasurableSection`):

* `TauCeti.AEStronglyMeasurableSection.mono_ac`: a section measurable for `μ` is measurable for
  every measure `ν ≪ μ`, as for functions (`MeasureTheory.AEStronglyMeasurable.mono_ac`);
* `TauCeti.AEStronglyMeasurableSection.of_continuousOn`: a section continuous on a measurable
  set `U`, as a map into the total space, is measurable for every measure restricted to `U`.
  Its proof is that of Tau Ceti's `TauCeti.AEStronglyMeasurableSection.of_continuous`, on the
  base sets of the charts intersected with `U`.
-/

public section

open Bundle MeasureTheory Set

namespace TauCeti

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] {μ ν : Measure B} {s : ∀ x, E x}

/-- A section that is a.e.-strongly measurable for `μ` is so for every measure `ν ≪ μ`. -/
theorem AEStronglyMeasurableSection.mono_ac (hs : AEStronglyMeasurableSection 𝕜 F μ s)
    (h : ν ≪ μ) : AEStronglyMeasurableSection 𝕜 F ν s :=
  .mk fun e _ ↦ (hs.aestronglyMeasurable_continuousLinearMapAt e).mono_ac (h.restrict _)

/-- A section that is continuous on a measurable set `U`, as a map into the total space, is
a.e.-strongly measurable for every measure restricted to `U`. -/
theorem AEStronglyMeasurableSection.of_continuousOn [OpensMeasurableSpace B]
    [SecondCountableTopologyEither B F] {U : Set B} (hU : MeasurableSet U)
    (hs : ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x)) U) :
    AEStronglyMeasurableSection 𝕜 F (μ.restrict U) s :=
  .of_coord fun e _ ↦ by
    rw [Measure.restrict_restrict e.open_baseSet.measurableSet]
    exact (continuous_snd.comp_continuousOn (e.continuousOn.comp (hs.mono inter_subset_right)
      fun _ hx ↦ e.mem_source.2 hx.1)).aestronglyMeasurable
        (e.open_baseSet.measurableSet.inter hU)

end TauCeti
