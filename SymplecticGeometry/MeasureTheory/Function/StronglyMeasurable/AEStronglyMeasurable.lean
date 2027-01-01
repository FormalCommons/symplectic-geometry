/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Almost everywhere strong measurability is a local property

On a Lindelöf space, in particular on a second-countable one, a function that is almost everywhere
strongly measurable on a neighbourhood of every point is almost everywhere strongly measurable
(`MeasureTheory.aestronglyMeasurable_of_forall_nhds`). Countably many of these neighbourhoods
cover the space, and Mathlib's `MeasureTheory.AEStronglyMeasurable.iUnion` glues the function
over them. Mathlib's `MeasureTheory.LocallyIntegrable.aestronglyMeasurable` is the same argument
for a locally integrable function.
-/

public section

open Set Topology

namespace MeasureTheory

/-- **A.e. strong measurability is local.** On a Lindelöf space, a function that is almost
everywhere strongly measurable for the restriction of `μ` to a neighbourhood of each point is
almost everywhere strongly measurable for `μ`. -/
theorem aestronglyMeasurable_of_forall_nhds {X β : Type*} [TopologicalSpace X] [LindelofSpace X]
    [MeasurableSpace X] [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    {μ : Measure X} {f : X → β} (hf : ∀ x, ∃ s ∈ 𝓝 x, AEStronglyMeasurable f (μ.restrict s)) :
    AEStronglyMeasurable f μ := by
  choose s hs hfs using hf
  obtain ⟨T, hTc, hT⟩ := countable_cover_nhds hs
  have : Countable T := hTc.to_subtype
  rw [← Measure.restrict_univ (μ := μ), ← hT, biUnion_eq_iUnion]
  exact AEStronglyMeasurable.iUnion fun x => hfs x

end MeasureTheory

end
