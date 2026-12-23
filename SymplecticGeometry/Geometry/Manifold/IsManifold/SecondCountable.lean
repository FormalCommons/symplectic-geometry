/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Topology.Bases

/-!
# Second countability of manifolds

A σ-compact space with charts in `H`, for a model with corners `I : ModelWithCorners 𝕜 E H` on a
second countable space `E`, is second countable
(`ModelWithCorners.secondCountableTopology_of_sigmaCompact`). It combines Mathlib's
`ModelWithCorners.secondCountableTopology` and `ChartedSpace.secondCountable_of_sigmaCompact`.
It is not an instance, since `SecondCountableTopology M` does not determine `I`.

In a space with charts in a second countable `H`, a Lindelöf set `s`, such as the image of a
second countable space under a continuous map, has inside each open neighbourhood `O` a second
countable open neighbourhood
(`IsLindelof.exists_opens_secondCountableTopology_of_chartedSpace`): chart domains are second
countable open sets, so the general `IsLindelof.exists_opens_secondCountableTopology` applies.
Theorems stated for second countable manifolds then apply near `s` in any manifold.

A space `X` with an inducing map `f` into such a space, where the image of `f` has compact
closure, is second countable
(`Topology.IsInducing.secondCountableTopology_of_isCompact_closure`): the closure is compact,
hence Lindelöf, so `f` lands in one of the second countable open sets above, and `X` is second
countable as a subspace of it.
-/

public section

namespace ModelWithCorners

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [SecondCountableTopology E]

/-- A σ-compact space with charts in the model space `H` of a model with corners on a second
countable space is second countable. -/
theorem secondCountableTopology_of_sigmaCompact (I : ModelWithCorners 𝕜 E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [SigmaCompactSpace M] : SecondCountableTopology M :=
  haveI := I.secondCountableTopology
  ChartedSpace.secondCountable_of_sigmaCompact H M

end ModelWithCorners

/-- In a space with charts in a second countable `H`, a Lindelöf set `s` inside an open set `O`
has an open neighbourhood `U ⊆ O` that is second countable. -/
theorem IsLindelof.exists_opens_secondCountableTopology_of_chartedSpace {H M : Type*}
    [TopologicalSpace H] [SecondCountableTopology H] [TopologicalSpace M] [ChartedSpace H M]
    {s O : Set M} (hs : IsLindelof s) (hO : IsOpen O) (hsO : s ⊆ O) :
    ∃ U : TopologicalSpace.Opens M, s ⊆ U ∧ (U : Set M) ⊆ O ∧ SecondCountableTopology U :=
  hs.exists_opens_secondCountableTopology hO hsO fun x _ ↦
    ⟨_, (chartAt H x).open_source, mem_chart_source H x,
      (chartAt H x).secondCountableTopology_source⟩

open Set in
/-- A space with an inducing map into a space with charts in a second countable `H`, whose image
has compact closure, is second countable. -/
theorem Topology.IsInducing.secondCountableTopology_of_isCompact_closure {H M X : Type*}
    [TopologicalSpace H] [SecondCountableTopology H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace X] {f : X → M} (hf : IsInducing f) (hK : IsCompact (closure (range f))) :
    SecondCountableTopology X := by
  obtain ⟨U, hU, -, _⟩ := hK.isLindelof.exists_opens_secondCountableTopology_of_chartedSpace
    (H := H) isOpen_univ (subset_univ _)
  exact (hf.codRestrict fun x ↦ hU (subset_closure (mem_range_self x))).secondCountableTopology

end
