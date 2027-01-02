/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.ModelWithCorners.Boundaryless

/-!
# Smooth embeddings of zero-dimensional manifolds into manifolds

A topological embedding `f : M → N` of a charted space `M` modelled on a zero-dimensional space
into a boundaryless manifold `N` with a finite-dimensional model is a smooth embedding, for every
positive order of differentiability: `M` is discrete, so `f` is smooth, and its differential has
the zero space as domain, so it is injective.

This is the version for a manifold `N` of Tau Ceti's
`Topology.IsEmbedding.isSmoothEmbedding_of_subsingleton`, whose target is a normed space; the
proof follows that one.

## Main results

* `Topology.IsEmbedding.isSmoothEmbedding_of_subsingleton_of_boundaryless`: a topological
  embedding of a zero-dimensional charted space into a boundaryless manifold is a smooth
  embedding.
-/

public section

open Set Manifold

variable {𝕜 E E' H G M N : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Subsingleton E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞} [IsManifold J n N] {f : M → N}

/-- A topological embedding `f : M → N` of a charted space modelled on a zero-dimensional space
(any model with corners, no manifold assumption) into a boundaryless manifold with a
finite-dimensional model is a `C^n` smooth embedding, for every `n ≥ 1`. -/
theorem Topology.IsEmbedding.isSmoothEmbedding_of_subsingleton_of_boundaryless
    (hf : IsEmbedding f) (hn : 1 ≤ n) : IsSmoothEmbedding I J n f := by
  let : DiscreteTopology M := I.discreteTopology M
  have : IsManifold I n M := isManifold_of_contDiffOn I n M
    fun _ _ _ _ ↦ contDiff_of_subsingleton.contDiffOn
  refine ⟨(contMDiff_of_discreteTopology (f := f)).isImmersion_of_injective_mfderiv hn
    fun x ↦ ?_, hf⟩
  -- `TangentSpace I x` is a type synonym for `E`; its subsingleton instance is not inferred.
  let : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
  exact Function.injective_of_subsingleton _

end
