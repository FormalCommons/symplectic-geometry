/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum

/-!
# Smooth embeddings of a disjoint union

For manifolds `M` and `M'` modelled on the same `I`, the inclusions of `M` and `M'` into `M ⊕ M'`
are local diffeomorphisms (Tau Ceti's `TauCeti.isLocalDiffeomorph_sumInl` and
`TauCeti.isLocalDiffeomorph_sumInr`), and precomposing with a local diffeomorphism neither
creates nor destroys immersions at a point (Tau Ceti's
`TauCeti.isImmersionAt_comp_isLocalDiffeomorphAt_iff`). Hence two immersions `f : M → N` and
`g : M' → N` glue to an immersion `Sum.elim f g`, when the model of `N` is finite-dimensional, and
two smooth embeddings with disjoint closed images glue to a smooth embedding.

## Main results

* `Manifold.IsImmersion.sumElim`: two immersions into a manifold with a finite-dimensional model
  glue to an immersion of the disjoint union.
* `Manifold.IsSmoothEmbedding.sumElim`: two smooth embeddings with disjoint closed images glue to
  a smooth embedding of the disjoint union.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218
  (2013), Chapter 4 (immersions and embeddings).
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E'] {H H' : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H M'] [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω} [IsManifold I n M]
  [IsManifold I n M'] {f : M → N} {g : M' → N}

/-- **Two immersions glue to an immersion of the disjoint union**, when the model of the target
is finite-dimensional. -/
theorem IsImmersion.sumElim (hf : IsImmersion I J n f) (hg : IsImmersion I J n g) :
    IsImmersion I J n (Sum.elim f g) := by
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.2 ?_
  rintro (x | x)
  · exact (TauCeti.isImmersionAt_comp_isLocalDiffeomorphAt_iff
      (TauCeti.isLocalDiffeomorph_sumInl (M' := M') x)).1 (hf.isImmersionAt x)
  · exact (TauCeti.isImmersionAt_comp_isLocalDiffeomorphAt_iff
      (TauCeti.isLocalDiffeomorph_sumInr (M := M) x)).1 (hg.isImmersionAt x)

/-- **Two smooth embeddings with disjoint closed images glue to a smooth embedding** of the
disjoint union, when the model of the target is finite-dimensional. -/
theorem IsSmoothEmbedding.sumElim (hf : IsSmoothEmbedding I J n f)
    (hg : IsSmoothEmbedding I J n g) (hfc : IsClosed (range f)) (hgc : IsClosed (range g))
    (hfg : Disjoint (range f) (range g)) :
    IsSmoothEmbedding I J n (Sum.elim f g) :=
  ⟨hf.isImmersion.sumElim hg.isImmersion,
    ((⟨hf.isEmbedding, hfc⟩ : IsClosedEmbedding f).sumElim
      (⟨hg.isEmbedding, hgc⟩ : IsClosedEmbedding g)
      (hf.isEmbedding.injective.sumElim hg.isEmbedding.injective fun a b h ↦
        hfg.ne_of_mem (mem_range_self a) (mem_range_self b) h)).isEmbedding⟩

end Manifold

end
