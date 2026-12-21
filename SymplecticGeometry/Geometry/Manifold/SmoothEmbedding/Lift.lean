/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Maps into a smoothly embedded manifold

Let `φ : N → P` be a `C^n` smooth embedding. Tau Ceti shows that a map `f : M → N` is `C^n`, or
differentiable at a point, exactly when `φ ∘ f` is
(`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`,
`Manifold.IsSmoothEmbedding.mdifferentiableAt_iff_comp`). This file adds the embedding
counterpart, `Manifold.IsSmoothEmbedding.of_comp`: between boundaryless manifolds, with `N`
modelled on a finite-dimensional space and `1 ≤ n`, if `φ ∘ f` is a smooth embedding then so is
`f`. It is an immersion by Tau Ceti's `Manifold.IsSmoothEmbedding.isImmersion_of_isImmersion_comp`,
and a topological embedding by Mathlib's `Topology.IsEmbedding.of_comp_iff`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 1.
-/

public section

open Set
open scoped Manifold ContDiff

namespace Manifold.IsSmoothEmbedding

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' E'' H G G' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [FiniteDimensional 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} {K : ModelWithCorners 𝕜 E'' G'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace P] [ChartedSpace G' P]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N] {f : M → N} {φ : N → P}

/-- Between manifolds without boundary, the middle one with a finite-dimensional model, a map
whose composite with a `C^n` smooth embedding, `1 ≤ n`, is a `C^n` smooth embedding is itself a
`C^n` smooth embedding. -/
theorem of_comp (hφ : IsSmoothEmbedding J K n φ) (hn : 1 ≤ n)
    (h : IsSmoothEmbedding I K n (φ ∘ f)) : IsSmoothEmbedding I J n f :=
  ⟨hφ.isImmersion_of_isImmersion_comp hn h.isImmersion,
    hφ.isEmbedding.of_comp_iff.1 h.isEmbedding⟩

end RCLike

end Manifold.IsSmoothEmbedding

end
