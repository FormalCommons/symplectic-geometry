/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
import TauCeti.Geometry.Diffeomorphism.Open
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily

/-!
# The weak Whitney topology on diffeomorphisms: openness and smooth families

This file adds to Tau Ceti's `TauCeti/Geometry/Diffeomorphism/Topology.lean`, which puts the weak
Whitney topology `Diffeomorph.weakWhitneyTopology` on diffeomorphisms and proves that the
forgetful map to `C^n` maps is an embedding (`Diffeomorph.isEmbedding_toContMDiffMap`).

## Main results

`Diffeomorph.isOpenEmbedding_toContMDiffMap`: let `1 ≤ n`, `M` a compact boundaryless manifold
modelled on a finite-dimensional real space and `N` a Hausdorff manifold. Then the
diffeomorphisms, with `Diffeomorph.weakWhitneyTopology`, are an open subspace of
`C^n⟮I, M; J, N⟯`. The openness of their image is Tau Ceti's
`Diffeomorph.isOpen_range_toContMDiffMap`.

`ContMDiffOn.continuousOn_diffeomorphWeakWhitney`: a family of diffeomorphisms that is jointly
`C^n` over an open set of parameters is continuous there for the weak Whitney topology. It is
`ContMDiffOn.continuousOn_manifoldWeakWhitney` read through the embedding
`Diffeomorph.isEmbedding_toContMDiffMap`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Graduate Texts in Mathematics 33,
  Springer, 1976, Chapter 2, §1 (the weak topology, and the openness of diffeomorphisms of a
  compact manifold).
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N]
  {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N]

/-- Let `1 ≤ n`, `M` a compact boundaryless manifold modelled on a finite-dimensional real space
and `N` a Hausdorff manifold. The forgetful map from the `C^n` diffeomorphisms `M ≃ₘ^n⟮I, J⟯ N`,
with the weak Whitney topology, to `C^n⟮I, M; J, N⟯` is an open embedding. -/
theorem isOpenEmbedding_toContMDiffMap (hn : 1 ≤ n) :
    IsOpenEmbedding (toContMDiffMap : (M ≃ₘ^n⟮I, J⟯ N) → C^n⟮I, M; J, N⟯) :=
  ⟨isEmbedding_toContMDiffMap, isOpen_range_toContMDiffMap hn⟩

end Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [CompactSpace M] [IsManifold I n M] [IsManifold J n N] [IsManifold I' n P]

/-- A family of diffeomorphisms whose uncurried map `(p, x) ↦ f p x` is `C^n` on `s ×ˢ univ`, for
an open set `s` of the parameter manifold, is continuous on `s` for the weak Whitney topology. -/
theorem ContMDiffOn.continuousOn_diffeomorphWeakWhitney {f : P → M ≃ₘ^n⟮I, J⟯ N}
    {s : Set P} (hs : IsOpen s)
    (hf : ContMDiffOn (I'.prod I) J n (fun z : P × M ↦ f z.1 z.2) (s ×ˢ univ)) :
    ContinuousOn f s :=
  Diffeomorph.isEmbedding_toContMDiffMap.continuousOn_iff.2
    (ContMDiffOn.continuousOn_manifoldWeakWhitney (f := fun p ↦ (f p).toContMDiffMap) hs hf)

end
