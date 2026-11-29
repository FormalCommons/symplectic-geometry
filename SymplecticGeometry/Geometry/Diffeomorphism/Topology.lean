/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.Chart.Injective
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.LocalDiffeomorph
import SymplecticGeometry.Topology.Connected.LocallyConnected

/-!
# Diffeomorphisms are open among `C^n` maps of a compact manifold

This file adds to Tau Ceti's `TauCeti/Geometry/Diffeomorphism/Topology.lean`, which puts the weak
Whitney topology `Diffeomorph.weakWhitneyTopology` on diffeomorphisms and proves that the
forgetful map to `C^n` maps is an embedding (`Diffeomorph.isEmbedding_toContMDiffMap`).

## Main results

`Diffeomorph.isOpen_range_toContMDiffMap`: let `1 ≤ n`, `M` a compact boundaryless manifold
modelled on a finite-dimensional real space and `N` a Hausdorff manifold. Then the `C^n` maps
`M → N` that come from diffeomorphisms form an open subset of `C^n⟮I, M; J, N⟯` for the weak
Whitney topology. Equivalently (`Diffeomorph.isOpenEmbedding_toContMDiffMap`), the
diffeomorphisms, with `Diffeomorph.weakWhitneyTopology`, are an open subspace of
`C^n⟮I, M; J, N⟯`.

The proof: a map `f` near a diffeomorphism `Φ` is a local diffeomorphism
(`ContMDiffMap.isOpen_setOfPred_isLocalDiffeomorph`) and is injective
(`ContMDiffMap.eventually_injective`), so its image is open, and compact hence closed.
Evaluation is jointly continuous (Tau Ceti's `ContMDiffMap.continuous_eval_manifoldWeakWhitney`),
the connected components of the manifold `N` are open, and `M` is compact; so, for `f` near
enough to `Φ`, each `f x` lies in the component of `Φ x`
(`ContinuousEval.eventually_forall_mem_connectedComponent`). The clopen image of `f` then meets,
and so contains, every component of `N`. Mathlib's `IsLocalDiffeomorph.diffeomorphOfBijective`
turns the bijective local diffeomorphism `f` into a diffeomorphism.

`ContMDiffOn.continuousOn_diffeomorphWeakWhitney`: a family of diffeomorphisms that is jointly
`C^n` over an open set of parameters is continuous there for the weak Whitney topology. It is
Tau Ceti's `ContMDiff.continuous_diffeomorphWeakWhitney` read on that open set, seen as a manifold.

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
and `N` a Hausdorff manifold. The `C^n` maps `M → N` that are `C^n` diffeomorphisms form an open
subset of `C^n⟮I, M; J, N⟯` for the weak Whitney topology: a `C^n` map close enough to a
diffeomorphism in the weak Whitney `C^n` topology is a diffeomorphism. -/
theorem isOpen_range_toContMDiffMap (hn : 1 ≤ n) :
    IsOpen (range (toContMDiffMap : (M ≃ₘ^n⟮I, J⟯ N) → C^n⟮I, M; J, N⟯)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨Φ, rfl⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have : LocallyConnectedSpace N := Φ.toHomeomorph.symm.locallyConnectedSpace
  -- Near `Φ`, every map sends each `x` into the connected component of `Φ x`.
  have hcomp : ∀ᶠ f : C^n⟮I, M; J, N⟯ in 𝓝 Φ.toContMDiffMap,
      ∀ x, f x ∈ connectedComponent (Φ x) := by
    simpa only [coe_toContMDiffMap] using
      ContinuousEval.eventually_forall_mem_connectedComponent Φ.toContMDiffMap
  have hΦinj : Function.Injective Φ.toContMDiffMap := by
    rw [coe_toContMDiffMap]
    exact Function.LeftInverse.injective Φ.symm_apply_apply
  have hΦinj' (x : M) : Function.Injective (mfderiv I J Φ.toContMDiffMap x) := by
    rw [coe_toContMDiffMap]
    exact (Φ.isInvertible_mfderiv hn0).injective
  filter_upwards [(ContMDiffMap.isOpen_setOfPred_isLocalDiffeomorph hn).mem_nhds
      (by simpa only [mem_ofPred_eq, coe_toContMDiffMap] using Φ.isLocalDiffeomorph),
    ContMDiffMap.eventually_injective hn hΦinj hΦinj', hcomp] with f hloc hinj hcomp
  -- The image of `f` is open and closed, and meets every connected component of `N`.
  have hclopen : IsClopen (range f) :=
    ⟨(isCompact_range f.contMDiff.continuous).isClosed, hloc.isOpen_range⟩
  have hsurj : Function.Surjective f := fun y ↦ by
    have h := hclopen.connectedComponent_subset (mem_range_self (Φ.symm y))
    rw [← connectedComponent_eq (hcomp (Φ.symm y)), apply_symm_apply] at h
    exact h mem_connectedComponent
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, ContMDiffMap.ext fun x ↦ by
    rw [coe_toContMDiffMap, IsLocalDiffeomorph.coe_diffeomorphOfBijective]⟩

/-- Let `1 ≤ n`, `M` a compact boundaryless manifold modelled on a finite-dimensional real space
and `N` a Hausdorff manifold. The forgetful map from the `C^n` diffeomorphisms `M ≃ₘ^n⟮I, J⟯ N`,
with the weak Whitney topology, to `C^n⟮I, M; J, N⟯` is an open embedding. -/
theorem isOpenEmbedding_toContMDiffMap (hn : 1 ≤ n) :
    IsOpenEmbedding (toContMDiffMap : (M ≃ₘ^n⟮I, J⟯ N) → C^n⟮I, M; J, N⟯) :=
  ⟨isEmbedding_toContMDiffMap, isOpen_range_toContMDiffMap hn⟩

end Diffeomorph

namespace Diffeomorph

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
an open set `s` of the parameter manifold, is continuous on `s` for the weak Whitney topology. This
is Tau Ceti's `ContMDiff.continuous_diffeomorphWeakWhitney` on an open set. -/
theorem _root_.ContMDiffOn.continuousOn_diffeomorphWeakWhitney {f : P → M ≃ₘ^n⟮I, J⟯ N}
    {s : Set P} (hs : IsOpen s)
    (hf : ContMDiffOn (I'.prod I) J n (fun z : P × M ↦ f z.1 z.2) (s ×ˢ univ)) :
    ContinuousOn f s := by
  obtain ⟨s, rfl⟩ : ∃ s' : TopologicalSpace.Opens P, (s' : Set P) = s := ⟨⟨s, hs⟩, rfl⟩
  have h : ContMDiff (I'.prod I) J n (fun z : s × M ↦ f z.1 z.2) :=
    hf.comp_contMDiff (contMDiff_subtypeVal.prodMap contMDiff_id) fun z ↦ ⟨z.1.property, trivial⟩
  have h' : Continuous fun p : s ↦ f p := h.continuous_diffeomorphWeakWhitney
  exact continuousOn_iff_continuous_domRestrict.2 h'

end Diffeomorph

end
