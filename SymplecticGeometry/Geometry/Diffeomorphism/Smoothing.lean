/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.ComplexStructure
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Diffeomorphism.Orientation
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.Chart.Injective
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.LocalDiffeomorph

/-!
# Smoothing families of diffeomorphisms

This file is about continuous families of diffeomorphisms of a compact manifold, for the weak
Whitney topology `Diffeomorph.weakWhitneyTopology` of Tau Ceti.

## Diffeomorphisms are open among `C^n` maps of a compact manifold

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
enough to `Φ`, each `f x` lies in the component of `Φ x`. The clopen image of `f` then meets,
and so contains, every component of `N`. Mathlib's `IsLocalDiffeomorph.diffeomorphOfBijective`
turns the bijective local diffeomorphism `f` into a diffeomorphism.

## Orientation-preserving diffeomorphisms of the sphere

`SymplecticGeometry.isClopen_diffPlus`: `Diff⁺(S²)`, `SymplecticGeometry.diffPlus`, is open and
closed in the diffeomorphisms of the Riemann sphere. It is the case of the sphere of
`Diffeomorph.isClopen_orientationPreservingSubgroup`.

A clopen set contains the path component of each of its points (Tau Ceti's
`IsClopen.pathComponent_subset`), so a homotopy of maps into the diffeomorphisms that starts in
`diffPlus` stays in `diffPlus` (Tau Ceti's `ContinuousMap.Homotopy.apply_mem`) and is a
homotopy of maps into `diffPlus` (`ContinuousMap.Homotopy.codRestrict`).

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Graduate Texts in Mathematics 33,
  Springer, 1976, Chapter 2, §1 (the weak topology, and the openness of diffeomorphisms of a
  compact manifold).
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney
  TauCeti.DiffeomorphWeakWhitney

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
diffeomorphism in the `C^1` sense is a diffeomorphism. -/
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
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := Φ.toContMDiffMap)
      (P := fun (f : C^n⟮I, M; J, N⟯) x ↦ f x ∈ connectedComponent (Φ x)) fun x _ ↦ by
        have hC : connectedComponent (Φ x) ∈ 𝓝 (Φ x) :=
          isOpen_connectedComponent.mem_nhds mem_connectedComponent
        have hev : ∀ᶠ p : C^n⟮I, M; J, N⟯ × M in 𝓝 (Φ.toContMDiffMap, x),
            p.1 p.2 ∈ connectedComponent (Φ x) :=
          ContMDiffMap.continuous_eval_manifoldWeakWhitney.continuousAt.eventually_mem
            (by simpa only [coe_toContMDiffMap] using hC)
        have hΦ : ∀ᶠ p : C^n⟮I, M; J, N⟯ × M in 𝓝 (Φ.toContMDiffMap, x),
            Φ p.2 ∈ connectedComponent (Φ x) :=
          (Φ.continuous.comp continuous_snd).continuousAt.eventually_mem hC
        filter_upwards [hev, hΦ] with p hp hΦp
        rwa [connectedComponent_eq hΦp] at hp
    filter_upwards [h] with f hf x using hf x (mem_univ x)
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

namespace SymplecticGeometry

/-- `Diff⁺(S²)` is open and closed in the smooth diffeomorphisms of the Riemann sphere, for the
weak Whitney topology. -/
theorem isClopen_diffPlus :
    IsClopen (diffPlus : Set (TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞)) := by
  rw [diffPlus_def]
  exact Diffeomorph.isClopen_orientationPreservingSubgroup _ _

end SymplecticGeometry

end
