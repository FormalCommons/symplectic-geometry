/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Basic
import Mathlib.Geometry.Manifold.Metrizable
import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Compact

/-!
# Compactness of the spaces of broken trajectories of a negative gradient flow

Let `M` be a compact boundaryless manifold, `g` any smooth Riemannian metric on `M` and `f` a `C²`
function with finitely many critical points (for instance a Morse function,
`TauCeti.IsMorse.finite_criticalPoints`). On countably many levels, none of which is a critical
value of `f`, limits of broken trajectories of the negative gradient flow
`SymplecticGeometry.negGradientFlow g hf` are broken: the records of broken trajectories
(`Flow.brokenTrajectoryRecords`) form a closed, hence compact, subset of the space of all records,
and the spaces of broken trajectories (`Flow.brokenTrajectorySpace`) are compact; for the space of
broken trajectories from `x` to `y`, only the levels strictly between `f y` and `f x` need to
avoid the critical values. So the composition
maps `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp` are closed embeddings, and the
boundary of each space of broken trajectories, a finite union of their images, is closed.
This is the case of the negative gradient flow of
`SymplecticGeometry/Dynamics/Flow/BrokenTrajectory/Compact.lean`, which holds for any flow on a
compact metrizable space with a continuous strict Lyapunov function and finitely many rest points;
`M` is metrizable by `Manifold.metrizableSpace`.

No Morse–Smale condition and no condition on the metric near the critical points is assumed.
The statements are those of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectoryRecords`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectorySpace`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCompact_morseBrokenTrajectorySpace` and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.compactSpace_morseBrokenTrajectorySpace`
(`TauCeti/Geometry/Manifold/Morse/Gluing/Compactification.lean` and
`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Boundary/Basic.lean`) for the flow of an adapted
Morse–Smale pseudo-gradient, which Tau Ceti deduces from the density of the unbroken
trajectories. That the boundary is closed is stated in Tau Ceti by
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectorySpaceBoundary`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Boundary/Basic.lean`), for a different boundary;
its proof is adapted in `Flow.isClosed_brokenTrajectorySpaceBoundary`.

## Main results

* `SymplecticGeometry.isClosed_brokenTrajectoryRecords_negGradientFlow`,
  `SymplecticGeometry.isCompact_brokenTrajectoryRecords_negGradientFlow`: the records of broken
  trajectories form a closed, hence compact, set.
* `SymplecticGeometry.isClosed_brokenTrajectorySpace_negGradientFlow`,
  `SymplecticGeometry.isCompact_brokenTrajectorySpace_negGradientFlow` and
  `SymplecticGeometry.compactSpace_brokenTrajectorySpace_negGradientFlow`: the spaces of broken
  trajectories are closed and compact.
* `SymplecticGeometry.isClosedEmbedding_negGradientBrokenTrajectorySpaceComp`: the composition maps
  are closed embeddings.
* `SymplecticGeometry.isClosed_brokenTrajectorySpaceBoundary_negGradientFlow`: the boundary of a
  space of broken trajectories is closed.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 and §3 (compactness of the spaces of broken
  trajectories).
-/

public section

open Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} {ι : Type*} [Countable ι]

/-- **Limits of broken trajectories of the negative gradient flow are broken.** Let `f` have
finitely many critical points (for instance, a Morse function on the compact manifold `M`), and
`g` be any metric. On countably many levels `c i`, none of which is a critical value of `f`, the
records of broken trajectories of the negative gradient flow from `p` to `r` form a closed set.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectoryRecords`
proves this for an adapted Morse–Smale pseudo-gradient of a Morse function; here neither
adaptedness nor the Morse–Smale condition is assumed. -/
theorem isClosed_brokenTrajectoryRecords_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite) {p r : M} {c : ι → ℝ}
    (hcrit : ∀ i, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, c i ≠ f y) :
    IsClosed ((negGradientFlow g hf).brokenTrajectoryRecords f p r c) :=
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  Flow.isClosed_brokenTrajectoryRecords (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (hfin.subset (setOf_forall_negGradientFlow_eq_self g hf).subset)
    fun i y hy ↦ hcrit i y ((forall_negGradientFlow_eq_self_iff g hf).1 hy)

/-- **The records of broken trajectories of the negative gradient flow form a compact set**, under
the hypotheses of `SymplecticGeometry.isClosed_brokenTrajectoryRecords_negGradientFlow`. -/
theorem isCompact_brokenTrajectoryRecords_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite) {p r : M} {c : ι → ℝ}
    (hcrit : ∀ i, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, c i ≠ f y) :
    IsCompact ((negGradientFlow g hf).brokenTrajectoryRecords f p r c) :=
  (isClosed_brokenTrajectoryRecords_negGradientFlow g hf hfin hcrit).isCompact

variable (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite)
  {c : ι → ℝ}
include hfin

/-- **The spaces of broken trajectories of the negative gradient flow are closed** in the space
of all records on their levels, when `f` has finitely many critical points and none of the
countably many levels of `c` strictly between `f y` and `f x` is a critical value, for any
metric. -/
theorem isClosed_brokenTrajectorySpace_negGradientFlow (x y : M)
    (hc : ∀ i : c ⁻¹' Ioo (f y) (f x), ∀ z : criticalPoints 𝓘(ℝ, E) f, c i ≠ f z) :
    IsClosed ((negGradientFlow g hf).brokenTrajectorySpace f c x y) :=
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  Flow.isClosed_brokenTrajectorySpace (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (hfin.subset (setOf_forall_negGradientFlow_eq_self g hf).subset) x y
    fun i z hz ↦ hc i ⟨z, (forall_negGradientFlow_eq_self_iff g hf).1 hz⟩

/-- **The spaces of broken trajectories of the negative gradient flow are compact**, when `f` has
finitely many critical points and none of the countably many levels of `c` strictly between
`f y` and `f x` is a critical value, for any metric.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCompact_morseBrokenTrajectorySpace`
proves this for an adapted Morse–Smale pseudo-gradient of a Morse function; here neither
adaptedness nor the Morse–Smale condition is assumed. -/
theorem isCompact_brokenTrajectorySpace_negGradientFlow (x y : M)
    (hc : ∀ i : c ⁻¹' Ioo (f y) (f x), ∀ z : criticalPoints 𝓘(ℝ, E) f, c i ≠ f z) :
    IsCompact ((negGradientFlow g hf).brokenTrajectorySpace f c x y) :=
  (isClosed_brokenTrajectorySpace_negGradientFlow g hf hfin x y hc).isCompact

/-- **The spaces of broken trajectories of the negative gradient flow are compact spaces**, when
`f` has finitely many critical points and none of the countably many levels of `c` strictly
between `f y` and `f x` is a critical value, for any metric. -/
theorem compactSpace_brokenTrajectorySpace_negGradientFlow (x y : M)
    (hc : ∀ i : c ⁻¹' Ioo (f y) (f x), ∀ z : criticalPoints 𝓘(ℝ, E) f, c i ≠ f z) :
    CompactSpace ((negGradientFlow g hf).brokenTrajectorySpace f c x y) :=
  isCompact_iff_compactSpace.1 (isCompact_brokenTrajectorySpace_negGradientFlow g hf hfin x y hc)

variable (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
include hc

/-- **The composition maps of the negative gradient flow are closed embeddings**, when `f` has
finitely many critical points and none of the countably many levels of `c` is a critical value,
for any metric.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.isEmbedding_morseBrokenTrajectorySpaceComp` proves
that the composition maps of an adapted pseudo-gradient are embeddings, without compactness. -/
theorem isClosedEmbedding_negGradientBrokenTrajectorySpaceComp
    (x z y : criticalPoints 𝓘(ℝ, E) f) :
    Topology.IsClosedEmbedding (negGradientBrokenTrajectorySpaceComp g hf hc x z y) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  rw [negGradientBrokenTrajectorySpaceComp_def]
  exact Flow.isClosedEmbedding_brokenTrajectorySpaceConcat (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (hfin.subset (setOf_forall_negGradientFlow_eq_self g hf).subset)
    (fun i y hy ↦ hc i ⟨y, (forall_negGradientFlow_eq_self_iff g hf).1 hy⟩) _ _ _

/-- **The boundary of a space of broken trajectories of the negative gradient flow is closed**,
when `f` has finitely many critical points and none of the countably many levels of `c` is a
critical value, for any metric.

Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isClosed_morseBrokenTrajectorySpaceBoundary` proves
this, for its boundary, for an adapted Morse–Smale pseudo-gradient of a Morse function, on levels
dense between the critical values; here none of these is assumed. -/
theorem isClosed_brokenTrajectorySpaceBoundary_negGradientFlow (x y : M) :
    IsClosed ((negGradientFlow g hf).brokenTrajectorySpaceBoundary f c x y) :=
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  Flow.isClosed_brokenTrajectorySpaceBoundary (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (hfin.subset (setOf_forall_negGradientFlow_eq_self g hf).subset)
    (fun i y hy ↦ hc i ⟨y, (forall_negGradientFlow_eq_self_iff g hf).1 hy⟩) x y

end SymplecticGeometry

end
