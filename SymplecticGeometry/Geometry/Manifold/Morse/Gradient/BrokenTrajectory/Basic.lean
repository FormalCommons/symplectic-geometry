/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory
public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov

/-!
# Records of broken trajectories of a negative gradient flow

Let `M` be a compact boundaryless manifold, `g` a smooth Riemannian metric on `M` and `f` a `C²`
function. The function `f` is a continuous strict Lyapunov function of the negative gradient flow
`SymplecticGeometry.negGradientFlow g hf` (`SymplecticGeometry.strictAnti_negGradientFlow`), and the
rest points of that flow are the critical points of `f`
(`SymplecticGeometry.forall_negGradientFlow_eq_self_iff`). So the records of trajectories and of
broken trajectories `Flow.trajectoryRecords` and `Flow.brokenTrajectoryRecords` of that flow on
levels `c : ι → ℝ` have the properties proved in `SymplecticGeometry.Dynamics.Flow.BrokenTrajectory`
for any such flow: `f` decreases strictly along the chain of a broken trajectory, and the points
and levels of a record from `p` to `r` lie in `Ioo (f r) (f p)`. This file states in terms of
critical points the facts that involve the rest points of the flow, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryRecords` does for the flow of an adapted
pseudo-gradient (`TauCeti/Geometry/Manifold/Morse/Stable/Compactification.lean`). No Morse
charts, adaptedness or transversality are assumed.

## Main declarations

* `SymplecticGeometry.mem_criticalPoints_of_mem_brokenTrajectoryRecords_negGradientFlow`: the end
  of a broken trajectory is a critical point.
* `SymplecticGeometry.trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords`:
  trajectories between distinct critical points are broken trajectories with one component.
* `SymplecticGeometry.brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords`: without a
  critical value strictly between `f r` and `f p`, broken trajectories from `p` to `r` are
  unbroken.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} {ι : Type*} {p r : M} {c : ι → ℝ}

/-- **The end of a broken trajectory of the negative gradient flow is a critical point** of `f`,
whatever the levels of the record. -/
theorem mem_criticalPoints_of_mem_brokenTrajectoryRecords_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {w : ι → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectoryRecords f p r c) :
    r ∈ criticalPoints 𝓘(ℝ, E) f :=
  (forall_negGradientFlow_eq_self_iff g hf).1 (Flow.apply_eq_of_mem_brokenTrajectoryRecords hw)

/-- **Trajectories of the negative gradient flow are broken trajectories with one component**,
between distinct critical points `p` and `r` of `f`. -/
theorem trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (hr : r ∈ criticalPoints 𝓘(ℝ, E) f) (hpr : p ≠ r) (c : ι → ℝ) :
    (negGradientFlow g hf).trajectoryRecords f p r c ⊆
      (negGradientFlow g hf).brokenTrajectoryRecords f p r c :=
  Flow.trajectoryRecords_subset_brokenTrajectoryRecords (negGradientFlow_eq_self g hf hp)
    (negGradientFlow_eq_self g hf hr) hpr c

/-- **Without an intermediate critical value, broken trajectories of the negative gradient flow
are unbroken.** If `p ≠ r` are critical points of `f` and no critical point of `f` takes a value
strictly between `f r` and `f p`, the records of broken trajectories from `p` to `r` are those of
the trajectories from `p` to `r`. -/
theorem brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (hr : r ∈ criticalPoints 𝓘(ℝ, E) f) (hpr : p ≠ r)
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∉ Ioo (f r) (f p)) (c : ι → ℝ) :
    (negGradientFlow g hf).brokenTrajectoryRecords f p r c =
      (negGradientFlow g hf).trajectoryRecords f p r c :=
  Flow.brokenTrajectoryRecords_eq_trajectoryRecords_of_forall_notMem
    (hf.continuous (n := 2)) (antitone_negGradientFlow g hf)
    (fun _ ↦ Flow.apply_eq_of_forall_apply_eq_of_strictAnti fun _ ↦
      strictAnti_negGradientFlow g hf)
    (negGradientFlow_eq_self g hf hp) (negGradientFlow_eq_self g hf hr) hpr
    (fun y hy ↦ hcrit y ((forall_negGradientFlow_eq_self_iff g hf).1 hy)) c

end SymplecticGeometry

end
