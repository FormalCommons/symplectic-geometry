/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Transit
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import TauCeti.Topology.Closure

/-!
# Level points and transit times of broken trajectories of a negative gradient flow

Let `M` be a compact boundaryless manifold, `g` a smooth Riemannian metric on `M` and `f` a `C²`
function. For a record `w` in the space `Flow.brokenTrajectorySpace f c x y` of broken trajectories
of the negative gradient flow `SymplecticGeometry.negGradientFlow g hf` from `x` to `y`, on levels
`c` dense in `Ioo (f y) (f x)`, the point `Flow.brokenTrajectoryLevelPoint` of the broken trajectory
on a level `b` (`SymplecticGeometry/Dynamics/Flow/BrokenTrajectory/Level.lean`) lies on the level
`b`, is `w i` on a recorded level `c i`, and is a critical point of `f` or a point on a trajectory
between two distinct critical points. This file states these facts, and those on unbroken records
and on records with a common point, in terms of critical points, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint` and its lemmas
(`TauCeti/Geometry/Manifold/Morse/Stable/LevelPath.lean`) do for the flow of an adapted
pseudo-gradient. No Morse charts, adaptedness or transversality are assumed.

When the critical points of `f` are isolated, as those of a Morse function are
(`TauCeti.IsMorse.eventually_eq_of_mem_criticalPoints`), the point on a level depends continuously
on the broken trajectory and the level together, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.continuousOn_morseLevelPoint` states for an adapted
pseudo-gradient. This is the case of the negative gradient flow of
`Flow.continuousOn_brokenTrajectoryLevelPoint`; in particular the point on a fixed level is a
continuous function on the space of broken trajectories from `x` to `y`.

The transit time `Flow.brokenTrajectoryTransitTime` from a level `a` to a level `b < a`
(`SymplecticGeometry/Dynamics/Flow/BrokenTrajectory/Transit.lean`) is Tau Ceti's exit time from
`{b ≤ f}` of the point on the level `a`, in `(0, ∞]`. When it is finite, the flow carries the point
on the level `a` in that time to the point on the level `b`, and for an unbroken trajectory it is
the difference of the crossing times of the two levels. For a critical point `q` with
`b < f q < a`, if the broken trajectory passes through no critical point with another value in
`[b, a]`, it is `∞` exactly when the broken trajectory breaks on the level `f q`. When the critical
points of `f` are isolated, it is continuous on the space of broken trajectories as a function to
`[0, ∞]`, and so is its factor `ENNReal.expNeg T` to `ℝ≥0`, which is `0` at `∞`.

A broken trajectory that passes through `q`, and through no critical point with another value in
`[b, a]`, has its point on the level `a` in the stable set of `q` and its point on the level `b`
in the unstable set of `q`, and, when the critical points of `f` are isolated, `e^{-T}` tends to
`0` as broken trajectories tend to it. A broken trajectory that passes through no critical point
with its value in `[b, a]` has a finite transit time, and the real transit times of the broken
trajectories that tend to it tend to its own.

When the critical points of `f` are isolated, the broken trajectories near a broken trajectory `w₀`
break only at critical points of `w₀`; on a level where `w₀` is not at a critical point they lie
on a trajectory between two critical points of `w₀`, which are critical points of the nearby
broken trajectory too; and they are determined by their points on a set of levels that meets each
interval between two critical points of `w₀`. These are the cases of the negative gradient flow
of `Flow.eventually_brokenTrajectoryLevelPoint_eq_imp`,
`Flow.eventually_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet` and
`Flow.eventually_eq_of_forall_brokenTrajectoryLevelPoint_eq`. Tau Ceti proves the three facts
near `w₀`, for any number of breaks, for the flow of an adapted pseudo-gradient of a Morse function
under the Morse–Smale condition: in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`IsMorseSmale.eventually_forall_mem_range_imp_mem_range_morseBrokenTrajectorySpaceComp`,
`exists_morseLevelPoint_mem_of_forall_mem_range`, `eq_of_forall_morseLevelPoint_eq` and
`IsMorseSmale.exists_isOpen_injOn_morseLevelPoint`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Face/Breaks.lean`). Without that condition,
`exists_morseLevelPoint_mem_of_forall_mem_range` and `eq_of_forall_morseLevelPoint_eq` only cover
broken trajectories that break only where `w₀` does. The negative gradient flow
here need not be adapted to Morse charts or satisfy the Morse–Smale condition.

Hence, for a critical point `q` through which `w₀` passes and levels `b < f q < a`, the
description above of the transit time from `a` to `b` and of the stable and unstable sets of `q`
holds near `w₀` as soon as no critical point of `w₀` has another value in `[b, a]`; critical
points of `f` through which `w₀` does not pass may have their values there.

Where a result needs a hypothesis on the critical points of `f`, it is that they are isolated. On
the compact manifold `M` they are then finitely many
(`TauCeti.finite_criticalPoints_of_forall_eventually_eq`), and so are the rest points of the flow
(`SymplecticGeometry.finite_setOf_forall_negGradientFlow_eq_self`), which is what the results near
a broken trajectory use.

## Main results

* `SymplecticGeometry.apply_brokenTrajectoryLevelPoint_negGradientFlow`: the point on the level
  `b` lies on that level.
* `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_apply_level`: on a recorded level
  it is the recorded point.
* `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_criticalPoints_or`: it is a
  critical point, or lies on a trajectory between two distinct critical points.
* `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_of_mem_trajectoryRecords`:
  for an unbroken record, it lies on a trajectory from `x` to `y`.
* `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_eq_of_eq`: two records with the
  same point on a trajectory from `q₁` to `q₂` agree on the levels between `f q₂` and `f q₁`.
* `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_iff_mem_trajectoryRecords`,
  `SymplecticGeometry.injOn_brokenTrajectoryLevelPoint_negGradientFlow`: on a level strictly
  between `f y` and `f x`, the point of a broken trajectory lies in `W^u(x) ∩ W^s(y)` exactly when
  it is unbroken, and it determines the unbroken trajectory. Tau Ceti's analogues for pairs of
  points on two levels are the private `mem_morseTrajectoryPairs_iff` and `injOn_fst`
  (`TauCeti/Geometry/Manifold/Morse/Boundary/SignedDifferential.lean`).
* `SymplecticGeometry.continuousOn_brokenTrajectoryLevelPoint_negGradientFlow`: for isolated
  critical points, it is continuous in the broken trajectory and the level together.
* `SymplecticGeometry.continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level`: on a fixed
  level, it is continuous on the space of broken trajectories.
* `SymplecticGeometry.continuous_brokenTrajectoryLevelPoint_negGradientFlow`: for a fixed broken
  trajectory, it is continuous in the level.
* `SymplecticGeometry.eventually_forall_brokenTrajectoryLevelPoint_negGradientFlow_mem`: near a
  broken trajectory `w₀`, the points of broken trajectories on a compact set of levels lie in any
  open set that contains those of `w₀`.
* `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime`:
  a finite transit time from the level `a` to a level `b ≤ a` carries the point on the level `a`
  to the point on the level `b`.
* `SymplecticGeometry.brokenTrajectoryTransitTime_negGradientFlow_eq_ofReal_sub_levelCrossingTime`:
  for an unbroken trajectory, the transit time is the difference of the crossing times.
* `SymplecticGeometry.brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff`: past a critical
  point `q`, the transit time is `∞` exactly when the point on the level `f q` is critical.
* `SymplecticGeometry.continuousOn_brokenTrajectoryTransitTime_negGradientFlow`,
  `SymplecticGeometry.continuousOn_expNeg_brokenTrajectoryTransitTime_negGradientFlow`: the
  transit time and its factor `e^{-T}` are continuous on the space of broken trajectories.
* `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet`,
  `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet`: a broken
  trajectory through `q` runs into `q` from the level `a` and out of `q` to the level `b`, when
  no critical point that it passes through has its value in `(f q, a]`, resp. `[b, f q)`.
* `brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_lt`, `_of_gt`
  (in the namespace `SymplecticGeometry`):
  a broken trajectory from `x` to `y` through a critical point `r`, and through no critical
  point with its value between `f r` and `f x`, resp. between `f y` and `f r`, has its point on
  a level above `f r` in `W^u(x) ∩ W^s(r)`, resp. on a level below `f r` in `W^u(r) ∩ W^s(y)`.
* `SymplecticGeometry.tendsto_expNeg_brokenTrajectoryTransitTime_negGradientFlow`: near a
  broken trajectory through `q`, and through no critical point with another value in `[b, a]`,
  the factor `e^{-T}` of the transit time past `q` tends to `0`.
* `SymplecticGeometry.brokenTrajectoryTransitTime_negGradientFlow_ne_top`,
  `SymplecticGeometry.tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow`: for a broken
  trajectory through no critical point with its value in `[b, a]`, the transit time is finite and
  its real value is continuous there.
* `levelCrossingTime_brokenTrajectoryLevelPoint_negGradientFlow_eq_toReal_transitTime`:
  for an unbroken trajectory and levels `b < a`, the time from its point on the level `a` to the
  level `b` is its real transit time.
* `SymplecticGeometry.brokenTrajectoryTransitTime_negGradientFlow_ne_top_of_mem_trajectoryRecords`:
  the transit time of an unbroken trajectory between two levels in `Ioo (f y) (f x)` is finite.
* `SymplecticGeometry.tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow_atTop`: near a
  broken trajectory through `q`, and through no critical point with another value in `[b, a]`,
  the real transit times of unbroken trajectories tend to `∞`.
* `SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`: near a
  broken trajectory, broken trajectories break only at its critical points.
* `SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem`: near a broken
  trajectory, the point on a level where it is not at a critical point lies on a trajectory between
  two of its critical points.
* `SymplecticGeometry.eventually_eq_of_forall_brokenTrajectoryLevelPoint_negGradientFlow_eq`: near
  a broken trajectory, broken trajectories are determined by their points on a level between any
  two of its critical points.
* `SymplecticGeometry.eventually_brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff`,
  `SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet`,
  `SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet`: near
  a broken trajectory through `q`, the transit time past `q` is `∞` exactly at the broken
  trajectories through `q`, which run into `q` and out of it, when no other critical point of
  the given broken trajectory has its value between the levels.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Set TauCeti Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {ι : Type*} {c : ι → ℝ} {x y : M}
  {w : c ⁻¹' Ioo (f y) (f x) → M} {b : ℝ}

/-- The point on the level `b`, between `f y` and `f x`, of a broken trajectory of the negative
gradient flow from `x` to `y` lies on the level `b`. -/
theorem apply_brokenTrajectoryLevelPoint_negGradientFlow
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) (hb : b ∈ Icc (f y) (f x)) :
    f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b) = b :=
  Flow.apply_brokenTrajectoryLevelPoint (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf) (Flow.mem_brokenTrajectorySpace.1 hw).2 hb

/-- **On a recorded level, the point of a broken trajectory of the negative gradient flow is the
recorded point**, for levels `c` dense between `f y` and `f x`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_apply_level
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (i : c ⁻¹' Ioo (f y) (f x)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (c i) = w i :=
  Flow.brokenTrajectoryLevelPoint_apply_level (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 i

/-- **The point on a level of a broken trajectory of the negative gradient flow is a critical
point, or lies on a trajectory between two distinct critical points**, on that level. Here `w`
lies in the space of broken trajectories from `x` to `y` on levels `c` dense between `f y` and
`f x`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_criticalPoints_or
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈ criticalPoints 𝓘(ℝ, E) f ∨
      ∃ q₁ ∈ criticalPoints 𝓘(ℝ, E) f, ∃ q₂ ∈ criticalPoints 𝓘(ℝ, E) f, q₁ ≠ q₂ ∧
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈
          (negGradientFlow g hf).unstableSet q₁ ∩ (negGradientFlow g hf).stableSet q₂ ∩
            f ⁻¹' {b} := by
  by_cases hmove : ∀ t, negGradientFlow g hf t ((negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b) =
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b
  · exact Or.inl ((forall_negGradientFlow_eq_self_iff g hf).1 hmove)
  obtain ⟨q₁, q₂, hq, hq₁, hq₂, -, -, h⟩ :=
    Flow.exists_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet
      (hf.continuous (n := 2)) (fun _ ↦ strictAnti_negGradientFlow g hf)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      (Flow.mem_brokenTrajectorySpace.1 hw).2 (not_forall.1 hmove)
  exact Or.inr ⟨q₁, (forall_negGradientFlow_eq_self_iff g hf).1 hq₁, q₂,
    (forall_negGradientFlow_eq_self_iff g hf).1 hq₂, hq, h⟩

/-- On the record of an unbroken trajectory of the negative gradient flow from `x` to `y`, on
levels `c` dense between `f y` and `f x`, the point on each level strictly between `f y` and `f x`
lies on a trajectory from `x` to `y`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_of_mem_trajectoryRecords
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).trajectoryRecords f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) (hb : b ∈ Ioo (f y) (f x)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈
      (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet y :=
  Flow.brokenTrajectoryLevelPoint_mem_of_mem_trajectoryRecords (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    hw hb

/-- **Broken trajectories of the negative gradient flow with the same point on a trajectory agree
along it.** Two records in the space of broken trajectories from `x` to `y`, on levels `c` dense
between `f y` and `f x`, with the same point on the level `a`, where that point lies on a
trajectory from `q₁` to `q₂`, have the same points on every level between `f q₂` and
`f q₁`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_eq_of_eq {w' : c ⁻¹' Ioo (f y) (f x) → M}
    {a : ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hw' : w' ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (heq : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a =
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' a)
    {q₁ q₂ : M}
    (hm : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈
      (negGradientFlow g hf).unstableSet q₁ ∩ (negGradientFlow g hf).stableSet q₂)
    (hb : b ∈ Ioo (f q₂) (f q₁)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b =
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' b :=
  Flow.brokenTrajectoryLevelPoint_eq_of_eq (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 (Flow.mem_brokenTrajectorySpace.1 hw').2 heq
    hm hb

/-- **The unbroken trajectories are those whose point on a level lies on the level slice.** Let
`w` be a point of the space of broken trajectories of the negative gradient flow from `x` to `y`,
on levels `c` dense between `f y` and `f x`, and `a` a level strictly between `f y` and `f x`. The
point of `w` on the level `a` lies in `W^u(x) ∩ W^s(y) ∩ f ⁻¹' {a}` exactly when `w` is the record
of a trajectory from `x` to `y`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_iff_mem_trajectoryRecords {a : ℝ}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) (ha : a ∈ Ioo (f y) (f x)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈
        (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet y ∩
          f ⁻¹' {a} ↔
      w ∈ (negGradientFlow g hf).trajectoryRecords f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) := by
  have h := Flow.brokenTrajectoryLevelPoint_mem_iff_mem_trajectoryRecords (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 ha
  exact ⟨fun hm ↦ h.1 hm.1, fun hm ↦
    ⟨h.2 hm, apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw (Ioo_subset_Icc_self ha)⟩⟩

/-- **An unbroken trajectory of the negative gradient flow is determined by its point on one
level.** On the records of trajectories from `x` to `y`, on levels `c` dense between `f y` and
`f x`, the point on a level `a` strictly between `f y` and `f x` is injective. -/
theorem injOn_brokenTrajectoryLevelPoint_negGradientFlow {a : ℝ}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (ha : a ∈ Ioo (f y) (f x)) :
    InjOn (fun w ↦ (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a)
      ((negGradientFlow g hf).trajectoryRecords f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) :=
  Flow.injOn_brokenTrajectoryLevelPoint_trajectoryRecords (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) ha

/-- **The points on the levels of broken trajectories of the negative gradient flow depend
continuously on the broken trajectory and the level together.** Let the critical points of `f` be
isolated, as those of a Morse function are. On the space of broken trajectories of the negative
gradient flow from `x` to `y`, on levels `c` dense between `f y` and `f x`, the point on a level
is a continuous function of the record and the level. No condition on the metric near the critical
points and no transversality is assumed. -/
theorem continuousOn_brokenTrajectoryLevelPoint_negGradientFlow
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) :
    ContinuousOn (fun q : (c ⁻¹' Ioo (f y) (f x) → M) × ℝ ↦
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) q.1 q.2)
      ((negGradientFlow g hf).brokenTrajectorySpace f c x y ×ˢ univ) :=
  (Flow.continuousOn_brokenTrajectoryLevelPoint (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (forall_eventually_forall_negGradientFlow_eq_self_imp_eq g hf hisol)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)).mono
    (prod_mono (Flow.brokenTrajectorySpace_subset x y) subset_rfl)

/-- **The point on a fixed level of a broken trajectory of the negative gradient flow depends
continuously on the broken trajectory**, on the space of broken trajectories from `x` to `y` on
levels `c` dense between `f y` and `f x`, when the critical points of `f` are isolated. -/
theorem continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (b : ℝ) :
    ContinuousOn (fun w : c ⁻¹' Ioo (f y) (f x) → M ↦
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b)
      ((negGradientFlow g hf).brokenTrajectorySpace f c x y) :=
  (Flow.continuousOn_brokenTrajectoryLevelPoint_level (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (forall_eventually_forall_negGradientFlow_eq_self_imp_eq g hf hisol)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) b).mono
    (Flow.brokenTrajectorySpace_subset x y)

/-- **The point on a level of a broken trajectory of the negative gradient flow depends
continuously on the level**, for a point of the space of broken trajectories from `x` to `y` on
levels `c` dense between `f y` and `f x`, when the critical points of `f` are isolated. -/
theorem continuous_brokenTrajectoryLevelPoint_negGradientFlow
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) :
    Continuous ((negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w) :=
  (continuousOn_brokenTrajectoryLevelPoint_negGradientFlow g hf hisol hdense).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hw, mem_univ _⟩

/-- **Broken trajectories of the negative gradient flow near a broken trajectory stay close to it
on a compact set of levels.** Let the critical points of `f` be isolated, and `w₀` a point of the
space of broken trajectories from `x` to `y` on levels `c` dense between `f y` and `f x`. If an
open set `W` contains the point of `w₀` on each level of a compact set `L`, then every broken
trajectory `w` near `w₀` has its point on each level of `L` in `W`. -/
theorem eventually_forall_brokenTrajectoryLevelPoint_negGradientFlow_mem
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) {L : Set ℝ}
    (hL : IsCompact L) {W : Set M} (hW : IsOpen W)
    (hmem : ∀ b ∈ L, (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ b ∈ W) :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀,
      ∀ b ∈ L, (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈ W :=
  Filter.Eventually.filter_mono (nhdsWithin_mono _ (Flow.brokenTrajectorySpace_subset x y))
    (Flow.eventually_forall_brokenTrajectoryLevelPoint_mem (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf)
      (forall_eventually_forall_negGradientFlow_eq_self_imp_eq g hf hisol)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      (Flow.brokenTrajectorySpace_subset x y hw₀) hL hW hmem)

/-! ### Transit times past a critical point -/

/-- **A finite transit time of a broken trajectory of the negative gradient flow carries its point
on one level to its point on the other.** For `w` in the space of broken trajectories from `x` to
`y` on levels `c` dense between `f y` and `f x`, a level `a ∈ [f y, f x]` and a level `b ≤ a`, if
the transit time from the level `a` to the level `b` is finite, then the point on the level `b` is
the image in that time of the point on the level `a`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime
    {a : ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) (ha : a ∈ Icc (f y) (f x))
    (hba : b ≤ a)
    (hT : (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b ≠ ⊤) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b =
      negGradientFlow g hf ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b).toReal
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a) :=
  Flow.brokenTrajectoryLevelPoint_eq_flow_toReal_brokenTrajectoryTransitTime
    (hf.continuous (n := 2)) (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 ha hba hT

/-- **The transit time of an unbroken trajectory of the negative gradient flow is the difference
of the crossing times.** Let `w` record the trajectory of the negative gradient flow from `x` to
`y` through `z`, on levels `c` dense between `f y` and `f x`. For levels `b < a` strictly
between `f y` and `f x`, the transit time from the level `a` to the level `b` is the difference of
the crossing times of the levels `b` and `a` from `z`. -/
theorem brokenTrajectoryTransitTime_negGradientFlow_eq_ofReal_sub_levelCrossingTime {a : ℝ}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) {z : M}
    (hz : z ∈ (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet y)
    (hw : ∀ i, f (w i) = c i ∧ ∃ t, negGradientFlow g hf t z = w i)
    (ha : a ∈ Ioo (f y) (f x)) (hb : b ∈ Ioo (f y) (f x)) (hba : b < a) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b =
      ENNReal.ofReal (Flow.levelCrossingTime (negGradientFlow g hf) f b z -
        Flow.levelCrossingTime (negGradientFlow g hf) f a z) :=
  Flow.brokenTrajectoryTransitTime_eq_ofReal_sub_levelCrossingTime (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    hz hw ha hb hba

/-- **The transit time of a broken trajectory of the negative gradient flow past a critical point
is infinite exactly when the broken trajectory breaks on the level of that point.** Let `w` be in
the space of broken trajectories from `x` to `y` on levels `c` dense between `f y` and `f x`, `q`
a critical point of `f` and `b < f q < a` levels between `f y` and `f x` such that every critical
point through which `w` passes with its value in `[b, a]` has the value `f q`. Then the transit
time of `w` from the level `a` to the level `b` is `∞` exactly when the point of `w` on the level
`f q` is a critical point. -/
theorem brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff {a : ℝ} {q : M}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) (ha : a ∈ Icc (f y) (f x))
    (hb : b ∈ Icc (f y) (f x)) (hq : f q ∈ Ioo b a)
    (honly : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q') = q' →
        f q' ∈ Icc b a → f q' = f q) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b = ⊤ ↔
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) ∈ criticalPoints 𝓘(ℝ, E) f := by
  rw [Flow.brokenTrajectoryTransitTime_eq_top_iff (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 ha (hq.1.trans hq.2).le]
  refine ⟨fun ⟨d, hd, hfix⟩ ↦ ?_, fun h ↦ ⟨f q, Ioo_subset_Icc_self hq,
    (forall_negGradientFlow_eq_self_iff g hf).2 h⟩⟩
  have hcrit := (forall_negGradientFlow_eq_self_iff g hf).1 hfix
  have hfd := apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw
    ⟨hb.1.trans hd.1, hd.2.trans ha.2⟩
  have hdq : d = f q := hfd ▸ honly _ hcrit (by rw [hfd]) (hfd.symm ▸ hd)
  exact hdq ▸ hcrit

/-- **The transit time of broken trajectories of the negative gradient flow is continuous.** Let
the critical points of `f` be isolated. On the space of broken trajectories from `x` to `y` on
levels `c` dense between `f y` and `f x`, for a level `a ∈ [f y, f x]` and a level `b < a`, the
transit time from the level `a` to the level `b` is continuous as a function to `[0, ∞]`. -/
theorem continuousOn_brokenTrajectoryTransitTime_negGradientFlow {a : ℝ}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (ha : a ∈ Icc (f y) (f x)) (hba : b < a) :
    ContinuousOn (fun w : c ⁻¹' Ioo (f y) (f x) → M ↦
        (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b)
      ((negGradientFlow g hf).brokenTrajectorySpace f c x y) :=
  (Flow.continuousOn_brokenTrajectoryTransitTime (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (forall_eventually_forall_negGradientFlow_eq_self_imp_eq g hf hisol)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) ha hba).mono
    (Flow.brokenTrajectorySpace_subset x y)

/-- **The factor `e^{-T}` of the transit time of broken trajectories of the negative gradient flow
is continuous.**
Under the hypotheses of `continuousOn_brokenTrajectoryTransitTime_negGradientFlow`, the function
`ENNReal.expNeg T` to `ℝ≥0` of the transit time `T` from the level `a` to the level `b`, which is
`0` where `T = ∞`, is continuous on the space of broken trajectories. -/
theorem continuousOn_expNeg_brokenTrajectoryTransitTime_negGradientFlow {a : ℝ}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (ha : a ∈ Icc (f y) (f x)) (hba : b < a) :
    ContinuousOn (fun w : c ⁻¹' Ioo (f y) (f x) → M ↦
        ENNReal.expNeg ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b))
      ((negGradientFlow g hf).brokenTrajectorySpace f c x y) :=
  ENNReal.continuous_expNeg.comp_continuousOn
    (continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense ha hba)

/-! ### Broken trajectories with at most one critical value between two levels -/

/-- **Above a critical point at which it breaks, a broken trajectory of the negative gradient flow
runs into that point.** Let `w` be in the space of broken trajectories from `x` to `y` on levels
`c` dense between `f y` and `f x`, `q` a critical point of `f` and `a > f q` a level between `f y`
and `f x` such that no critical point through which `w` passes has its value in `(f q, a]`. If the
point of `w` on the level `f q` is `q`, then its point on the level `a` lies in the stable set of
`q`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet {a : ℝ} {q : M}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hwq : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q)
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (ha : a ∈ Icc (f y) (f x)) (hqa : f q < a)
    (hnone : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q') = q' → f q' ∉ Ioc (f q) a) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈ (negGradientFlow g hf).stableSet q :=
  Flow.brokenTrajectoryLevelPoint_mem_stableSet_of_eq (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 ((forall_negGradientFlow_eq_self_iff g hf).2 hqc) hwq
    ha hqa fun q' hq' ↦ hnone q' ((forall_negGradientFlow_eq_self_iff g hf).1 hq')

/-- **Below a critical point at which it breaks, a broken trajectory of the negative gradient flow
comes from that point.** Let `w` be in the space of broken trajectories from `x` to `y` on levels
`c` dense between `f y` and `f x`, `q` a critical point of `f` and `b < f q` a level between `f y`
and `f x` such that no critical point through which `w` passes has its value in `[b, f q)`. If the
point of `w` on the level `f q` is `q`, then its point on the level `b` lies in the unstable set of
`q`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet {q : M}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hwq : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q)
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (hb : b ∈ Icc (f y) (f x)) (hbq : b < f q)
    (hnone : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q') = q' → f q' ∉ Ico b (f q)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈ (negGradientFlow g hf).unstableSet q :=
  Flow.brokenTrajectoryLevelPoint_mem_unstableSet_of_eq (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 ((forall_negGradientFlow_eq_self_iff g hf).2 hqc) hwq
    hb hbq fun q' hq' ↦ hnone q' ((forall_negGradientFlow_eq_self_iff g hf).1 hq')

/-- **Above its break at `r`, a broken trajectory of the negative gradient flow runs from its start
into `r`.** Let `w` be in the space of broken trajectories from `x` to `y` on levels `c` dense
between `f y` and `f x`, with point `r` on the level `f r`, where `r` is a critical point of `f`,
and passing through no critical point with its value in `Ioo (f r) (f x)`. Then the point of `w`
on a level `a ∈ (f r, f x)` lies in `W^u(x) ∩ W^s(r)`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_lt
    {a : ℝ} {r : M}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hwr : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f r) = r)
    (hrc : r ∈ criticalPoints 𝓘(ℝ, E) f) (hry : f y ≤ f r) (ha : a ∈ Ioo (f r) (f x))
    (hnone : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q → f q ∉ Ioo (f r) (f x)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈
      (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet r := by
  have ha' : a ∈ Icc (f y) (f x) := ⟨hry.trans ha.1.le, ha.2.le⟩
  refine ⟨brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet g hf hdense hw
    (Flow.brokenTrajectoryLevelPoint_of_apply_le le_rfl)
    (mem_criticalPoints_left_of_mem_brokenTrajectoryRecords_negGradientFlow g hf
      (Flow.mem_brokenTrajectorySpace.1 hw).2) ha' ha.2 fun q hq hwq hqa ↦
      hnone q hq hwq ⟨ha.1.trans_le hqa.1, hqa.2⟩,
    brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet g hf hdense hw hwr hrc ha' ha.1
      fun q hq hwq hqa ↦ hnone q hq hwq ⟨hqa.1, hqa.2.trans_lt ha.2⟩⟩

/-- **Below its break at `r`, a broken trajectory of the negative gradient flow runs from `r` to its
end.** Let `w` be in the space of broken trajectories from `x` to `y` on levels `c` dense between
`f y` and `f x`, with point `r` on the level `f r`, where `r` is a critical point of `f`, and
passing through no critical point with its value in `Ioo (f y) (f r)`. Then the point of `w` on a
level `b ∈ (f y, f r)` lies in `W^u(r) ∩ W^s(y)`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_gt
    {r : M}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hwr : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f r) = r)
    (hrc : r ∈ criticalPoints 𝓘(ℝ, E) f) (hrx : f r ≤ f x) (hb : b ∈ Ioo (f y) (f r))
    (hnone : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q → f q ∉ Ioo (f y) (f r)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈
      (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet y := by
  have hw' := (Flow.mem_brokenTrajectorySpace.1 hw).2
  have hb' : b ∈ Icc (f y) (f x) := ⟨hb.1.le, hb.2.le.trans hrx⟩
  refine ⟨brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet g hf hdense hw hwr hrc hb'
      hb.2 fun q hq hwq hqb ↦ hnone q hq hwq ⟨hb.1.trans_le hqb.1, hqb.2⟩,
    brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet g hf hdense hw
      (Flow.brokenTrajectoryLevelPoint_of_le_apply (hf.continuous (n := 2))
        (fun _ ↦ strictAnti_negGradientFlow g hf) hw' le_rfl)
      (mem_criticalPoints_right_of_mem_brokenTrajectoryRecords_negGradientFlow g hf hw') hb' hb.1
      fun q hq hwq hqb ↦ hnone q hq hwq ⟨hqb.1, hqb.2.trans_lt hb.2⟩⟩

/-- **Near a broken trajectory of the negative gradient flow through a critical point, the factor
`e^{-T}` of the transit time past that point tends to `0`.** Let the critical points of `f` be
isolated, `w₀` in the space of broken trajectories from `x` to `y` on levels `c` dense between
`f y` and `f x`, `q` a critical point of `f` such that the point of `w₀` on the level `f q` is `q`,
and `b < f q < a` levels between `f y` and `f x` such that every critical point through which `w₀`
passes with its value in `[b, a]` has the value `f q`. Then `ENNReal.expNeg (T w)` tends to `0`
as `w` tends to `w₀` in that space, where `T w` is the transit time of `w` from the level `a` to
the level `b`. -/
theorem tendsto_expNeg_brokenTrajectoryTransitTime_negGradientFlow {a : ℝ} {q : M}
    {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hq₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q)
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (ha : a ∈ Icc (f y) (f x)) (hb : b ∈ Icc (f y) (f x))
    (hq : f q ∈ Ioo b a)
    (honly : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q') = q' →
        f q' ∈ Icc b a → f q' = f q) :
    Filter.Tendsto (fun w : c ⁻¹' Ioo (f y) (f x) → M ↦
        ENNReal.expNeg ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b))
      (𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀) (𝓝 0) := by
  have htop := (brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff g hf hdense hw₀ ha hb hq
    honly).2 (hq₀.symm ▸ hqc)
  have h := continuousOn_expNeg_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense ha
    (hq.1.trans hq.2) w₀ hw₀
  rwa [ContinuousWithinAt, htop, ENNReal.expNeg_top] at h

/-- **Between two levels where a broken trajectory of the negative gradient flow passes through
no critical point, its transit time is finite.** Let `w` be in the space of broken trajectories
from `x` to `y` on levels `c` dense between `f y` and `f x`, and `b < a` levels between `f y` and
`f x` such that no critical point through which `w` passes has its value in `[b, a]`. Then the
transit time of `w` from the level `a` to the level `b` is finite. Critical points of `f` through
which `w` does not pass may have their values in `[b, a]`. -/
theorem brokenTrajectoryTransitTime_negGradientFlow_ne_top {a : ℝ}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) (ha : a ∈ Icc (f y) (f x))
    (hb : b ∈ Icc (f y) (f x)) (hba : b < a)
    (hnone : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q → f q ∉ Icc b a) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b ≠ ⊤ := by
  rw [Ne, Flow.brokenTrajectoryTransitTime_eq_top_iff (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 ha hba.le]
  rintro ⟨d, hd, hfix⟩
  -- The critical point of `w` on the level `d` is one through which `w` passes.
  have hfd := apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw
    ⟨hb.1.trans hd.1, hd.2.trans ha.2⟩
  exact hnone _ ((forall_negGradientFlow_eq_self_iff g hf).1 hfix) (by rw [hfd]) (by rwa [hfd])

/-- **The transit time of an unbroken trajectory of the negative gradient flow is finite.** Let `w`
record a trajectory of the negative gradient flow from `x` to `y` on levels `c` dense between
`f y` and `f x`. For levels `b < a` in `Ioo (f y) (f x)`, the transit time of `w` from the level
`a` to the level `b` is finite. -/
theorem brokenTrajectoryTransitTime_negGradientFlow_ne_top_of_mem_trajectoryRecords {a : ℝ}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).trajectoryRecords f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c))
    (ha : a ∈ Ioo (f y) (f x)) (hb : b ∈ Ioo (f y) (f x)) (hba : b < a) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b ≠ ⊤ := by
  have hxy : x ≠ y := ne_of_apply_ne f (ha.1.trans ha.2).ne'
  refine brokenTrajectoryTransitTime_negGradientFlow_ne_top g hf hdense
    (trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace g hf hxy hw)
    (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hba fun q hq hwq hqba ↦ ?_
  -- A critical point on the trajectory from `x` to `y` would be a rest point in
  -- `W^u(x) ∩ W^s(y)`, which forces `x = y`.
  have hm := brokenTrajectoryLevelPoint_negGradientFlow_mem_of_mem_trajectoryRecords g hf hdense
    hw ⟨hb.1.trans_le hqba.1, hqba.2.trans_lt ha.2⟩
  rw [hwq] at hm
  exact hxy (Flow.eq_of_mem_unstableSet_inter_stableSet_of_forall_eq
    ((forall_negGradientFlow_eq_self_iff g hf).2 hq) hm)

/-- **The real transit time of an unbroken trajectory of the negative gradient flow is the time
to the lower level.** Let `w` record a trajectory of the negative gradient flow from `x` to `y` on
levels `c` dense between `f y` and `f x`. For levels `b < a` in `Ioo (f y) (f x)`, the time that
the orbit of the point of `w` on the level `a` takes to reach the level `b` is the real transit
time of `w` from `a` to `b`. -/
theorem levelCrossingTime_brokenTrajectoryLevelPoint_negGradientFlow_eq_toReal_transitTime
    {a : ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).trajectoryRecords f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c))
    (ha : a ∈ Ioo (f y) (f x)) (hb : b ∈ Ioo (f y) (f x)) (hba : b < a) :
    Flow.levelCrossingTime (negGradientFlow g hf) f b
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a) =
      ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b).toReal := by
  have hxy : x ≠ y := ne_of_apply_ne f (ha.1.trans ha.2).ne'
  have hw' := trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace g hf hxy hw
  have hz := ((brokenTrajectoryLevelPoint_negGradientFlow_mem_iff_mem_trajectoryRecords g hf
    hdense hw' ha).2 hw).1
  -- The flow carries the point on the level `a` to the level `b` in the transit time.
  have hT : f (negGradientFlow g hf ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b).toReal
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a)) = b := by
    rw [← brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime g hf hdense hw'
      (Ioo_subset_Icc_self ha) hba.le
      (brokenTrajectoryTransitTime_negGradientFlow_ne_top_of_mem_trajectoryRecords g hf hdense hw
        ha hb hba)]
    exact apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw' (Ioo_subset_Icc_self hb)
  exact levelCrossingTime_negGradientFlow_eq g hf hxy hz hT

/-- **Between two levels where a broken trajectory of the negative gradient flow passes through
no critical point, the transit time of nearby broken trajectories tends to its own as a real
number.** Let the critical points of `f` be isolated, `w₀` in the space of broken trajectories from
`x` to `y` on levels `c` dense between `f y` and `f x`, and `b < a` levels between `f y` and `f x`
such that no critical point through which `w₀` passes has its value in `[b, a]`. Then the real
transit time of `w` from the level `a` to the level `b` tends to that of `w₀` as `w` tends to `w₀`
in that space. -/
theorem tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow {a : ℝ}
    {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (ha : a ∈ Icc (f y) (f x)) (hb : b ∈ Icc (f y) (f x)) (hba : b < a)
    (hnone : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q → f q ∉ Icc b a) :
    Filter.Tendsto (fun w : c ⁻¹' Ioo (f y) (f x) → M ↦
        ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b).toReal)
      (𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀)
      (𝓝 ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a b).toReal) :=
  (ENNReal.tendsto_toReal
    (brokenTrajectoryTransitTime_negGradientFlow_ne_top g hf hdense hw₀ ha hb hba hnone)).comp
    (continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense ha hba w₀ hw₀)

/-- **Near a broken trajectory of the negative gradient flow through a critical point, the transit
times of unbroken trajectories tend to `∞`.** Let the critical points of `f` be isolated, `w₀` in
the space of broken trajectories from `x` to `y` on levels `c` dense between `f y` and `f x`, `r`
a critical point of `f` such that the point of `w₀` on the level `f r` is `r`, and `b < f r < a`
levels in `Ioo (f y) (f x)` such that every critical point through which `w₀` passes with its
value in `[b, a]` has the value `f r`. Then the transit times from the level `a` to the level `b`
of records `w` of unbroken trajectories from `x` to `y`, which are finite, tend to `∞` as real
numbers as `w` tends to `w₀` among those records. -/
theorem tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow_atTop {a : ℝ} {r : M}
    {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hr₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f r) = r)
    (hrc : r ∈ criticalPoints 𝓘(ℝ, E) f) (ha : a ∈ Ioo (f y) (f x)) (hb : b ∈ Ioo (f y) (f x))
    (hr : f r ∈ Ioo b a)
    (honly : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q →
        f q ∈ Icc b a → f q = f r) :
    Filter.Tendsto (fun w : c ⁻¹' Ioo (f y) (f x) → M ↦
        ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b).toReal)
      (𝓝[(negGradientFlow g hf).trajectoryRecords f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)] w₀) Filter.atTop := by
  have hxy : x ≠ y := (Flow.mem_brokenTrajectorySpace.1 hw₀).1
  have hba : b < a := hr.1.trans hr.2
  -- The transit time is continuous to `[0, ∞]` and is `∞` at `w₀`.
  have htop := (brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff g hf hdense hw₀
    (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hr honly).2 (hr₀.symm ▸ hrc)
  have hT := (continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense
    (Ioo_subset_Icc_self ha) hba w₀ hw₀).mono
    (trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace g hf hxy)
  rw [ContinuousWithinAt, htop] at hT
  -- Off `∞`, the real transit times are read back through `ENNReal.ofReal`.
  refine ENNReal.tendsto_ofReal_nhds_top.1 (hT.congr' (eventually_nhdsWithin_of_forall
    fun w hw ↦ ?_))
  exact (ENNReal.ofReal_toReal
    (brokenTrajectoryTransitTime_negGradientFlow_ne_top_of_mem_trajectoryRecords g hf hdense hw ha
      hb hba)).symm

/-- **Isolated critical points give finitely many rest points of the negative gradient flow.**
If every critical point of `f` is isolated among the critical points, then the points that the
negative gradient flow of `f` keeps fixed for all times form a finite set. -/
theorem finite_setOf_forall_negGradientFlow_eq_self
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q) :
    {p | ∀ t, negGradientFlow g hf t p = p}.Finite :=
  (finite_criticalPoints_of_forall_eventually_eq (hf.of_le one_le_two) hisol).subset
    (setOf_forall_negGradientFlow_eq_self g hf).subset

/-! ### Broken trajectories near a broken trajectory -/

section Near

variable {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
  (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
  (hdense : Ioo (f y) (f x) ⊆ closure (range c))
  (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
include hisol hdense hw₀

/-- **Near a broken trajectory of the negative gradient flow, broken trajectories break only at
its critical points.** Let the critical points of `f` be isolated. Near a point `w₀` of the space
of broken trajectories from `x` to `y`, on levels `c` dense between `f y` and `f x`, every broken
trajectory `w` passes only through critical points through which `w₀` passes: if the point of `w`
on the level of a critical point `q` is `q`, so is the point of `w₀`. No condition on the metric
and no transversality is assumed. -/
theorem eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀,
      ∀ q ∈ criticalPoints 𝓘(ℝ, E) f,
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
            ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q →
          (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
            ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q :=
  (Filter.Eventually.filter_mono
    (nhdsWithin_mono _ (Flow.brokenTrajectorySpace_subset x y))
    (Flow.eventually_brokenTrajectoryLevelPoint_eq_imp (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf)
      (finite_setOf_forall_negGradientFlow_eq_self g hf hisol)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      (Flow.brokenTrajectorySpace_subset x y hw₀))) |>.mono
    fun _ hw q hq ↦ hw q ((forall_negGradientFlow_eq_self_iff g hf).2 hq)

/-- **Near a broken trajectory of the negative gradient flow, the point on a level where it is not
at a critical point lies on a trajectory between two of its critical points.** Under the
hypotheses of
`SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`, let the point
of `w₀` on the level `a` not be a critical point. Then for every broken trajectory `w` near `w₀`,
the point of `w` on the level `a` lies in `W^u(q₁) ∩ W^s(q₂) ∩ {f = a}` for two distinct critical
points `q₁`, `q₂` through which both `w` and `w₀` pass. -/
theorem eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem {a : ℝ}
    (ha : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a ∉ criticalPoints 𝓘(ℝ, E) f) :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀,
      ∃ q₁ ∈ criticalPoints 𝓘(ℝ, E) f, ∃ q₂ ∈ criticalPoints 𝓘(ℝ, E) f, q₁ ≠ q₂ ∧
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q₁) = q₁ ∧
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q₂) = q₂ ∧
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q₁) = q₁ ∧
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q₂) = q₂ ∧
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
            ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈
          (negGradientFlow g hf).unstableSet q₁ ∩ (negGradientFlow g hf).stableSet q₂ ∩
            f ⁻¹' {a} := by
  have hmove := not_forall.1 (mt (forall_negGradientFlow_eq_self_iff g hf).1 ha)
  refine (Filter.Eventually.filter_mono
    (nhdsWithin_mono _ (Flow.brokenTrajectorySpace_subset x y))
    (Flow.eventually_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet
      (hf.continuous (n := 2)) (fun _ ↦ strictAnti_negGradientFlow g hf)
      (finite_setOf_forall_negGradientFlow_eq_self g hf hisol)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      (Flow.brokenTrajectorySpace_subset x y hw₀) hmove)) |>.mono ?_
  rintro w ⟨q₁, q₂, hq, hq₁, hq₂, h⟩
  exact ⟨q₁, (forall_negGradientFlow_eq_self_iff g hf).1 hq₁, q₂,
    (forall_negGradientFlow_eq_self_iff g hf).1 hq₂, hq, h⟩

/-- **Near a broken trajectory of the negative gradient flow, a broken trajectory is determined by
its points on a few levels.** Under the hypotheses of
`SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`, let `B` be a
set of levels that meets the interval between the levels of any two critical points through which
`w₀` passes, for instance one level between each two consecutive ones. Then every broken
trajectory `w` near `w₀` is equal to each broken trajectory `w'` from `x` to `y` that has the same
points as `w` on the levels of `B`; in particular they break at the same critical points.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_eq_of_morseLevelPoint_eq` gives the
step from one level to the levels of a whole trajectory, for an adapted pseudo-gradient. -/
theorem eventually_eq_of_forall_brokenTrajectoryLevelPoint_negGradientFlow_eq {B : Set ℝ}
    (hB : ∀ q₁ ∈ criticalPoints 𝓘(ℝ, E) f, ∀ q₂ ∈ criticalPoints 𝓘(ℝ, E) f,
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q₁) = q₁ →
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q₂) = q₂ → f q₂ < f q₁ →
        ∃ b ∈ B, b ∈ Ioo (f q₂) (f q₁)) :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀,
      ∀ w' ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y,
        (∀ b ∈ B, (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
            ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b =
          (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
            ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' b) → w = w' :=
  (Filter.Eventually.filter_mono
    (nhdsWithin_mono _ (Flow.brokenTrajectorySpace_subset x y))
    (Flow.eventually_eq_of_forall_brokenTrajectoryLevelPoint_eq (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf)
      (finite_setOf_forall_negGradientFlow_eq_self g hf hisol)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      (Flow.brokenTrajectorySpace_subset x y hw₀)
      fun q₁ q₂ hq₁ hq₂ ↦ hB q₁ ((forall_negGradientFlow_eq_self_iff g hf).1 hq₁) q₂
        ((forall_negGradientFlow_eq_self_iff g hf).1 hq₂))) |>.mono
    fun _ hw w' hw' ↦ hw w' (Flow.brokenTrajectorySpace_subset x y hw')

/-- **Near a broken trajectory of the negative gradient flow through a critical point, the transit
time past that point is infinite exactly at the broken trajectories that break there.** Under the
hypotheses of
`SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`, let `w₀` pass
through a critical point `q`, and let `b < f q < a` be levels between `f y` and `f x` such that
every critical point through which `w₀` passes with its value in `[b, a]` has the value `f q`.
Then for every `w` near `w₀` the transit time from the level `a` to the level `b` is `∞` exactly
when `w` passes through `q`. Critical points through which `w₀` does not pass may have their
values in `[b, a]`. -/
theorem eventually_brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff {a : ℝ}
    {q : M} (hq₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q)
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (ha : a ∈ Icc (f y) (f x)) (hb : b ∈ Icc (f y) (f x))
    (hq : f q ∈ Ioo b a)
    (honly : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q') = q' →
        f q' ∈ Icc b a → f q' = f q) :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀,
      ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b = ⊤ ↔
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q) := by
  filter_upwards [eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp g hf hisol hdense
    hw₀, self_mem_nhdsWithin] with w himp hw
  rw [brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff g hf hdense hw ha hb hq
    fun q' hq' hq'w ↦ honly q' hq' (himp q' hq' hq'w)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact hqc⟩
  -- The critical point of `w` on the level `f q` is one of `w₀` too, so it is `q`.
  have hfm := apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw
    ⟨hb.1.trans hq.1.le, hq.2.le.trans ha.2⟩
  have hm := himp _ h (by rw [hfm])
  rw [hfm, hq₀] at hm
  exact hm.symm

/-- **Near a broken trajectory of the negative gradient flow through a critical point, the broken
trajectories that break there run into it.** Under the hypotheses of
`SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`, let `q` be a
critical point of `f` and `a > f q` a level between `f y` and `f x` such that no critical point
through which `w₀` passes has its value in `(f q, a]`. Then for every `w` near `w₀` that passes
through `q`, the point of `w` on the level `a` lies in the stable set of `q`. This is
`SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet` at each such `w`,
with its hypothesis on the critical points of `w` derived from the one on those of `w₀`. -/
theorem eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet {a : ℝ} {q : M}
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (ha : a ∈ Icc (f y) (f x)) (hqa : f q < a)
    (hnone : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q') = q' → f q' ∉ Ioc (f q) a) :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀,
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q →
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈ (negGradientFlow g hf).stableSet q := by
  filter_upwards [eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp g hf hisol hdense
    hw₀, self_mem_nhdsWithin] with w himp hw hwq
  exact brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet g hf hdense hw hwq hqc ha hqa
    fun q' hc h ↦ hnone q' hc (himp q' hc h)

/-- **Near a broken trajectory of the negative gradient flow through a critical point, the broken
trajectories that break there come from it.** Under the hypotheses of
`SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`, let `q` be a
critical point of `f` and `b < f q` a level between `f y` and `f x` such that no critical point
through which `w₀` passes has its value in `[b, f q)`. Then for every `w` near `w₀` that passes
through `q`, the point of `w` on the level `b` lies in the unstable set of `q`. This is
`SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet` at each such `w`,
with its hypothesis on the critical points of `w` derived from the one on those of `w₀`. -/
theorem eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet {q : M}
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (hb : b ∈ Icc (f y) (f x)) (hbq : b < f q)
    (hnone : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q') = q' → f q' ∉ Ico b (f q)) :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀,
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q →
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈ (negGradientFlow g hf).unstableSet q := by
  filter_upwards [eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp g hf hisol hdense
    hw₀, self_mem_nhdsWithin] with w himp hw hwq
  exact brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet g hf hdense hw hwq hqc hb hbq
    fun q' hc h ↦ hnone q' hc (himp q' hc h)

end Near

end SymplecticGeometry

end
