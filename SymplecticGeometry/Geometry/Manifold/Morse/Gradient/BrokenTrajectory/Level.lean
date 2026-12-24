/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Transit
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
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
the difference of the crossing times of the two levels. For a critical point `q` with `b < f q < a`
and no other critical value in `[b, a]`, it is `∞` exactly when the broken trajectory breaks on the
level `f q`, and near a broken trajectory through `q` exactly when it breaks at `q`. When the
critical points of `f` are isolated, it is continuous on the space of broken trajectories as a
function to `[0, ∞]`, and so is its factor `EReal.exp (-T)`, which is `0` at `∞`.

Between two levels `b < a` whose only critical value is `f q`, a broken trajectory that passes
through `q` has its point on the level `a` in the stable set of `q` and its point on the level `b`
in the unstable set of `q`, and near such a broken trajectory `e^{-T}` tends to `0`. Between two
levels with no critical value in between, the transit time is finite, and its real value is
continuous on the space of broken trajectories.

When `f` has finitely many critical points, the broken trajectories near a broken trajectory `w₀`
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
holds near `w₀` as soon as no other critical point of `w₀` has its value in `[b, a]`; critical
points of `f` through which `w₀` does not pass may have their values there.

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
* `SymplecticGeometry.continuousOn_brokenTrajectoryLevelPoint_negGradientFlow`: for isolated
  critical points, it is continuous in the broken trajectory and the level together.
* `SymplecticGeometry.continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level`: on a fixed
  level, it is continuous on the space of broken trajectories.
* `SymplecticGeometry.continuous_brokenTrajectoryLevelPoint_negGradientFlow`: for a fixed broken
  trajectory, it is continuous in the level.
* `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime`:
  a finite transit time from the level `a` to a level `b ≤ a` carries the point on the level `a`
  to the point on the level `b`.
* `SymplecticGeometry.brokenTrajectoryTransitTime_negGradientFlow_eq_ofReal_sub_levelCrossingTime`:
  for an unbroken trajectory, the transit time is the difference of the crossing times.
* `SymplecticGeometry.brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff`: past a critical
  point `q`, the transit time is `∞` exactly when the point on the level `f q` is critical.
* `SymplecticGeometry.eventually_brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff`: near a
  broken trajectory through `q`, the transit time is `∞` exactly when the broken trajectory passes
  through `q`.
* `SymplecticGeometry.continuousOn_brokenTrajectoryTransitTime_negGradientFlow`,
  `SymplecticGeometry.continuousOn_exp_neg_brokenTrajectoryTransitTime_negGradientFlow`: the
  transit time and its factor `e^{-T}` are continuous on the space of broken trajectories.
* `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet`,
  `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet`: a broken
  trajectory through `q` runs into `q` from the level `a` and out of `q` to the level `b`, when
  `f q` is the only critical value in `[b, a]`.
* `SymplecticGeometry.tendsto_exp_neg_brokenTrajectoryTransitTime_negGradientFlow`: near a
  broken trajectory through `q`, the factor `e^{-T}` of the transit time past `q` tends to `0`.
* `SymplecticGeometry.brokenTrajectoryTransitTime_negGradientFlow_ne_top`,
  `SymplecticGeometry.tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow`: with no
  critical value in `[b, a]`, the transit time is finite and its real value is continuous.
* `SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`: near a
  broken trajectory, broken trajectories break only at its critical points.
* `SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem`: near a broken
  trajectory, the point on a level where it is not at a critical point lies on a trajectory between
  two of its critical points.
* `SymplecticGeometry.eventually_eq_of_forall_brokenTrajectoryLevelPoint_negGradientFlow_eq`: near
  a broken trajectory, broken trajectories are determined by their points on a level between any
  two of its critical points.
* `SymplecticGeometry.eventually_brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff_of_finite`,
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

/-- On the record of an unbroken trajectory of the negative gradient flow from `x` to `y ≠ x`, on
levels `c` dense between `f y` and `f x`, the point on each level strictly between `f y` and `f x`
lies on a trajectory from `x` to `y`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_of_mem_trajectoryRecords
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (hxy : x ≠ y)
    (hw : w ∈ (negGradientFlow g hf).trajectoryRecords f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) (hb : b ∈ Ioo (f y) (f x)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈
      (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet y :=
  Flow.brokenTrajectoryLevelPoint_mem_of_mem_trajectoryRecords (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) hxy hw hb

/-- **Broken trajectories of the negative gradient flow with the same point on a trajectory agree
along it.** Two records in the space of broken trajectories from `x` to `y`, on levels `c` dense
between `f y` and `f x`, with the same point on the level `a`, where that point lies on a
trajectory from `q₁` to `q₂ ≠ q₁`, have the same points on every level between `f q₂` and
`f q₁`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_eq_of_eq {w' : c ⁻¹' Ioo (f y) (f x) → M}
    {a : ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hw' : w' ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (heq : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a =
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' a)
    {q₁ q₂ : M} (hq : q₁ ≠ q₂)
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
    (Flow.mem_brokenTrajectorySpace.1 hw).2 (Flow.mem_brokenTrajectorySpace.1 hw').2 heq hq hm hb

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
`y ≠ x` through `z`, on levels `c` dense between `f y` and `f x`. For levels `b < a` strictly
between `f y` and `f x`, the transit time from the level `a` to the level `b` is the difference of
the crossing times of the levels `b` and `a` from `z`. -/
theorem brokenTrajectoryTransitTime_negGradientFlow_eq_ofReal_sub_levelCrossingTime {a : ℝ}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (hxy : x ≠ y) {z : M}
    (hz : z ∈ (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet y)
    (hw : ∀ i, f (w i) = c i ∧ ∃ t, negGradientFlow g hf t z = w i)
    (ha : a ∈ Ioo (f y) (f x)) (hb : b ∈ Ioo (f y) (f x)) (hba : b < a) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b =
      ENNReal.ofReal (Flow.levelCrossingTime (negGradientFlow g hf) f b z -
        Flow.levelCrossingTime (negGradientFlow g hf) f a z) :=
  Flow.brokenTrajectoryTransitTime_eq_ofReal_sub_levelCrossingTime (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) hxy hz hw ha hb hba

/-- **The transit time of a broken trajectory of the negative gradient flow past a critical point
is infinite exactly when the broken trajectory breaks on the level of that point.** Let `q` be a
critical point of `f` and `b < f q < a` levels between `f y` and `f x` such that `f q` is the only
critical value in `[b, a]`. For `w` in the space of broken trajectories from `x` to `y` on levels
`c` dense between `f y` and `f x`, the transit time from the level `a` to the level `b` is `∞`
exactly when the point of the broken trajectory on the level `f q` is a critical point. -/
theorem brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff {a : ℝ} {q : M}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) (ha : a ∈ Icc (f y) (f x))
    (hb : b ∈ Icc (f y) (f x)) (hq : f q ∈ Ioo b a)
    (honly : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, f q' ∈ Icc b a → f q' = f q) :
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
  have hdq : d = f q := hfd ▸ honly _ hcrit (hfd.symm ▸ hd)
  exact hdq ▸ hcrit

/-- **Near a broken trajectory of the negative gradient flow through a critical point, the transit
time past that point is infinite exactly at the broken trajectories that break there.** Let the
critical points of `f` be isolated, `q` a critical point of `f` and `b < f q < a` levels between
`f y` and `f x` such that `f q` is the only critical value in `[b, a]`. If `w₀`, in the space of
broken trajectories from `x` to `y` on levels `c` dense between `f y` and `f x`, passes through
`q`, then for every `w` in that space near `w₀` the transit time from the level `a` to the level
`b` is `∞` exactly when `w` passes through `q`. -/
theorem eventually_brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff {a : ℝ} {q : M}
    {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hq₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q)
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (ha : a ∈ Icc (f y) (f x)) (hb : b ∈ Icc (f y) (f x))
    (hq : f q ∈ Ioo b a)
    (honly : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, f q' ∈ Icc b a → f q' = f q) :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀,
      ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b = ⊤ ↔
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q) := by
  have hcont := continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol hdense
    (f q) w₀ hw₀
  simp only [ContinuousWithinAt, hq₀] at hcont
  filter_upwards [hcont.eventually (hisol q hqc), self_mem_nhdsWithin] with w hcrit hw
  rw [brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff g hf hdense hw ha hb hq honly]
  exact ⟨hcrit, fun h ↦ by rw [h]; exact hqc⟩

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
is continuous.** Let the critical points of `f` be isolated. On the space of broken trajectories
from `x` to `y` on levels `c` dense between `f y` and `f x`, for a level `a ∈ [f y, f x]` and a
level `b < a`, the function `EReal.exp (-T)` of the transit time `T` from the level `a` to the
level `b`, which is `0` where `T = ∞`, is continuous. -/
theorem continuousOn_exp_neg_brokenTrajectoryTransitTime_negGradientFlow {a : ℝ}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (ha : a ∈ Icc (f y) (f x)) (hba : b < a) :
    ContinuousOn (fun w : c ⁻¹' Ioo (f y) (f x) → M ↦
        EReal.exp (-((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b : EReal)))
      ((negGradientFlow g hf).brokenTrajectorySpace f c x y) :=
  ENNReal.continuous_exp.comp_continuousOn <| continuous_neg.comp_continuousOn <|
    continuous_coe_ennreal_ereal.comp_continuousOn <|
      continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense ha hba

/-! ### Between two levels with at most one critical value -/

/-- **Above a critical point at which it breaks, a broken trajectory of the negative gradient flow
runs into that point.** Let `q` be a critical point of `f` and `a > f q` a level between `f y` and
`f x` such that `f q` is the only critical value in `[b, a]`, for some `b < f q`. If the point on
the level `f q` of `w`, in the space of broken trajectories from `x` to `y` on levels `c` dense
between `f y` and `f x`, is `q`, then its point on the level `a` lies in the stable set of `q`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet {a : ℝ} {q : M}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hwq : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q)
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (ha : a ∈ Icc (f y) (f x)) (hq : f q ∈ Ioo b a)
    (honly : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, f q' ∈ Icc b a → f q' = f q) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈ (negGradientFlow g hf).stableSet q :=
  Flow.brokenTrajectoryLevelPoint_mem_stableSet_of_eq (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 ((forall_negGradientFlow_eq_self_iff g hf).2 hqc) hwq
    ha hq.2 fun q' hq' h ↦ h.1.ne'
      (honly q' ((forall_negGradientFlow_eq_self_iff g hf).1 hq') ⟨hq.1.le.trans h.1.le, h.2⟩)

/-- **Below a critical point at which it breaks, a broken trajectory of the negative gradient flow
comes from that point.** Let `q` be a critical point of `f` and `b < f q` a level between `f y`
and `f x` such that `f q` is the only critical value in `[b, a]`, for some `a > f q`. If the point
on the level `f q` of `w`, in the space of broken trajectories from `x` to `y` on levels `c` dense
between `f y` and `f x`, is `q`, then its point on the level `b` lies in the unstable set of
`q`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet {a : ℝ} {q : M}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hwq : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q)
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (hb : b ∈ Icc (f y) (f x)) (hq : f q ∈ Ioo b a)
    (honly : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, f q' ∈ Icc b a → f q' = f q) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈ (negGradientFlow g hf).unstableSet q :=
  Flow.brokenTrajectoryLevelPoint_mem_unstableSet_of_eq (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 ((forall_negGradientFlow_eq_self_iff g hf).2 hqc) hwq
    hb hq.1 fun q' hq' h ↦ h.2.ne
      (honly q' ((forall_negGradientFlow_eq_self_iff g hf).1 hq') ⟨h.1, h.2.le.trans hq.2.le⟩)

/-- **Near a broken trajectory of the negative gradient flow through a critical point, the factor
`e^{-T}` of the transit time past that point tends to `0`.** Let the critical points of `f` be
isolated, `q` a critical point of `f` and `b < f q < a` levels between `f y` and `f x` such that
`f q` is the only critical value in `[b, a]`. If the point on the level `f q` of `w₀`, in the space
of broken trajectories from `x` to `y` on levels `c` dense between `f y` and `f x`, is `q`, then
`EReal.exp (-T w)` tends to `0` as `w` tends to `w₀` in that space, where `T w` is the transit time
of `w` from the level `a` to the level `b`. -/
theorem tendsto_exp_neg_brokenTrajectoryTransitTime_negGradientFlow {a : ℝ} {q : M}
    {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hq₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q)
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (ha : a ∈ Icc (f y) (f x)) (hb : b ∈ Icc (f y) (f x))
    (hq : f q ∈ Ioo b a)
    (honly : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, f q' ∈ Icc b a → f q' = f q) :
    Filter.Tendsto (fun w : c ⁻¹' Ioo (f y) (f x) → M ↦
        EReal.exp (-((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b : EReal)))
      (𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀) (𝓝 0) := by
  have htop := (brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff g hf hdense hw₀ ha hb hq
    honly).2 (hq₀.symm ▸ hqc)
  have h := continuousOn_exp_neg_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense ha
    (hq.1.trans hq.2) w₀ hw₀
  rwa [ContinuousWithinAt, htop, EReal.coe_ennreal_top, EReal.neg_top, EReal.exp_bot] at h

/-- **Between two levels with no critical value in between, the transit time of a broken
trajectory of the negative gradient flow is finite.** For levels `b < a` between `f y` and `f x`
such that no critical value of `f` lies in `[b, a]`, and `w` in the space of broken trajectories
from `x` to `y` on levels `c` dense between `f y` and `f x`, the transit time from the level `a`
to the level `b` is finite. -/
theorem brokenTrajectoryTransitTime_negGradientFlow_ne_top {a : ℝ}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) (ha : a ∈ Icc (f y) (f x))
    (hb : b ∈ Icc (f y) (f x)) (hba : b < a)
    (hnone : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc b a) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b ≠ ⊤ := by
  rw [Ne, Flow.brokenTrajectoryTransitTime_eq_top_iff (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 ha hba.le]
  rintro ⟨d, hd, hfix⟩
  refine hnone _ ((forall_negGradientFlow_eq_self_iff g hf).1 hfix) ?_
  rwa [apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw
    ⟨hb.1.trans hd.1, hd.2.trans ha.2⟩]

/-- **Between two levels with no critical value in between, the transit time of broken
trajectories of the negative gradient flow is continuous as a real number.** Let the critical
points of `f` be isolated and `b < a` levels between `f y` and `f x` such that no critical value of
`f` lies in `[b, a]`. For `w₀` in the space of broken trajectories from `x` to `y` on levels `c`
dense between `f y` and `f x`, the real transit time from the level `a` to the level `b` of `w`
tends to that of `w₀` as `w` tends to `w₀` in that space. -/
theorem tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow {a : ℝ}
    {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (ha : a ∈ Icc (f y) (f x)) (hb : b ∈ Icc (f y) (f x)) (hba : b < a)
    (hnone : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc b a) :
    Filter.Tendsto (fun w : c ⁻¹' Ioo (f y) (f x) → M ↦
        ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b).toReal)
      (𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀)
      (𝓝 ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a b).toReal) :=
  (ENNReal.tendsto_toReal
    (brokenTrajectoryTransitTime_negGradientFlow_ne_top g hf hdense hw₀ ha hb hba hnone)).comp
    (continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense ha hba w₀ hw₀)

/-! ### Broken trajectories near a broken trajectory -/

section Near

variable {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
  (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite) (hdense : Ioo (f y) (f x) ⊆ closure (range c))
  (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
include hfin hdense hw₀

/-- **Near a broken trajectory of the negative gradient flow, broken trajectories break only at
its critical points.** Let `f` have finitely many critical points. Near a point `w₀` of the space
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
      (hfin.subset fun _ ↦ (forall_negGradientFlow_eq_self_iff g hf).1)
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
      (hfin.subset fun _ ↦ (forall_negGradientFlow_eq_self_iff g hf).1)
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
      (hfin.subset fun _ ↦ (forall_negGradientFlow_eq_self_iff g hf).1)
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
when `w` passes through `q`. Unlike
`SymplecticGeometry.eventually_brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff`, this
allows critical points through which `w₀` does not pass to have values in `[b, a]`. -/
theorem eventually_brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff_of_finite {a : ℝ}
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
  filter_upwards [eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp g hf hfin hdense
    hw₀, self_mem_nhdsWithin] with w himp hw
  rw [Flow.brokenTrajectoryTransitTime_eq_top_iff (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hw).2 ha (hq.1.trans hq.2).le]
  refine ⟨fun ⟨d, hd, hfix⟩ ↦ ?_, fun h ↦ ⟨f q, Ioo_subset_Icc_self hq, by
    rw [h]; exact (forall_negGradientFlow_eq_self_iff g hf).2 hqc⟩⟩
  -- The rest point of `w` on the level `d` is a critical point of `w₀` too, so it is `q`.
  set m := (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
    ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w d
  have hcrit := (forall_negGradientFlow_eq_self_iff g hf).1 hfix
  have hfd : f m = d := apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw
    ⟨hb.1.trans hd.1, hd.2.trans ha.2⟩
  have hm : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f m) = m := by rw [hfd]
  have hm₀ := himp _ hcrit hm
  have hmq := honly _ hcrit hm₀ (hfd ▸ hd)
  rw [hmq, hq₀] at hm₀
  rw [← hmq, hm, ← hm₀]

/-- **Near a broken trajectory of the negative gradient flow through a critical point, the broken
trajectories that break there run into it.** Under the hypotheses of
`SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`, let `q` be a
critical point of `f` and `a > f q` a level between `f y` and `f x` such that no critical point
through which `w₀` passes has its value in `(f q, a]`. Then for every `w` near `w₀` that passes
through `q`, the point of `w` on the level `a` lies in the stable set of `q`. Unlike
`SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet`, this allows critical
points through which `w₀` does not pass to have values in `(f q, a]`. -/
theorem eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet {a : ℝ} {q : M}
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (ha : a ∈ Icc (f y) (f x)) (hqa : f q < a)
    (hnone : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q') = q' → f q' ∉ Ioc (f q) a) :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀,
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q →
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈ (negGradientFlow g hf).stableSet q := by
  have hfa := apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw₀ ha
  have hmove : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a ∉ criticalPoints 𝓘(ℝ, E) f := fun h ↦
    hnone _ h (by rw [hfa]) (by rw [hfa]; exact ⟨hqa, le_rfl⟩)
  filter_upwards [eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem g hf hfin hdense hw₀
    hmove, self_mem_nhdsWithin] with w hmem hw hwq
  obtain ⟨q₁, -, q₂, hq₂, hne, -, hq₂₀, -, hq₂w, hm⟩ := hmem
  -- The point of `w` on the level `a` runs from `q₁` to `q₂`, and `q₂` can only be `q`.
  have hlt := Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet
    (fun _ ↦ strictAnti_negGradientFlow g hf) (hf.continuous (n := 2)).continuousAt
    (hf.continuous (n := 2)).continuousAt hne hm.1
  rw [show f _ = a from hm.2] at hlt
  have hle : f q ≤ f q₂ := not_lt.1 fun h ↦
    Flow.apply_notMem_Ioo_of_brokenTrajectoryLevelPoint_eq (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      (Flow.mem_brokenTrajectorySpace.1 hw).2 ((forall_negGradientFlow_eq_self_iff g hf).2 hqc)
      hwq hne hm.1 ⟨h, hqa.trans hlt.2⟩
  have h₂ : f q₂ = f q := by_contra fun h ↦ hnone q₂ hq₂ hq₂₀ ⟨hle.lt_of_ne' h, hlt.1.le⟩
  rw [h₂, hwq] at hq₂w
  exact hq₂w ▸ hm.1.2

/-- **Near a broken trajectory of the negative gradient flow through a critical point, the broken
trajectories that break there come from it.** Under the hypotheses of
`SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`, let `q` be a
critical point of `f` and `b < f q` a level between `f y` and `f x` such that no critical point
through which `w₀` passes has its value in `[b, f q)`. Then for every `w` near `w₀` that passes
through `q`, the point of `w` on the level `b` lies in the unstable set of `q`. Unlike
`SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet`, this allows
critical points through which `w₀` does not pass to have values in `[b, f q)`. -/
theorem eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet {q : M}
    (hqc : q ∈ criticalPoints 𝓘(ℝ, E) f) (hb : b ∈ Icc (f y) (f x)) (hbq : b < f q)
    (hnone : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q') = q' → f q' ∉ Ico b (f q)) :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀,
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q →
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈ (negGradientFlow g hf).unstableSet q := by
  have hfb := apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw₀ hb
  have hmove : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ b ∉ criticalPoints 𝓘(ℝ, E) f := fun h ↦
    hnone _ h (by rw [hfb]) (by rw [hfb]; exact ⟨le_rfl, hbq⟩)
  filter_upwards [eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem g hf hfin hdense hw₀
    hmove, self_mem_nhdsWithin] with w hmem hw hwq
  obtain ⟨q₁, hq₁, q₂, -, hne, hq₁₀, -, hq₁w, -, hm⟩ := hmem
  -- The point of `w` on the level `b` runs from `q₁` to `q₂`, and `q₁` can only be `q`.
  have hlt := Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet
    (fun _ ↦ strictAnti_negGradientFlow g hf) (hf.continuous (n := 2)).continuousAt
    (hf.continuous (n := 2)).continuousAt hne hm.1
  rw [show f _ = b from hm.2] at hlt
  have hle : f q₁ ≤ f q := not_lt.1 fun h ↦
    Flow.apply_notMem_Ioo_of_brokenTrajectoryLevelPoint_eq (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      (Flow.mem_brokenTrajectorySpace.1 hw).2 ((forall_negGradientFlow_eq_self_iff g hf).2 hqc)
      hwq hne hm.1 ⟨hlt.1.trans hbq, h⟩
  have h₁ : f q₁ = f q := by_contra fun h ↦ hnone q₁ hq₁ hq₁₀ ⟨hlt.2.le, hle.lt_of_ne h⟩
  rw [h₁, hwq] at hq₁w
  exact hq₁w ▸ hm.1.1

end Near

end SymplecticGeometry

end
