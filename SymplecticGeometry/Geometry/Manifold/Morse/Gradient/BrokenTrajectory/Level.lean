/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Basic
import TauCeti.Topology.Closure

/-!
# Level points of broken trajectories of a negative gradient flow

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

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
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
  obtain ⟨k, x', z, hx0, hxk, hxc, hxne, hz, hrec⟩ :=
    Flow.mem_brokenTrajectoryRecords.1 (Flow.mem_brokenTrajectorySpace.1 hw).2
  by_cases hb : b ∈ Icc (f y) (f x)
  swap
  · -- Outside the levels of the ends, the point is `x` or `y`, a critical point.
    refine Or.inl ?_
    rcases not_and_or.1 hb with h | h
    · rw [Flow.brokenTrajectoryLevelPoint_of_le_apply (hf.continuous (n := 2))
        (fun _ ↦ strictAnti_negGradientFlow g hf) (Flow.mem_brokenTrajectorySpace.1 hw).2
        (not_le.1 h).le, ← hxk]
      exact (forall_negGradientFlow_eq_self_iff g hf).1 (hxc _)
    · rw [Flow.brokenTrajectoryLevelPoint_of_apply_le (not_le.1 h).le, ← hx0]
      exact (forall_negGradientFlow_eq_self_iff g hf).1 (hxc _)
  have hfb := apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw hb
  rcases Flow.exists_brokenTrajectoryLevelPoint_eq (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) hx0 hxk hxc hxne hz hrec
    with ⟨l, hl⟩ | ⟨j, t, ht⟩
  · exact Or.inl (hl ▸ (forall_negGradientFlow_eq_self_iff g hf).1 (hxc l))
  · refine Or.inr ⟨_, (forall_negGradientFlow_eq_self_iff g hf).1 (hxc _), _,
      (forall_negGradientFlow_eq_self_iff g hf).1 (hxc _), hxne j, ?_, hfb⟩
    rw [← ht]
    exact Flow.isInvariant_unstableSet_inter_stableSet _ _ _ t (hz j)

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

end SymplecticGeometry

end
