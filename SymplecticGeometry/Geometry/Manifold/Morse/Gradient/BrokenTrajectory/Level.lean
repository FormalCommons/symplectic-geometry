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

When the critical points of `f` are isolated, as those of a Morse function are
(`TauCeti.IsMorse.eventually_eq_of_mem_criticalPoints`), the point on a level depends continuously
on the broken trajectory and the level together, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.continuousOn_morseLevelPoint` states for an adapted
pseudo-gradient. This is the case of the negative gradient flow of
`Flow.continuousOn_brokenTrajectoryLevelPoint`; in particular the point on a fixed level is a
continuous function on the space of broken trajectories from `x` to `y`.

When `f` has finitely many critical points, the broken trajectories near a broken trajectory `w₀`
break only at critical points of `w₀`; on a level where `w₀` is not at a critical point they lie
on a trajectory between two critical points of `w₀`, which are critical points of the nearby
broken trajectory too; and they are determined by their points on a set of levels that meets each
interval between two critical points of `w₀`. These are the cases of the negative gradient flow
of `Flow.eventually_brokenTrajectoryLevelPoint_eq_imp`,
`Flow.eventually_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet` and
`Flow.eventually_eq_of_forall_brokenTrajectoryLevelPoint_eq`. Tau Ceti proves the cases of one
and two breaks for an adapted Morse–Smale pseudo-gradient, in
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isOpen_forall_morseLevelPoint_mem` and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eq_of_morseLevelPoint_eq_corner`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Face/`).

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
* `SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`: near a
  broken trajectory, broken trajectories break only at its critical points.
* `SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem`: near a broken
  trajectory, the point on a level where it is not at a critical point lies on a trajectory between
  two of its critical points.
* `SymplecticGeometry.eventually_eq_of_forall_brokenTrajectoryLevelPoint_negGradientFlow_eq`: near
  a broken trajectory, broken trajectories are determined by their points on a level between any
  two of its critical points.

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
    (fun q hq ↦ (hisol q ((forall_negGradientFlow_eq_self_iff g hf).1 hq)).mono fun _ h h' ↦
      h ((forall_negGradientFlow_eq_self_iff g hf).1 h'))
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
    (fun q hq ↦ (hisol q ((forall_negGradientFlow_eq_self_iff g hf).1 hq)).mono fun _ h h' ↦
      h ((forall_negGradientFlow_eq_self_iff g hf).1 h'))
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

end Near

end SymplecticGeometry

end
