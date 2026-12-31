/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Space
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic

/-!
# Spaces of broken trajectories of a negative gradient flow

Let `M` be a compact boundaryless manifold, `g` a smooth Riemannian metric on `M` and `f` a `C²`
function. The function `f` is a continuous strict Lyapunov function of the negative gradient flow
`SymplecticGeometry.negGradientFlow g hf` (`SymplecticGeometry.strictAnti_negGradientFlow`), and the
rest points of that flow are the critical points of `f`
(`SymplecticGeometry.forall_negGradientFlow_eq_self_iff`). So the records of trajectories and of
broken trajectories `Flow.trajectoryRecords` and `Flow.brokenTrajectoryRecords` of that flow on
levels `c : ι → ℝ` have the properties proved in
`SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Basic` for any such flow: `f` decreases strictly
along the chain of a broken trajectory, and the points
and levels of a record from `p` to `r` lie in `Ioo (f r) (f p)`. This file states in terms of
critical points the facts that involve the rest points of the flow, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryRecords` does for the flow of an adapted
pseudo-gradient (`TauCeti/Geometry/Manifold/Morse/Stable/Compactification.lean`). No Morse
charts, adaptedness or transversality are assumed.

It then specializes to the negative gradient flow the spaces of broken trajectories, their
boundary and their concatenation, built for any flow with a continuous strict Lyapunov function in
`SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Space`. Indexed by the critical points of `f`,
the concatenations are the composition maps
`SymplecticGeometry.negGradientBrokenTrajectorySpaceComp` of the negative gradient flow; they
adapt Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceComp` and its lemmas
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/TrajectorySpace.lean`). They are injective, and
when no level of `c` is a critical value, the boundary of the space of broken trajectories from `x`
to `y` is the union of their images over the critical points `z` with `f y < f z < f x`. These
two facts, `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp_injective` and
`SymplecticGeometry.brokenTrajectorySpaceBoundary_negGradientFlow_eq_iUnion_range`, adapt
`TauCeti.IsAdaptedPseudoGradient.injective_morseBrokenTrajectorySpaceComp` and
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary_eq_iUnion_range`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Boundary/Basic.lean`).

## Main declarations

* `SymplecticGeometry.mem_criticalPoints_left_of_mem_brokenTrajectoryRecords_negGradientFlow` and
  `SymplecticGeometry.mem_criticalPoints_right_of_mem_brokenTrajectoryRecords_negGradientFlow`:
  the start and the end of a broken trajectory are critical points.
* `SymplecticGeometry.trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords`:
  trajectories between distinct points are broken trajectories with one component.
* `SymplecticGeometry.brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords_of_forall_notMem`
  says that without a critical value strictly between `f r` and `f p`, broken trajectories from
  `p` to `r` are unbroken, for any distinct `p` and `r`.
* `SymplecticGeometry.brokenTrajectorySpaceBoundary_negGradientFlow_eq_empty_of_forall_notMem`:
  without a critical value strictly between `f y` and `f x`, the boundary of the space of broken
  trajectories from `x` to `y` is empty.
* `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp`: the composition maps of the negative
  gradient flow, indexed by critical points, with
  `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp_def`,
  `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp_assoc` and
  `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp_mem_brokenTrajectorySpaceBoundary`.
* `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp_injective`: the composition maps are
  injective.
* `SymplecticGeometry.brokenTrajectorySpaceBoundary_negGradientFlow_eq_iUnion_range`: the boundary
  is the union of the images of the composition maps.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories and their concatenation).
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

/-- **The start of a broken trajectory of the negative gradient flow is a critical point** of
`f`, whatever the levels of the record. -/
theorem mem_criticalPoints_left_of_mem_brokenTrajectoryRecords_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {w : ι → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectoryRecords f p r c) :
    p ∈ criticalPoints 𝓘(ℝ, E) f :=
  (forall_negGradientFlow_eq_self_iff g hf).1
    (Flow.apply_eq_of_mem_brokenTrajectoryRecords_left hw)

/-- **The end of a broken trajectory of the negative gradient flow is a critical point** of `f`,
whatever the levels of the record. -/
theorem mem_criticalPoints_right_of_mem_brokenTrajectoryRecords_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {w : ι → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectoryRecords f p r c) :
    r ∈ criticalPoints 𝓘(ℝ, E) f :=
  (forall_negGradientFlow_eq_self_iff g hf).1
    (Flow.apply_eq_of_mem_brokenTrajectoryRecords_right hw)

/-- **Trajectories of the negative gradient flow are broken trajectories with one component**,
between distinct points `p` and `r`. These need not be assumed critical: the ends of a trajectory
are rest points of the flow. -/
theorem trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hpr : p ≠ r) (c : ι → ℝ) :
    (negGradientFlow g hf).trajectoryRecords f p r c ⊆
      (negGradientFlow g hf).brokenTrajectoryRecords f p r c := fun w hw ↦ by
  obtain ⟨y, hy, -⟩ := Flow.mem_trajectoryRecords.1 hw
  exact Flow.trajectoryRecords_subset_brokenTrajectoryRecords (Flow.fixed_of_mem_unstableSet hy.1)
    (Flow.fixed_of_mem_stableSet hy.2) hpr c hw

/-- **Without an intermediate critical value, broken trajectories of the negative gradient flow
are unbroken.** If `p ≠ r` and no critical point of `f` takes a value strictly between `f r` and
`f p`, the records of broken trajectories from `p` to `r` are those of the trajectories from `p` to
`r`. The points `p` and `r` need not be assumed critical: when one of them is not, both sets are
empty. -/
theorem brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords_of_forall_notMem
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hpr : p ≠ r)
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∉ Ioo (f r) (f p)) (c : ι → ℝ) :
    (negGradientFlow g hf).brokenTrajectoryRecords f p r c =
      (negGradientFlow g hf).trajectoryRecords f p r c := by
  refine Subset.antisymm (fun w hw ↦ ?_)
    (trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords g hf hpr c)
  rwa [Flow.brokenTrajectoryRecords_eq_trajectoryRecords_of_forall_notMem
    (hf.continuous (n := 2)) (antitone_negGradientFlow g hf)
    (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
    (Flow.apply_eq_of_mem_brokenTrajectoryRecords_left hw)
    (Flow.apply_eq_of_mem_brokenTrajectoryRecords_right hw) hpr
    (fun y hy ↦ hcrit y ((forall_negGradientFlow_eq_self_iff g hf).1 hy)) c] at hw

/-! ### The spaces of broken trajectories of the negative gradient flow -/

section Spaces

variable {x y : M}

/-- Along a space of broken trajectories of the negative gradient flow, `f` decreases strictly
from the source to the target. -/
theorem value_lt_of_mem_brokenTrajectorySpace_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {w : c ⁻¹' Ioo (f y) (f x) → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) :
    f y < f x :=
  Flow.value_lt_of_mem_brokenTrajectorySpace (hf.continuous (n := 2))
    (antitone_negGradientFlow g hf)
    (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf) hw

/-- The space of broken trajectories of the negative gradient flow from `x` to `y` is empty when
`f x ≤ f y`. -/
theorem brokenTrajectorySpace_negGradientFlow_eq_empty_of_value_le
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hxy : f x ≤ f y) :
    (negGradientFlow g hf).brokenTrajectorySpace f c x y = ∅ :=
  Flow.brokenTrajectorySpace_eq_empty_of_value_le (hf.continuous (n := 2))
    (antitone_negGradientFlow g hf)
    (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf) hxy

/-- **Without an intermediate critical value the boundary is empty.** If no critical point of `f`
takes a value strictly between `f y` and `f x`, the boundary of the space of broken trajectories
of the negative gradient flow from `x` to `y` is empty. -/
theorem brokenTrajectorySpaceBoundary_negGradientFlow_eq_empty_of_forall_notMem
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hcrit : ∀ z ∈ criticalPoints 𝓘(ℝ, E) f, f z ∉ Ioo (f y) (f x)) :
    (negGradientFlow g hf).brokenTrajectorySpaceBoundary f c x y = ∅ :=
  Flow.brokenTrajectorySpaceBoundary_eq_empty_of_forall_notMem (hf.continuous (n := 2))
    (antitone_negGradientFlow g hf)
    (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
    fun z hz ↦ hcrit z ((forall_negGradientFlow_eq_self_iff g hf).1 hz)

/-- **Unbroken trajectories of the negative gradient flow lie in the space of broken
trajectories**: for `x ≠ y`, the records of the trajectories from `x` to `y` on the levels of `c`
strictly between `f y` and `f x` are points of the space of broken trajectories from `x` to `y`. -/
theorem trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hxy : x ≠ y) :
    (negGradientFlow g hf).trajectoryRecords f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) ⊆
      (negGradientFlow g hf).brokenTrajectorySpace f c x y := fun _ hw ↦
  Flow.mem_brokenTrajectorySpace.2
    ⟨hxy, trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords g hf hxy _ hw⟩

end Spaces

/-! ### The composition maps -/

section Comp

variable (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-- **The composition maps of the spaces of broken trajectories of the negative gradient flow**,
indexed by the critical points of `f`: concatenation at the middle critical point. No level of `c`
is a critical value. -/
noncomputable def negGradientBrokenTrajectorySpaceComp (x y z : criticalPoints 𝓘(ℝ, E) f) :
    C((negGradientFlow g hf).brokenTrajectorySpace f c x y ×
        (negGradientFlow g hf).brokenTrajectorySpace f c y z,
      (negGradientFlow g hf).brokenTrajectorySpace f c x z) :=
  Flow.brokenTrajectorySpaceConcat (hf.continuous (n := 2))
    (antitone_negGradientFlow g hf)
    (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf) fun i ↦ hc i y

/-- A composition map is the concatenation of broken trajectories of the negative gradient flow at
the middle critical point. -/
theorem negGradientBrokenTrajectorySpaceComp_def (x y z : criticalPoints 𝓘(ℝ, E) f) :
    negGradientBrokenTrajectorySpaceComp g hf hc x y z =
      Flow.brokenTrajectorySpaceConcat (hf.continuous (n := 2)) (antitone_negGradientFlow g hf)
        (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf) fun i ↦ hc i y :=
  (rfl)

/-- The record underlying a composite is the concatenation of the records. -/
@[simp]
theorem coe_negGradientBrokenTrajectorySpaceComp_apply (x y z : criticalPoints 𝓘(ℝ, E) f)
    (w : (negGradientFlow g hf).brokenTrajectorySpace f c x y ×
      (negGradientFlow g hf).brokenTrajectorySpace f c y z) :
    (negGradientBrokenTrajectorySpaceComp g hf hc x y z w : c ⁻¹' Ioo (f z) (f x) → M) =
      concatLevelRecords c (fun i ↦ hc i y) w.1.val w.2.val :=
  Flow.coe_brokenTrajectorySpaceConcat_apply _ _ _ _ w

/-- **The composition maps are associative.** -/
theorem negGradientBrokenTrajectorySpaceComp_assoc (x w z y : criticalPoints 𝓘(ℝ, E) f)
    (a : (negGradientFlow g hf).brokenTrajectorySpace f c x w)
    (b : (negGradientFlow g hf).brokenTrajectorySpace f c w z)
    (d : (negGradientFlow g hf).brokenTrajectorySpace f c z y) :
    negGradientBrokenTrajectorySpaceComp g hf hc x z y
        (negGradientBrokenTrajectorySpaceComp g hf hc x w z (a, b), d) =
      negGradientBrokenTrajectorySpaceComp g hf hc x w y
        (a, negGradientBrokenTrajectorySpaceComp g hf hc w z y (b, d)) :=
  Flow.brokenTrajectorySpaceConcat_assoc _ _ _ _ _ a b d

/-- **The composition maps take values in the boundary.** -/
theorem negGradientBrokenTrajectorySpaceComp_mem_brokenTrajectorySpaceBoundary
    (x z y : criticalPoints 𝓘(ℝ, E) f)
    (w : (negGradientFlow g hf).brokenTrajectorySpace f c x z ×
      (negGradientFlow g hf).brokenTrajectorySpace f c z y) :
    negGradientBrokenTrajectorySpaceComp g hf hc x z y w ∈
      (negGradientFlow g hf).brokenTrajectorySpaceBoundary f c x y :=
  Flow.brokenTrajectorySpaceConcat_mem_brokenTrajectorySpaceBoundary _ _ _ _ w

/-- **The composition maps are injective**: a composite at `z` is its first factor on the levels
above `f z` and its second factor on the levels below `f z`. -/
theorem negGradientBrokenTrajectorySpaceComp_injective (x z y : criticalPoints 𝓘(ℝ, E) f) :
    Function.Injective (negGradientBrokenTrajectorySpaceComp g hf hc x z y) :=
  Flow.brokenTrajectorySpaceConcat_injective _ _ _ _

/-- **The boundary of a space of broken trajectories of the negative gradient flow is the union of
the images of the composition maps.** If no level of `c` is a critical value of `f`, the boundary
of the space of broken trajectories from `x` to `y` is the union, over the critical points `z` with
`f y < f z < f x`, of the images of the composition maps at `z`. -/
theorem brokenTrajectorySpaceBoundary_negGradientFlow_eq_iUnion_range
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    (negGradientFlow g hf).brokenTrajectorySpaceBoundary f c x y =
      ⋃ (z : criticalPoints 𝓘(ℝ, E) f) (_ : f z ∈ Ioo (f y) (f x)),
        range (negGradientBrokenTrajectorySpaceComp g hf hc x z y) := by
  rw [Flow.brokenTrajectorySpaceBoundary_eq_iUnion_range (hf.continuous (n := 2))
    (antitone_negGradientFlow g hf)
    (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
    fun z hz i ↦ hc i ⟨z, (forall_negGradientFlow_eq_self_iff g hf).1 hz⟩]
  ext w
  simp only [mem_iUnion, exists_prop, Subtype.exists]
  constructor
  · rintro ⟨z, ⟨hz, hfz⟩, hw⟩
    exact ⟨z, (forall_negGradientFlow_eq_self_iff g hf).1 hz, hfz, hw⟩
  · rintro ⟨z, hz, hfz, hw⟩
    exact ⟨z, ⟨negGradientFlow_eq_self g hf hz, hfz⟩, hw⟩

end Comp

end SymplecticGeometry

end
