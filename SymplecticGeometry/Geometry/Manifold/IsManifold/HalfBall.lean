/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ProjKerAlong
public import TauCeti.Topology.OpenPartialHomeomorph.Ball
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.HalfSpace
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Half-ball neighbourhoods of boundary points

Let `φ : M → H` be a chart of a space `M` to the closed half-space `H = {x : E | 0 ≤ f x}` cut
out by a nonzero continuous linear functional `f` on a real normed space `E`. The preimage under
`φ` of a ball of `H` that lies in the target of `φ` is a *half-ball* of `M` when its centre is on
the hyperplane `f = 0`. This file proves the topological facts about these sets that local
computations near the boundary of a manifold use, and finds such neighbourhoods inside the open
set `M° ∪ int N` of `ModelWithCorners.interiorUnionInteriorOpens`.

## Main results

* `OpenPartialHomeomorph.isConnected_source_inter_preimage_ball_halfSpace`: the preimage of a
  ball of `H` in the target of `φ` is connected.
* `OpenPartialHomeomorph.isConnected_source_inter_preimage_ball_inter_halfSpace`: so is its trace
  on a set `S` of `M` that `φ` reads as the open half-space `f > 0`, such as the interior of `M`.
* `OpenPartialHomeomorph.isCompact_symm_image_closedBall_halfSpace` and
  `OpenPartialHomeomorph.exists_subset_symm_image_closedBall_halfSpace`: when `E` is proper,
  such as a finite-dimensional space, the preimages of closed balls `closedBall c s` with
  `0 ≤ s < r` are compact subsets of the preimage of a ball `ball c r` in the target, and every
  compact subset of it lies in one.
  `OpenPartialHomeomorph.exists_subset_symm_image_closedBall_inter_halfSpace`: a compact subset
  that `φ` sends into `f > 0` lies in the preimage of `closedBall c s ∩ {x | ε ≤ f x}` for some
  `s < r` and `ε > 0`.
* `OpenPartialHomeomorph.halfBallKerChart`: if the points of a set `N` in a half-ball are those
  that `φ` sends to the hyperplane `f = 0`, then `φ` restricts to a chart of `N` to `ker f` on
  that half-ball, built by Tau Ceti's `OpenPartialHomeomorph.subtypeCoord` with the projection
  `ContinuousLinearMap.projKerAlong`. In this chart the trace on `N` of a closed half-ball is a
  closed ball (`OpenPartialHomeomorph.halfBallKerChart_symm_image_closedBall`).
* `SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens`: in an
  `(n + 1)`-manifold with boundary `M : Type w`, every neighbourhood of a point `p` of
  `M° ∪ int N` that is not interior to `M` contains a half-ball about `p` inside `M° ∪ int N`,
  Tau Ceti's `OpenPartialHomeomorph.chartBall`, for a chart of `M` read in the half-space of
  `ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))` cut out by the first coordinate.
  In that chart a point is interior to `M` exactly when its first coordinate is positive (Tau
  Ceti's `TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff`).
* `OpenPartialHomeomorph.mem_iff_apply_eq_zero_of_mem_chartBall`: for a chart `φ` to `{x | 0 ≤ f x}`
  of a manifold over any finite-dimensional model that reads the interior points as those with
  `f > 0`, a half-ball of `φ` inside `M° ∪ int N`, as above, and a set `N` of boundary points,
  the points of `N` in the half-ball are those that `φ` sends to the hyperplane `f = 0`, which is
  what `OpenPartialHomeomorph.halfBallKerChart` asks of `N`. It rests on
  `OpenPartialHomeomorph.mem_boundary_iff_apply_eq_zero`: such a chart reads the boundary points
  in its source as those on the hyperplane.

The chart `halfBallKerChart` follows Tau Ceti's
`OpenPartialHomeomorph.hyperplaneChart`, which restricts a chart to `EuclideanHalfSpace (n + 1) × F`
to the set it reads as the hyperplane by `OpenPartialHomeomorph.subtypeCoord`. Here the chart takes
values in the half-space of a functional, it is first restricted to a half-ball, and the hyperplane
is `ker f`.

## References

These are standard facts on manifolds with boundary.

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Chapter 1
-/

public section

open Set Metric Topology

/-! ### Half-balls of a chart to a half-space -/

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : StrongDual ℝ E}
  {M : Type*} [TopologicalSpace M] (φ : OpenPartialHomeomorph M {x : E | 0 ≤ f x})
  {c : {x : E | 0 ≤ f x}} {r : ℝ}

/-- The preimage under a chart `φ : M → {x | 0 ≤ f x}` of a ball of the half-space that lies in
the target of `φ` is connected: it is the image under `φ.symm` of the ball, which is convex in
`E`. -/
theorem isConnected_source_inter_preimage_ball_halfSpace (hr : 0 < r)
    (hc : ball c r ⊆ φ.target) : IsConnected (φ.source ∩ φ ⁻¹' ball c r) := by
  rw [← φ.symm_image_eq_source_inter_preimage hc]
  refine IsConnected.image ⟨⟨c, mem_ball_self hr⟩, ?_⟩ _ (φ.continuousOn_symm.mono hc)
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_ball]
  exact ((convex_ball _ _).inter (convex_halfSpace_ge f.toLinearMap.isLinear 0)).isPreconnected

/-- Let `φ : M → {x | 0 ≤ f x}` be a chart, with `f ≠ 0`, and let `S` be a set of points of `M`
which, on the source of `φ`, are those that `φ` sends to the open half-space `f > 0`, such as the
interior of a manifold with boundary. Then the trace on `S` of the preimage of a ball of the
half-space that lies in the target of `φ` is connected; in particular it is nonempty. -/
theorem isConnected_source_inter_preimage_ball_inter_halfSpace (hf : f ≠ 0) (hr : 0 < r)
    (hc : ball c r ⊆ φ.target) {S : Set M} (hS : ∀ y ∈ φ.source, y ∈ S ↔ 0 < f (φ y)) :
    IsConnected (φ.source ∩ φ ⁻¹' ball c r ∩ S) := by
  set T : Set {x : E | 0 ≤ f x} := ball c r ∩ {x | 0 < f x}
  have hT : φ.source ∩ φ ⁻¹' ball c r ∩ S = φ.symm '' T := by
    rw [φ.symm_image_eq_source_inter_preimage (inter_subset_left.trans hc)]
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨⟨hy, hyb⟩, hyS⟩ ↦ ⟨hy, hyb, (hS y hy).1 hyS⟩,
      fun ⟨hy, hyb, hyf⟩ ↦ ⟨⟨hy, hyb⟩, (hS y hy).2 hyf⟩⟩
  have hTE : Subtype.val '' T = ball (c : E) r ∩ {x | 0 < f x} := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_ball, mem_ofPred_eq, T]
    constructor
    · rintro ⟨y, ⟨hyb, hyf⟩, rfl⟩
      exact ⟨hyb, hyf⟩
    · intro ⟨hyb, hyf⟩
      exact ⟨⟨y, hyf.le⟩, ⟨hyb, hyf⟩, rfl⟩
  rw [hT]
  refine IsConnected.image ?_ _ (φ.continuousOn_symm.mono (inter_subset_left.trans hc))
  have hcl : (c : E) ∈ closure {x : E | 0 < f x} := by
    rw [f.closure_setOfPred_pos hf]
    exact c.property
  obtain ⟨y, hy, hyc⟩ := Metric.mem_closure_iff.1 hcl r hr
  refine ⟨⟨⟨y, (show 0 < f y from hy).le⟩, by rwa [mem_ball, Subtype.dist_eq, dist_comm], hy⟩, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image, hTE]
  exact ((convex_ball _ _).inter (convex_halfSpace_gt f.toLinearMap.isLinear 0)).isPreconnected

/-- For a chart `φ : M → {x | 0 ≤ f x}`, with `E` proper, such as a finite-dimensional space, the
preimage under `φ` of a closed ball of the half-space that lies in the target of `φ` is compact. -/
theorem isCompact_symm_image_closedBall_halfSpace [ProperSpace E]
    (hc : closedBall c r ⊆ φ.target) : IsCompact (φ.symm '' closedBall c r) :=
  (isCompact_closedBall c r).image_of_continuousOn (φ.continuousOn_symm.mono hc)

/-- Let `φ : M → {x | 0 ≤ f x}` be a chart, with `E` proper, let `r > 0` with
`ball c r` in the target of `φ`, and let `L` be a compact subset of the half-ball
`φ.source ∩ φ ⁻¹' ball c r`. Then `L` lies in the preimage of a smaller closed ball, which lies in
the half-ball: there is `0 ≤ s < r` with `L ⊆ φ.symm '' closedBall c s`. Together with
`OpenPartialHomeomorph.isCompact_symm_image_closedBall_halfSpace`, the preimages of the closed
balls `closedBall c s`, `0 ≤ s < r`, are compact subsets of the half-ball, cofinal among all of
its compact subsets. -/
theorem exists_subset_symm_image_closedBall_halfSpace [ProperSpace E] (hr : 0 < r)
    (hc : ball c r ⊆ φ.target) {L : Set M} (hL : IsCompact L)
    (hLc : L ⊆ φ.source ∩ φ ⁻¹' ball c r) :
    ∃ s, 0 ≤ s ∧ s < r ∧ L ⊆ φ.symm '' closedBall c s ∧
      φ.symm '' closedBall c s ⊆ φ.source ∩ φ ⁻¹' ball c r := by
  have hLφ : IsCompact (φ '' L) :=
    hL.image_of_continuousOn (φ.continuousOn.mono fun _ hy ↦ (hLc hy).1)
  obtain ⟨s, hsr, hs⟩ :=
    exists_lt_subset_ball hLφ.isClosed (image_subset_iff.2 fun y hy ↦ (hLc hy).2)
  refine ⟨max s 0, le_max_right _ _, max_lt hsr hr, fun y hy ↦ ⟨φ y, ?_, φ.left_inv (hLc hy).1⟩,
    ?_⟩
  · exact closedBall_subset_closedBall (le_max_left _ _)
      (ball_subset_closedBall (hs (mem_image_of_mem φ hy)))
  · rw [← φ.symm_image_eq_source_inter_preimage hc]
    exact image_mono (closedBall_subset_ball (max_lt hsr hr))

/-- Let `φ : M → {x | 0 ≤ f x}` be a chart, with `E` proper, let `r > 0` with `ball c r` in the
target of `φ`, and let `L` be a compact subset of the half-ball `φ.source ∩ φ ⁻¹' ball c r` that
`φ` sends into the open half-space `f > 0`. Then `L` lies in the preimage of the part
`closedBall c s ∩ {x | ε ≤ f x}` of a smaller closed ball, for some `0 ≤ s < r` and `ε > 0`. -/
theorem exists_subset_symm_image_closedBall_inter_halfSpace [ProperSpace E] (hr : 0 < r)
    (hc : ball c r ⊆ φ.target) {L : Set M} (hL : IsCompact L)
    (hLc : L ⊆ φ.source ∩ φ ⁻¹' ball c r) (hLf : ∀ y ∈ L, 0 < f (φ y)) :
    ∃ s ε, 0 ≤ s ∧ s < r ∧ 0 < ε ∧
      L ⊆ φ.symm '' (closedBall c s ∩ {x : {x : E | 0 ≤ f x} | ε ≤ f x}) := by
  obtain ⟨s, hs0, hsr, hLs, -⟩ := φ.exists_subset_symm_image_closedBall_halfSpace hr hc hL hLc
  have hLφ : IsCompact (φ '' L) :=
    hL.image_of_continuousOn (φ.continuousOn.mono fun _ hy ↦ (hLc hy).1)
  obtain ⟨ε, hε, hεL⟩ := hLφ.exists_forall_le' (f := fun x : {x : E | 0 ≤ f x} ↦ f x)
    (f.continuous.comp continuous_subtypeVal).continuousOn
    (by rintro _ ⟨y, hy, rfl⟩; exact hLf y hy)
  refine ⟨s, ε, hs0, hsr, hε, fun y hy ↦ ⟨φ y, ⟨?_, hεL _ (mem_image_of_mem φ hy)⟩,
    φ.left_inv (hLc hy).1⟩⟩
  obtain ⟨x, hx, rfl⟩ := hLs hy
  rwa [φ.right_inv (hc (closedBall_subset_ball hsr hx))]

/-- `φ` restricted to the half-ball `φ.source ∩ φ ⁻¹' ball c r`. -/
private theorem trans_ofSet_ball_source :
    (φ.trans (ofSet (ball c r) isOpen_ball)).source = φ.source ∩ φ ⁻¹' ball c r := by
  simp

private theorem trans_ofSet_ball_target (hcφ : ball c r ⊆ φ.target) :
    (φ.trans (ofSet (ball c r) isOpen_ball)).target = ball c r := by
  simp only [trans_target, ofSet_target, ofSet_symm]
  exact inter_eq_left.2 hcφ

/-- The inclusion of the hyperplane `ker f` in the half-space `{x | 0 ≤ f x}`. -/
private def kerToHalfSpace (z : LinearMap.ker (f : E →ₗ[ℝ] ℝ)) : {x : E | 0 ≤ f x} :=
  ⟨z, (LinearMap.mem_ker.1 z.property).ge⟩

private theorem continuous_kerToHalfSpace :
    Continuous (kerToHalfSpace : LinearMap.ker (f : E →ₗ[ℝ] ℝ) → {x : E | 0 ≤ f x}) :=
  continuous_subtypeVal.subtype_mk _

variable {φ} in
private theorem symm_kerToHalfSpace_mem (hcφ : ball c r ⊆ φ.target) {N : Set M}
    (hN : ∀ y ∈ φ.source ∩ φ ⁻¹' ball c r, y ∈ N ↔ f (φ y) = 0)
    {z : LinearMap.ker (f : E →ₗ[ℝ] ℝ)}
    (hz : kerToHalfSpace z ∈ (φ.trans (ofSet (ball c r) isOpen_ball)).target) :
    (φ.trans (ofSet (ball c r) isOpen_ball)).symm (kerToHalfSpace z) ∈ N := by
  rw [trans_ofSet_ball_target φ hcφ] at hz
  have hzt : kerToHalfSpace z ∈ φ.target := hcφ hz
  refine (hN _ ⟨φ.map_target hzt, by rw [mem_preimage, φ.right_inv hzt]; exact hz⟩).2 ?_
  rw [φ.right_inv hzt]
  exact LinearMap.mem_ker.1 z.property

variable {φ} in
private theorem kerToHalfSpace_projKerAlong_of_mem {N : Set M}
    (hN : ∀ y ∈ φ.source ∩ φ ⁻¹' ball c r, y ∈ N ↔ f (φ y) = 0) {v : E} (hv : f v ≠ 0) {y : M}
    (hy : y ∈ (φ.trans (ofSet (ball c r) isOpen_ball)).source) (hyN : y ∈ N) :
    kerToHalfSpace (f.projKerAlong v hv (φ.trans (ofSet (ball c r) isOpen_ball) y)) =
      φ.trans (ofSet (ball c r) isOpen_ball) y := by
  rw [trans_ofSet_ball_source] at hy
  ext1
  simp [kerToHalfSpace, (hN y hy).1 hyN]

/-- **The boundary trace of a half-ball, as a chart to the hyperplane.** Let
`φ : M → {x | 0 ≤ f x}` be a chart with `ball c r` in its target, and let `N ⊆ M` be a set whose
points in the half-ball `φ.source ∩ φ ⁻¹' ball c r` are those that `φ` sends to the hyperplane
`f = 0`. Then `φ` restricts to a chart of `N` to `ker f`: read a point of `N` in the half-ball
through `φ`, and project it to `ker f` along a vector `v` with `f v ≠ 0`, which does not move it.
The point `x` only witnesses that `N` is nonempty. -/
noncomputable def halfBallKerChart (hcφ : ball c r ⊆ φ.target) {N : Set M}
    (hN : ∀ y ∈ φ.source ∩ φ ⁻¹' ball c r, y ∈ N ↔ f (φ y) = 0) (x : N) (v : E) (hv : f v ≠ 0) :
    OpenPartialHomeomorph N (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) :=
  (φ.trans (ofSet (ball c r) isOpen_ball)).subtypeCoord N ⟨x⟩ kerToHalfSpace
    (fun x ↦ f.projKerAlong v hv x) (symm_kerToHalfSpace_mem hcφ hN)
    (kerToHalfSpace_projKerAlong_of_mem hN hv) (fun z _ ↦ by simp [kerToHalfSpace])
    continuous_kerToHalfSpace
    ((f.projKerAlong v hv).continuous.comp continuous_subtypeVal).continuousOn

variable (hcφ : ball c r ⊆ φ.target) {N : Set M}
  (hN : ∀ y ∈ φ.source ∩ φ ⁻¹' ball c r, y ∈ N ↔ f (φ y) = 0) (x : N) {v : E} (hv : f v ≠ 0)

/-- The source of `φ.halfBallKerChart` is the trace of the half-ball on `N`. -/
@[simp]
theorem halfBallKerChart_source :
    (φ.halfBallKerChart hcφ hN x v hv).source = Subtype.val ⁻¹' (φ.source ∩ φ ⁻¹' ball c r) := by
  unfold halfBallKerChart
  exact (subtypeCoord_source ..).trans (by rw [trans_ofSet_ball_source])

/-- The target of `φ.halfBallKerChart` is the set of points of `ker f` at distance less than `r`
from `c`. -/
@[simp]
theorem halfBallKerChart_target :
    (φ.halfBallKerChart hcφ hN x v hv).target = Subtype.val ⁻¹' ball (c : E) r := by
  unfold halfBallKerChart
  refine (subtypeCoord_target ..).trans ?_
  rw [trans_ofSet_ball_target φ hcφ]
  ext z
  simp [kerToHalfSpace, Subtype.dist_eq]

/-- `φ.halfBallKerChart` reads a point through `φ` and projects it to `ker f` along `v`. -/
@[simp]
theorem halfBallKerChart_apply (y : N) :
    φ.halfBallKerChart hcφ hN x v hv y = f.projKerAlong v hv (φ y) := by
  unfold halfBallKerChart
  exact (subtypeCoord_apply ..).trans (by simp)

/-- On its source, `φ.halfBallKerChart` agrees with `φ`. -/
theorem coe_halfBallKerChart_apply {y : N} (hy : (y : M) ∈ φ.source ∩ φ ⁻¹' ball c r) :
    (φ.halfBallKerChart hcφ hN x v hv y : E) = φ y := by
  rw [halfBallKerChart_apply, ContinuousLinearMap.coe_projKerAlong_apply, (hN y hy).1 y.property,
    zero_div, zero_smul, sub_zero]

/-- On its target, the inverse of `φ.halfBallKerChart` is the inverse of `φ`. -/
theorem coe_halfBallKerChart_symm_apply {z : LinearMap.ker (f : E →ₗ[ℝ] ℝ)}
    (hz : (z : E) ∈ ball (c : E) r) :
    ((φ.halfBallKerChart hcφ hN x v hv).symm z : M) =
      φ.symm ⟨z, (LinearMap.mem_ker.1 z.property).ge⟩ := by
  have hz' : kerToHalfSpace z ∈ (φ.trans (ofSet (ball c r) isOpen_ball)).target := by
    rw [trans_ofSet_ball_target φ hcφ, mem_ball, Subtype.dist_eq]
    exact hz
  unfold halfBallKerChart
  exact (coe_subtypeCoord_symm_apply (hz := hz') ..).trans (by simp [kerToHalfSpace])

/-- In `φ.halfBallKerChart`, the trace on `N` of the preimage under `φ` of a closed ball about
the image of a point `q` of `N` in the half-ball, inside `ball c r`, is the closed ball of `ker f`
about the image of `q`. -/
theorem halfBallKerChart_symm_image_closedBall {q : N}
    (hq : (q : M) ∈ φ.source ∩ φ ⁻¹' ball c r) {s : ℝ} (hs : closedBall (φ q) s ⊆ ball c r) :
    (φ.halfBallKerChart hcφ hN x v hv).symm ''
        closedBall (φ.halfBallKerChart hcφ hN x v hv q) s =
      Subtype.val ⁻¹' (φ.symm '' closedBall (φ q) s) := by
  set ψ := φ.halfBallKerChart hcφ hN x v hv
  have hdist {y : N} (hy : (y : M) ∈ φ.source ∩ φ ⁻¹' ball c r)
      (z : LinearMap.ker (f : E →ₗ[ℝ] ℝ)) : dist z (ψ y) = dist (z : E) (φ y) := by
    rw [Subtype.dist_eq, coe_halfBallKerChart_apply φ hcφ hN x hv hy]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzs : (⟨z, (LinearMap.mem_ker.1 z.property).ge⟩ : {x : E | 0 ≤ f x}) ∈
        closedBall (φ q) s := by
      rw [mem_closedBall, Subtype.dist_eq, ← hdist hq]
      exact hz
    have hzc : (z : E) ∈ ball (c : E) r := by
      have := hs hzs
      rwa [mem_ball, Subtype.dist_eq] at this
    exact ⟨_, hzs, (coe_halfBallKerChart_symm_apply φ hcφ hN x hv hzc).symm⟩
  · rintro ⟨w, hw, hwy⟩
    have hwc := hs hw
    have hwt : w ∈ φ.target := hcφ hwc
    have hy : (y : M) ∈ φ.source ∩ φ ⁻¹' ball c r := by
      rw [← hwy]
      exact ⟨φ.map_target hwt, by rwa [mem_preimage, φ.right_inv hwt]⟩
    have hyψ : y ∈ ψ.source := by rwa [halfBallKerChart_source]
    refine ⟨ψ y, ?_, ψ.left_inv hyψ⟩
    rw [mem_closedBall, hdist hq, coe_halfBallKerChart_apply φ hcφ hN x hv hy, ← hwy,
      φ.right_inv hwt, ← Subtype.dist_eq]
    exact hw

end OpenPartialHomeomorph

/-! ### Half-balls in `M° ∪ int N` -/

namespace SymplecticGeometry

open scoped Manifold

universe w

section EuclideanHalfSpace

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- **Half-ball neighbourhoods in `M° ∪ int N`.** Let `M` be an `(n + 1)`-manifold with
boundary, `N ⊆ M`, `W = M° ∪ int N` the open set `(𝓡∂ (n + 1)).interiorUnionInteriorOpens M N`,
and `p ∈ W` a point that is not interior to `M`. For every neighbourhood `V` of `p` there are a
chart `φ` of `M` at `p` to the half-space `{x | 0 ≤ x.down 0}` of
`ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))` and a radius `r > 0` such that `φ` sends `p` to the
boundary hyperplane, the closed ball of radius `r` about `φ p` lies in the target of `φ`, a point
of the source of `φ` is interior to `M` exactly when `φ` sends it to the open half-space, and the
half-ball `φ.chartBall p r = φ.source ∩ φ ⁻¹' ball (φ p) r` lies in `V ∩ W`.

This half-ball is open, meets `∂M` inside `N`
(`ModelWithCorners.interiorUnionInteriorOpens_inter_boundary_subset`), and it and its trace on the
interior of `M` are connected
(`OpenPartialHomeomorph.isConnected_source_inter_preimage_ball_halfSpace`,
`OpenPartialHomeomorph.isConnected_source_inter_preimage_ball_inter_halfSpace`). -/
theorem exists_halfBall_subset_interiorUnionInteriorOpens {N : Set M} {p : M}
    (hp : p ∈ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N)
    (hpi : p ∉ (𝓡∂ (n + 1)).interior M) {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ (φ : OpenPartialHomeomorph M {x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) |
        0 ≤ euclideanHalfSpaceFunctional (n + 1) x}) (r : ℝ),
      0 < r ∧ p ∈ φ.source ∧ euclideanHalfSpaceFunctional (n + 1) (φ p) = 0 ∧
      closedBall (φ p) r ⊆ φ.target ∧
      (∀ y ∈ φ.source,
        y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < euclideanHalfSpaceFunctional (n + 1) (φ y)) ∧
      φ.chartBall p r ⊆ V ∩ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N := by
  let φ := @chartAt _ _ M _ (chartedSpaceHalfSpace.{w} (n + 1) M) p
  have hφ (y : M) : euclideanHalfSpaceFunctional (n + 1) (φ y) =
      (chartAt (EuclideanHalfSpace (n + 1)) p y).val 0 := by
    rw [euclideanHalfSpaceFunctional_apply, chartedSpaceHalfSpace_chartAt_apply]
  have hsrc : φ.source = (chartAt (EuclideanHalfSpace (n + 1)) p).source :=
    chartedSpaceHalfSpace_chartAt_source p
  have hpφ : p ∈ φ.source := hsrc ▸ mem_chart_source _ p
  have hint (y) (hy : y ∈ φ.source) :
      y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < euclideanHalfSpaceFunctional (n + 1) (φ y) := by
    rw [hφ]
    exact TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff (hsrc ▸ hy)
  have hp0 : euclideanHalfSpaceFunctional (n + 1) (φ p) = 0 :=
    ((φ p).property.eq_or_lt.resolve_right fun h ↦ hpi ((hint p hpφ).2 h)).symm
  have hVW : V ∩ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N ∈ 𝓝 p :=
    Filter.inter_mem hV (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N).isOpen.mem_nhds hp)
  obtain ⟨r, hr, hrt, hrB, -⟩ := φ.exists_symm_image_closedBall_subset hpφ hVW
  refine ⟨φ, r, hr, hpφ, hp0, hrt, hint, ?_⟩
  intro y hy
  rw [φ.mem_chartBall] at hy
  exact hrB ⟨φ y, ball_subset_closedBall hy.2, φ.left_inv hy.1⟩

end EuclideanHalfSpace

end SymplecticGeometry

/-! ### The boundary trace of a half-ball -/

namespace OpenPartialHomeomorph

section BoundaryTrace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E' H : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : StrongDual ℝ E}

/-- Let `φ : M → {x | 0 ≤ f x}` be a chart that reads the interior points of `M` in its source as
the points sent to the open half-space `f > 0`. Then a point of the source of `φ` is a boundary
point of `M` exactly when `φ` sends it to the hyperplane `f = 0`. -/
theorem mem_boundary_iff_apply_eq_zero (φ : OpenPartialHomeomorph M {x : E | 0 ≤ f x})
    (hint : ∀ y ∈ φ.source, y ∈ I.interior M ↔ 0 < f (φ y)) {y : M}
    (hy : y ∈ φ.source) : y ∈ I.boundary M ↔ f (φ y) = 0 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, hint y hy, not_lt]
  exact ⟨fun h ↦ le_antisymm h (φ y).property, fun h ↦ h.le⟩

/-- **The boundary trace of a half-ball in `M° ∪ int N`.** Let `N` be a set of boundary points of
`M`, and `φ : M → {x | 0 ≤ f x}` a chart that reads the interior points of `M` in its source as
the points sent to `f > 0`, with a half-ball `φ.chartBall p r` inside `M° ∪ int N`, as
`SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens` gives. Then a point of the
half-ball lies in `N` exactly when `φ` sends it to the hyperplane `f = 0`. -/
theorem mem_iff_apply_eq_zero_of_mem_chartBall [FiniteDimensional 𝕜 E']
    (φ : OpenPartialHomeomorph M {x : E | 0 ≤ f x})
    (hint : ∀ y ∈ φ.source, y ∈ I.interior M ↔ 0 < f (φ y)) {N : Set M}
    (hN : N ⊆ I.boundary M) {p : M} {r : ℝ}
    (hW : φ.chartBall p r ⊆ I.interiorUnionInteriorOpens M N) {y : M}
    (hy : y ∈ φ.chartBall p r) : y ∈ N ↔ f (φ y) = 0 := by
  rw [← φ.mem_boundary_iff_apply_eq_zero hint (φ.mem_chartBall.1 hy).1]
  exact ⟨fun h ↦ hN h, fun h ↦ I.interiorUnionInteriorOpens_inter_boundary_subset N ⟨hW hy, h⟩⟩

end BoundaryTrace

end OpenPartialHomeomorph

end
