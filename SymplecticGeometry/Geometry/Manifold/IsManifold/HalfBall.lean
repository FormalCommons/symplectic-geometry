/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.HalfSpace
import TauCeti.Geometry.Manifold.Boundary.Charts

/-!
# Half-ball neighbourhoods of boundary points

Let `φ : M → H` be a chart of a space `M` to the closed half-space `H = {x : E | 0 ≤ f x}` cut
out by a nonzero continuous linear functional `f` on a real normed space `E`. The preimage under
`φ` of a ball of `H` that lies in the target of `φ` is a *half-ball* of `M` when its centre is on
the hyperplane `f = 0`. This file proves the topological facts about these sets that local
computations near the boundary of a manifold use, and finds such neighbourhoods inside the open
set `M° ∪ int N` of `ModelWithCorners.interiorUnionInteriorOpens`.

## Main results

* `ContinuousLinearMap.isCompact_closedBall_halfSpace`: closed balls of the half-space are
  compact when `E` is finite dimensional.
* `OpenPartialHomeomorph.isConnected_source_inter_preimage_ball_halfSpace`: the preimage of a
  ball of `H` in the target of `φ` is connected.
* `OpenPartialHomeomorph.isConnected_source_inter_preimage_ball_inter_halfSpace`: so is its trace
  on a set `S` of `M` that `φ` reads as the open half-space `f > 0`, such as the interior of `M`.
* `OpenPartialHomeomorph.isCompact_symm_image_closedBall_halfSpace` and
  `OpenPartialHomeomorph.exists_subset_symm_image_closedBall_halfSpace`: when `E` is finite
  dimensional, the preimages of closed balls `closedBall c s` with `0 ≤ s < r` are compact subsets
  of the preimage of a ball `ball c r` in the target, and every compact subset of it lies in one.
* `ModelWithCorners.interiorUnionInteriorOpens_inter_boundary_subset`: the open set
  `M° ∪ int N` meets the boundary of `M` inside `N`.
* `SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens`: in an
  `(n + 1)`-manifold with boundary `M : Type w`, every neighbourhood of a point `p` of
  `M° ∪ int N` that is not interior to `M` contains a half-ball about `p` inside `M° ∪ int N`, for
  a chart of `M` read in the half-space of `ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))` cut out
  by the first coordinate. In that chart a point is interior to `M` exactly when its first
  coordinate is positive (Tau Ceti's
  `TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff`).

## References

These are standard facts on manifolds with boundary.

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Chapter 1
-/

public section

open Set Metric Topology

/-! ### Half-balls of a chart to a half-space -/

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed ball of the closed half-space `{x | 0 ≤ f x}` of a continuous linear functional `f`
on a finite-dimensional real normed space is compact. -/
theorem isCompact_closedBall_halfSpace (f : StrongDual ℝ E) (c : {x : E | 0 ≤ f x}) (r : ℝ) :
    IsCompact (closedBall c r) := by
  rw [← Subtype.preimage_closedBall]
  exact (isClosed_le continuous_const f.continuous).isClosedEmbedding_subtypeVal
    |>.isCompact_preimage (isCompact_closedBall _ _)

end ContinuousLinearMap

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

/-- For a chart `φ : M → {x | 0 ≤ f x}`, with `E` finite dimensional, the preimage under `φ` of
a closed ball of the half-space that lies in the target of `φ` is compact. -/
theorem isCompact_symm_image_closedBall_halfSpace [FiniteDimensional ℝ E]
    (hc : closedBall c r ⊆ φ.target) : IsCompact (φ.symm '' closedBall c r) :=
  (f.isCompact_closedBall_halfSpace c r).image_of_continuousOn (φ.continuousOn_symm.mono hc)

/-- Let `φ : M → {x | 0 ≤ f x}` be a chart, with `E` finite dimensional, let `r > 0` with
`ball c r` in the target of `φ`, and let `L` be a compact subset of the half-ball
`φ.source ∩ φ ⁻¹' ball c r`. Then `L` lies in the preimage of a smaller closed ball, which lies in
the half-ball: there is `0 ≤ s < r` with `L ⊆ φ.symm '' closedBall c s`. Together with
`OpenPartialHomeomorph.isCompact_symm_image_closedBall_halfSpace`, the preimages of the closed
balls `closedBall c s`, `0 ≤ s < r`, are compact subsets of the half-ball, cofinal among all of
its compact subsets. -/
theorem exists_subset_symm_image_closedBall_halfSpace [FiniteDimensional ℝ E] (hr : 0 < r)
    (hc : ball c r ⊆ φ.target) {L : Set M} (hL : IsCompact L)
    (hLc : L ⊆ φ.source ∩ φ ⁻¹' ball c r) :
    ∃ s, 0 ≤ s ∧ s < r ∧ L ⊆ φ.symm '' closedBall c s ∧
      φ.symm '' closedBall c s ⊆ φ.source ∩ φ ⁻¹' ball c r := by
  have hLφ : IsCompact (Subtype.val '' (φ '' L)) :=
    ((hL.image_of_continuousOn (φ.continuousOn.mono fun _ hy ↦ (hLc hy).1)).image
      continuous_subtypeVal)
  have hLb : Subtype.val '' (φ '' L) ⊆ ball (c : E) r := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (hLc hy).2
  obtain ⟨s, hsr, hs⟩ := exists_lt_subset_ball hLφ.isClosed hLb
  have hsub : closedBall c (max s 0) ⊆ ball c r := closedBall_subset_ball (max_lt hsr hr)
  refine ⟨max s 0, le_max_right _ _, max_lt hsr hr, fun y hy ↦ ⟨φ y, ?_, φ.left_inv (hLc hy).1⟩,
    ?_⟩
  · exact closedBall_subset_closedBall (le_max_left _ _)
      (ball_subset_closedBall (hs ⟨φ y, ⟨y, hy, rfl⟩, rfl⟩))
  · rw [← φ.symm_image_eq_source_inter_preimage hc]
    exact image_mono hsub

end OpenPartialHomeomorph

/-! ### The boundary part of `M° ∪ int N` -/

namespace ModelWithCorners

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [FiniteDimensional 𝕜 E]

/-- The open set `I.interiorUnionInteriorOpens M N` meets the boundary of `M` inside `N`: its
boundary points are those of the interior of `N ∩ ∂M` in `∂M`. -/
theorem interiorUnionInteriorOpens_inter_boundary_subset (N : Set M) :
    (I.interiorUnionInteriorOpens M N : Set M) ∩ I.boundary M ⊆ N := by
  rintro x ⟨hx, hb⟩
  rcases (mem_interiorUnionInteriorOpens_iff.1 hx) with hx | ⟨y, hy, rfl⟩
  · exact (disjoint_left.1 disjoint_interior_boundary hx hb).elim
  · exact interior_subset (s := ((↑) : I.boundary M → M) ⁻¹' N) hy

end ModelWithCorners

/-! ### Half-balls in `M° ∪ int N` -/

namespace SymplecticGeometry

open scoped Manifold

universe w

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- **Half-ball neighbourhoods in `M° ∪ int N`.** Let `M` be an `(n + 1)`-manifold with
boundary, `N ⊆ M`, `W = M° ∪ int N` the open set `(𝓡∂ (n + 1)).interiorUnionInteriorOpens M N`,
and `p ∈ W` a point that is not interior to `M`. For every neighbourhood `V` of `p` there are a
chart `φ` of `M` at `p` to the half-space `{x | 0 ≤ x.down 0}` of
`ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))` and a radius `r > 0` such that `φ` sends `p` to the
boundary hyperplane, the closed ball of radius `r` about `φ p` lies in the target of `φ`, a point
of the source of `φ` is interior to `M` exactly when `φ` sends it to the open half-space, and the
half-ball `φ.source ∩ φ ⁻¹' ball (φ p) r` lies in `V ∩ W`.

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
      φ.source ∩ φ ⁻¹' ball (φ p) r ⊆ V ∩ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N := by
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
  -- The preimage of `V ∩ W` under `φ.symm` is a neighbourhood of `φ p` in the target.
  have hVW : V ∩ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N ∈ 𝓝 p :=
    Filter.inter_mem hV (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N).isOpen.mem_nhds hp)
  have hnhds : φ.target ∩ φ.symm ⁻¹' (V ∩ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N) ∈
      𝓝 (φ p) := Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source hpφ))
    ((φ.continuousAt_symm (φ.map_source hpφ)).preimage_mem_nhds (by rwa [φ.left_inv hpφ]))
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  refine ⟨φ, r, hr, hpφ, hp0, fun z hz ↦ (hrs hz).1, hint, fun y ⟨hy, hyb⟩ ↦ ?_⟩
  have h := (hrs (ball_subset_closedBall hyb)).2
  rwa [mem_preimage, φ.left_inv hy] at h

end SymplecticGeometry

end
