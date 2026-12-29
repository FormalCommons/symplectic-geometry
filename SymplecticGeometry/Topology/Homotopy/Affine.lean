/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Topology.Homotopy.Affine

/-!
# Straight-line homotopies inside a subset and in a chart

Mathlib's `ContinuousMap.Homotopy.affine f g` is the straight-line homotopy
`(t, x) ↦ AffineMap.lineMap (f x) (g x) t` between two continuous maps into a real topological
vector space `E`. This file restricts it to maps into a subset `s` of `E`: if each segment from
`f x` to `g x` lies in `s`, the same formula is a homotopy of maps into `↥s`. For a convex set `s`
this is Tau Ceti's `ContinuousMap.Homotopy.affineOfConvex`.

It also reads it through a chart: for an open partial homeomorphism `e : M → V` into a real
topological vector space and a convex set `s ⊆ e.target`, two maps `f g : X → M` whose chart
values lie in `s` are homotopic through
`(t, x) ↦ e.symm (AffineMap.lineMap (e (f x)) (e (g x)) t)`.
When `V` is a normed space, the homotopy stays in the chart within `dist (e (f x)) (e (g x))` of
`e (g x)`, by Tau Ceti's `ContinuousMap.Homotopy.dist_affine_apply_right_le`.

## Main definitions

* `ContinuousMap.Homotopy.affineOfSegmentSubset`: the straight-line homotopy between two maps
  `X → ↥s` whose segments lie in `s`.
* `OpenPartialHomeomorph.convexHomotopy`: the straight-line homotopy in a chart between two maps
  whose chart values lie in a convex subset of the target.
-/

public section

open Set

namespace ContinuousMap.Homotopy

variable {X E : Type*} [TopologicalSpace X]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E] {s : Set E}

/-- The straight-line homotopy `(t, x) ↦ AffineMap.lineMap (f x) (g x) t` between two continuous
maps `f g : X → ↥s`, for a subset `s` that contains each segment from `f x` to `g x`. -/
noncomputable def affineOfSegmentSubset (f g : C(X, s))
    (h : ∀ x, segment ℝ (f x : E) (g x) ⊆ s) : f.Homotopy g where
  toFun p := ⟨affine ((ContinuousMap.subtypeVal s).comp f) ((ContinuousMap.subtypeVal s).comp g) p,
    h p.2 <| by simpa using lineMap_mem_segment ℝ (f p.2 : E) (g p.2) p.1.property⟩
  continuous_toFun := (affine _ _).continuous.subtype_mk _
  map_zero_left x := Subtype.ext <| apply_zero (affine _ _) x
  map_one_left x := Subtype.ext <| apply_one (affine _ _) x

/-- The value of `affineOfSegmentSubset f g h` at `(t, x)`, as a point of `E`, is
`AffineMap.lineMap (f x) (g x) t`. -/
@[simp]
theorem coe_affineOfSegmentSubset_apply (f g : C(X, s)) (h : ∀ x, segment ℝ (f x : E) (g x) ⊆ s)
    (p : unitInterval × X) :
    (affineOfSegmentSubset f g h p : E) = AffineMap.lineMap (f p.2 : E) (g p.2) (p.1 : ℝ) :=
  affine_apply _ _ p

end ContinuousMap.Homotopy

namespace OpenPartialHomeomorph

variable {X M V : Type*} [TopologicalSpace X] [TopologicalSpace M]

section TopologicalVectorSpace

variable [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℝ V]
  [ContinuousSMul ℝ V] (e : OpenPartialHomeomorph M V) {s : Set V} (hs : Convex ℝ s)
  (hse : s ⊆ e.target) {f g : C(X, M)} (hf : ∀ x, f x ∈ e.source ∧ e (f x) ∈ s)
  (hg : ∀ x, g x ∈ e.source ∧ e (g x) ∈ s)

/-- **The straight-line homotopy in a chart.** Let `s` be a convex subset of the target of `e`,
and let `f g : X → M` be continuous maps into the source of `e` whose chart values lie in `s`.
Then `f` and `g` are homotopic through
`(t, x) ↦ e.symm (AffineMap.lineMap (e (f x)) (e (g x)) t)`: straight lines in the chart. -/
noncomputable def convexHomotopy : f.Homotopy g where
  toFun p := e.symm (ContinuousMap.Homotopy.affine
    ⟨fun x ↦ e (f x), e.continuousOn.comp_continuous f.continuous fun x ↦ (hf x).1⟩
    ⟨fun x ↦ e (g x), e.continuousOn.comp_continuous g.continuous fun x ↦ (hg x).1⟩ p)
  continuous_toFun :=
    e.continuousOn_symm.comp_continuous (ContinuousMap.Homotopy.affine _ _).continuous
      fun p ↦ hse (hs.lineMap_mem (hf p.2).2 (hg p.2).2 p.1.property)
  map_zero_left x := by simp [e.left_inv (hf x).1]
  map_one_left x := by simp [e.left_inv (hg x).1]

/-- The value of `e.convexHomotopy hs hse hf hg` at `(t, x)` is
`e.symm (AffineMap.lineMap (e (f x)) (e (g x)) t)`. -/
@[simp]
theorem convexHomotopy_apply (p : unitInterval × X) :
    e.convexHomotopy hs hse hf hg p =
      e.symm (AffineMap.lineMap (e (f p.2)) (e (g p.2)) (p.1 : ℝ)) :=
  congrArg e.symm (ContinuousMap.Homotopy.affine_apply _ _ p)

/-- The chart value of `e.convexHomotopy hs hse hf hg` at `(t, x)` is the point
`AffineMap.lineMap (e (f x)) (e (g x)) t` of `s`. -/
theorem apply_convexHomotopy_apply (p : unitInterval × X) :
    e (e.convexHomotopy hs hse hf hg p) = AffineMap.lineMap (e (f p.2)) (e (g p.2)) (p.1 : ℝ) := by
  rw [convexHomotopy_apply, e.right_inv (hse (hs.lineMap_mem (hf p.2).2 (hg p.2).2 p.1.property))]

end TopologicalVectorSpace

section Normed

variable [NormedAddCommGroup V] [NormedSpace ℝ V] (e : OpenPartialHomeomorph M V) {s : Set V}
  (hs : Convex ℝ s) (hse : s ⊆ e.target) {f g : C(X, M)} (hf : ∀ x, f x ∈ e.source ∧ e (f x) ∈ s)
  (hg : ∀ x, g x ∈ e.source ∧ e (g x) ∈ s)

/-- In the chart, the straight-line homotopy from `f` to `g` stays within
`dist (e (f x)) (e (g x))` of `e (g x)`. -/
theorem dist_apply_convexHomotopy_apply_le (p : unitInterval × X) :
    dist (e (e.convexHomotopy hs hse hf hg p)) (e (g p.2)) ≤ dist (e (f p.2)) (e (g p.2)) := by
  rw [apply_convexHomotopy_apply]
  simpa using ContinuousMap.Homotopy.dist_affine_apply_right_le
    ⟨fun x ↦ e (f x), e.continuousOn.comp_continuous f.continuous fun x ↦ (hf x).1⟩
    ⟨fun x ↦ e (g x), e.continuousOn.comp_continuous g.continuous fun x ↦ (hg x).1⟩ p

end Normed

end OpenPartialHomeomorph

end
