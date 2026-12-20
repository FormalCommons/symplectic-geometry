/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.HalfSpace

/-!
# The open half-space inside the closed half-space

For a real normed space `E` and a continuous linear functional `f` on `E`, consider the closed
half-space `H = {x : E | 0 ≤ f x}` with the subspace topology, and its part `{x : H | 0 < f x}`
where `f` is positive. This part is dense in `H` when `f ≠ 0`, since its closure in `E` is `H`
(`ContinuousLinearMap.closure_setOfPred_pos`), and every point of `H` has
arbitrarily small neighbourhoods, the traces on `H` of open balls, whose parts where `f` is
positive are convex, hence preconnected.

These are the hypotheses under which locally constant functions on the open half-space extend
uniquely to the closed one (`LocallyConstant.comap_bijective_of_isPreconnected_inter_range`).

## Main definitions

* `ContinuousLinearMap.openHalfSpace f`: the part `{x | 0 < f x}` of the closed half-space, as an
  open subset of it.

## Main results

* `ContinuousLinearMap.dense_openHalfSpace`: the open half-space is dense in the closed one.
* `ContinuousLinearMap.isPreconnected_ball_halfSpace`: a ball of the closed half-space is
  preconnected.
* `ContinuousLinearMap.isPreconnected_ball_inter_openHalfSpace`: the trace on the open
  half-space of a ball of the closed one is preconnected.
* `ContinuousLinearMap.exists_isPreconnected_inter_openHalfSpace`: every point of the closed
  half-space has arbitrarily small neighbourhoods whose traces on the open half-space are
  preconnected.
-/

public section

open Set Topology

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : StrongDual ℝ E)

/-- The open half-space `{x | 0 < f x}`, as an open subset of the closed half-space
`{x | 0 ≤ f x}`. -/
def openHalfSpace : TopologicalSpace.Opens {x : E | 0 ≤ f x} :=
  ⟨{x | 0 < f x}, isOpen_lt continuous_const (f.continuous.comp continuous_subtypeVal)⟩

@[simp]
theorem mem_openHalfSpace {x : {x : E | 0 ≤ f x}} : x ∈ f.openHalfSpace ↔ 0 < f x :=
  Iff.rfl

theorem coe_openHalfSpace :
    (f.openHalfSpace : Set ↥{x : E | 0 ≤ f x}) = (↑) ⁻¹' {x : E | 0 < f x} :=
  (rfl)

/-- The image of the open half-space in `E` is the set `{x | 0 < f x}`. -/
theorem image_coe_openHalfSpace :
    ((↑) : {x : E | 0 ≤ f x} → E) '' f.openHalfSpace = {x : E | 0 < f x} := by
  rw [coe_openHalfSpace, Subtype.image_preimage_coe]
  exact inter_eq_right.mpr fun _ h ↦ mem_ofPred.mpr (le_of_lt h)

/-- For a nonzero continuous linear functional `f`, the open half-space `{x | 0 < f x}` is dense
in the closed half-space `{x | 0 ≤ f x}`. -/
theorem dense_openHalfSpace (hf : f ≠ 0) : Dense (f.openHalfSpace : Set {x : E | 0 ≤ f x}) := by
  rw [Subtype.dense_iff, image_coe_openHalfSpace, closure_setOfPred_pos f hf]

/-- A ball of the closed half-space `{x | 0 ≤ f x}` is preconnected: its image in `E` is the
intersection of a ball with the half-space `f ≥ 0`, which is convex. -/
theorem isPreconnected_ball_halfSpace (x : {x : E | 0 ≤ f x}) (r : ℝ) :
    IsPreconnected (Metric.ball x r) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_ball]
  exact ((convex_ball _ _).inter (convex_halfSpace_ge f.isLinear 0)).isPreconnected

/-- The trace on the open half-space of a ball of the closed half-space `{x | 0 ≤ f x}` is
preconnected: its image in `E` is the intersection of a ball with the half-spaces `f ≥ 0` and
`f > 0`, which is convex. -/
theorem isPreconnected_ball_inter_openHalfSpace (x : {x : E | 0 ≤ f x}) (r : ℝ) :
    IsPreconnected (Metric.ball x r ∩ f.openHalfSpace) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_inter Subtype.val_injective,
    Subtype.image_ball, image_coe_openHalfSpace]
  exact (((convex_ball _ _).inter (convex_halfSpace_ge f.isLinear 0)).inter
    (convex_halfSpace_gt f.isLinear 0)).isPreconnected

/-- Every point of the closed half-space `{x | 0 ≤ f x}` has arbitrarily small neighbourhoods
whose traces on the open half-space are preconnected: the traces of open balls, which are
convex. -/
theorem exists_isPreconnected_inter_openHalfSpace (x : {x : E | 0 ≤ f x})
    (s : Set {x : E | 0 ≤ f x}) (hs : s ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ s ∧ IsPreconnected (V ∩ f.openHalfSpace) := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, hrs,
    f.isPreconnected_ball_inter_openHalfSpace x r⟩

end ContinuousLinearMap

end
