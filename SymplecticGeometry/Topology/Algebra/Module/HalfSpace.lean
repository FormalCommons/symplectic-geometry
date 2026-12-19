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

/-!
# The open half-space inside the closed half-space

For a real normed space `E` and a continuous linear functional `f` on `E`, consider the closed
half-space `H = {x : E | 0 ≤ f x}` with the subspace topology, and its part `{x : H | 0 < f x}`
where `f` is positive. This part is dense in `H` when `f ≠ 0`, and every point of `H` has
arbitrarily small neighbourhoods, the traces on `H` of open balls, whose parts where `f` is
positive are convex, hence preconnected.

These are the hypotheses under which locally constant functions on the open half-space extend
uniquely to the closed one (`LocallyConstant.comap_bijective_of_isPreconnected_inter_range`).

## Main definitions

* `ContinuousLinearMap.openHalfSpace f`: the part `{x | 0 < f x}` of the closed half-space, as an
  open subset of it.

## Main results

* `ContinuousLinearMap.dense_setOf_pos_halfSpace`: the points where `f` is positive are dense in
  the closed half-space.
* `ContinuousLinearMap.exists_isPreconnected_inter_setOf_pos_halfSpace`: every point of the closed
  half-space has arbitrarily small neighbourhoods whose parts where `f` is positive are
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
theorem coe_openHalfSpace :
    (f.openHalfSpace : Set ↥{x : E | 0 ≤ f x}) = ({x | 0 < f x} : Set ↥{x : E | 0 ≤ f x}) :=
  (rfl)

/-- The points where a nonzero continuous linear functional `f` is positive are dense in the
closed half-space `{x | 0 ≤ f x}`. -/
theorem dense_setOf_pos_halfSpace (hf : f ≠ 0) : Dense {x : {x : E | 0 ≤ f x} | 0 < f x} := by
  have hc : closure {x : E | 0 < f x} = {x : E | 0 ≤ f x} := by
    have h₁ : {x : E | 0 < f x} = f ⁻¹' Ioi 0 := rfl
    have h₂ : {x : E | 0 ≤ f x} = f ⁻¹' Ici 0 := rfl
    rw [h₁, h₂, ← (f.isOpenMap_of_ne_zero hf).preimage_closure_eq_closure_preimage f.continuous,
      closure_Ioi]
  rw [dense_iff_closure_eq, IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    eq_univ_iff_forall]
  intro x
  have hi : ((↑) : {x : E | 0 ≤ f x} → E) '' {x | 0 < f x} = {x : E | 0 < f x} := by
    ext y
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
      fun hy ↦ ⟨⟨y, mem_ofPred.mpr (mem_ofPred.mp hy).le⟩, hy, rfl⟩⟩
  rw [mem_preimage, hi, hc]
  exact x.property

/-- Every point of the closed half-space `{x | 0 ≤ f x}` has arbitrarily small neighbourhoods
whose parts where `f` is positive are preconnected: the traces of open balls, whose parts where
`f` is positive are convex. -/
theorem exists_isPreconnected_inter_setOf_pos_halfSpace (x : {x : E | 0 ≤ f x})
    (s : Set {x : E | 0 ≤ f x}) (hs : s ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ s ∧ IsPreconnected (V ∩ {y | 0 < f y}) := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, hrs, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have hi : ((↑) : {x : E | 0 ≤ f x} → E) '' (Metric.ball x r ∩ {y | 0 < f y}) =
      Metric.ball (x : E) r ∩ {y | 0 < f y} := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨⟨y, mem_ofPred.mpr (mem_ofPred.mp hy.2).le⟩, hy, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hy
  rw [hi]
  exact ((convex_ball _ _).inter (convex_halfSpace_gt f.isLinear 0)).isPreconnected

end ContinuousLinearMap

end
