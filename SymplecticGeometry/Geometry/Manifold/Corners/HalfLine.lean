/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Geometry.Manifold.Corners.Depth

/-!
# Charts with values in the half-line

The one-dimensional quadrant `EuclideanQuadrant 1` is the half-line `[0, ∞)`, by its only
coordinate (`EuclideanQuadrant.homeomorphIci`); the point `0` is the only one of positive depth in
the model `𝓡c 1` (`EuclideanQuadrant.depthAt_pos_iff_coe_homeomorphIci_eq_zero`).

A chart `e` of a space `X` with values in the half-line `Ici (0 : ℝ)` gives the two local models
of a one-dimensional manifold with boundary:

* `OpenPartialHomeomorph.exists_homeomorph_Ico_of_coe_apply_eq_zero`: a point `x` that `e` sends
  to `0` has a neighbourhood `N` with a homeomorphism `[0, ε) ≃ₜ N` sending `0` to `x`;
* `OpenPartialHomeomorph.exists_homeomorph_isOpen_of_coe_apply_pos`: a point that `e` sends to a
  positive number has a neighbourhood homeomorphic to an open subset of `ℝ`.

These are the hypotheses of Tau Ceti's
`TauCeti.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq` and of the oriented count of the
ends `TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`,
which go from these local models to an atlas; the lemmas here go from a chart to the local models.
-/

public section

open Set Topology
open scoped Manifold

namespace EuclideanQuadrant

/-- **The one-dimensional quadrant is the half-line** `[0, ∞)`, by its only coordinate. -/
def homeomorphIci : EuclideanQuadrant 1 ≃ₜ Ici (0 : ℝ) where
  toFun q := ⟨q.val 0, q.property 0⟩
  invFun t := ⟨WithLp.toLp 2 fun _ ↦ (t : ℝ), fun _ ↦ t.property⟩
  left_inv q := Subtype.ext <| by
    ext i
    rw [Fin.fin_one_eq_zero i]
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The half-line coordinate of a point of `EuclideanQuadrant 1` is its only coordinate. -/
@[simp]
theorem coe_homeomorphIci (q : EuclideanQuadrant 1) : (homeomorphIci q : ℝ) = q.val 0 := (rfl)

/-- In the model `𝓡c 1` of the half-line, a point of the quadrant has positive depth exactly when
it is the origin, its coordinate `0`. -/
theorem depthAt_pos_iff_coe_homeomorphIci_eq_zero (q : EuclideanQuadrant 1) :
    0 < (𝓡c 1).depthAt ((𝓡c 1) q) ↔ (homeomorphIci q : ℝ) = 0 := by
  rw [ModelWithCorners.depthAt_modelWithCornersEuclideanQuadrant (mem_range_self _),
    Nat.card_pos_iff, coe_homeomorphIci]
  refine ⟨fun ⟨⟨i, hi⟩, _⟩ ↦ ?_, fun h ↦ ⟨⟨0, h⟩, inferInstance⟩⟩
  rw [Fin.fin_one_eq_zero i] at hi
  exact hi

end EuclideanQuadrant

namespace OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X (Ici (0 : ℝ))) {x : X}

/-- **A chart into the half-line gives a half-open interval at the points sent to `0`.** If a chart
`e` with values in `[0, ∞)` sends `x` to `0`, then `x` has a neighbourhood `N` with a
homeomorphism `[0, ε) ≃ₜ N`, for some `ε > 0`, that sends `0` to `x`. -/
theorem exists_homeomorph_Ico_of_coe_apply_eq_zero (hx : x ∈ e.source) (h0 : (e x : ℝ) = 0) :
    ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (h : Ico (0 : ℝ) ε ≃ₜ N),
      (h ⟨0, left_mem_Ico.2 hε⟩ : X) = x := by
  -- The target is a neighbourhood of `0` in `[0, ∞)`, so it contains some `[0, ε)`.
  obtain ⟨u, hu, hut⟩ := (mem_nhds_subtype _ _ _).1 (e.open_target.mem_nhds (e.map_source hx))
  rw [h0] at hu
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  set S : Set (Ici (0 : ℝ)) := {t | (t : ℝ) < ε}
  have hSt : S ⊆ e.target := fun t ht ↦ hut (hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.property]; exact ht))
  have hS : IsOpen S := isOpen_lt continuous_subtypeVal continuous_const
  have hxS : e x ∈ S := by simp only [S, mem_ofPred_eq, h0, hε]
  let I : Ico (0 : ℝ) ε ≃ₜ S :=
    { toFun r := ⟨⟨r, r.property.1⟩, r.property.2⟩
      invFun s := ⟨s.val, s.val.property, s.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h0x : (⟨0, le_rfl⟩ : Ici (0 : ℝ)) = e x := Subtype.ext h0.symm
  refine ⟨e.symm '' S, ?_, ε, hε, I.trans (e.symm.homeomorphOfImageSubsetSource hSt rfl), ?_⟩
  · rw [← e.left_inv hx]
    exact e.symm.image_mem_nhds (e.map_source hx) (hS.mem_nhds hxS)
  · change e.symm ⟨0, le_rfl⟩ = x
    rw [h0x, e.left_inv hx]

/-- **A chart into the half-line gives an open interval at the points sent to positive numbers.**
If a chart `e` with values in `[0, ∞)` sends `x` to a positive number, then `x` has a
neighbourhood homeomorphic to an open subset of `ℝ`. -/
theorem exists_homeomorph_isOpen_of_coe_apply_pos (hx : x ∈ e.source) (hpos : 0 < (e x : ℝ)) :
    ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  set S : Set (Ici (0 : ℝ)) := e.target ∩ {t | 0 < (t : ℝ)}
  have hS : IsOpen S := e.open_target.inter (isOpen_lt continuous_const continuous_subtypeVal)
  refine ⟨e.symm '' S, ?_, Subtype.val '' S, ?_,
    ⟨(IsEmbedding.subtypeVal.homeomorphImage S).symm.trans
      (e.symm.homeomorphOfImageSubsetSource inter_subset_left rfl)⟩⟩
  · rw [← e.left_inv hx]
    exact e.symm.image_mem_nhds (e.map_source hx) (hS.mem_nhds ⟨e.map_source hx, hpos⟩)
  -- `S` is cut out of `[0, ∞)` by an open set `u` of `ℝ`, and lies in `(0, ∞)`.
  obtain ⟨u, hu, hus⟩ := isOpen_induced_iff.1 hS
  have : Subtype.val '' S = u ∩ Ioi 0 := by
    ext r
    refine ⟨?_, fun ⟨hru, hr⟩ ↦ ⟨⟨r, le_of_lt hr⟩, hus ▸ hru, rfl⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨(hus ▸ ht : t ∈ Subtype.val ⁻¹' u), ht.2⟩
  rw [this]
  exact hu.inter isOpen_Ioi

end OpenPartialHomeomorph

end
