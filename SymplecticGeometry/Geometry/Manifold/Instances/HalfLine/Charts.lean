/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Corners.Depth
import TauCeti.Geometry.Manifold.Boundary.Collar.Local

/-!
# Charts with values in the half-line

A chart `e` of a space `X` with values in the half-line `EuclideanHalfSpace 1` gives the two local
models of a one-dimensional manifold with boundary, read off the coordinate `(e x).val 0`:

* `OpenPartialHomeomorph.exists_homeomorph_Ico_of_val_zero_eq_zero`: a point `x` whose image has
  coordinate `0` has a neighbourhood `N` with a homeomorphism `[0, ε) ≃ₜ N` sending `0` to `x`;
* `OpenPartialHomeomorph.exists_homeomorph_isOpen_of_val_zero_pos`: a point whose image has
  positive coordinate has a neighbourhood homeomorphic to an open subset of `ℝ`.

These are the hypotheses of Tau Ceti's
`TauCeti.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq` and of the oriented count of the
ends `TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`,
which go from these local models to an atlas; the lemmas here go from a chart to the local models.
The first uses Tau Ceti's segments `TauCeti.EuclideanHalfSpace.normalIio` and their identification
`TauCeti.EuclideanHalfSpace.homeomorphNormalIio` with `[0, ε)`.

For charts in the model with corners `𝓡c 1`, whose values lie in `EuclideanQuadrant 1`,
`EuclideanQuadrant.depthAt_pos_iff_val_eq_zero` says that a point of the quadrant has positive
depth exactly when its coordinate is `0`.
-/

public section

open Set Topology TauCeti
open scoped Manifold

namespace EuclideanQuadrant

/-- In the model `𝓡c 1` of the half-line, a point of the quadrant has positive depth exactly when
its only coordinate is `0`. -/
theorem depthAt_pos_iff_val_eq_zero (q : EuclideanQuadrant 1) :
    0 < (𝓡c 1).depthAt ((𝓡c 1) q) ↔ q.val 0 = 0 := by
  rw [ModelWithCorners.depthAt_modelWithCornersEuclideanQuadrant (mem_range_self _),
    Nat.card_pos_iff]
  refine ⟨fun ⟨⟨i, hi⟩, _⟩ ↦ ?_, fun h ↦ ⟨⟨0, h⟩, inferInstance⟩⟩
  rwa [Fin.fin_one_eq_zero i] at hi

end EuclideanQuadrant

namespace OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X (EuclideanHalfSpace 1))
  {x : X}

/-- **A chart into the half-line gives a half-open interval at the points sent to the boundary.**
If a chart `e` with values in `EuclideanHalfSpace 1` sends `x` to a point of coordinate `0`, then
`x` has a neighbourhood `N` with a homeomorphism `[0, ε) ≃ₜ N`, for some `ε > 0`, that sends `0`
to `x`. -/
theorem exists_homeomorph_Ico_of_val_zero_eq_zero (hx : x ∈ e.source) (h0 : (e x).val 0 = 0) :
    ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (h : Ico (0 : ℝ) ε ≃ₜ N),
      (h ⟨0, left_mem_Ico.2 hε⟩ : X) = x := by
  have hex : e x = 0 := by
    rw [← EuclideanHalfSpace.normalRay_normalCoord (e x), h0, EuclideanHalfSpace.normalRay_zero]
  obtain ⟨ε, hε, hsub⟩ :=
    EuclideanHalfSpace.exists_normalIio_subset e.open_target (hex ▸ e.map_source hx)
  refine ⟨e.symm '' EuclideanHalfSpace.normalIio ε, ?_, ε, hε,
    (EuclideanHalfSpace.homeomorphNormalIio ε).symm.trans
      (e.symm.homeomorphOfImageSubsetSource (hsub.trans e.symm_source.symm.subset) rfl), ?_⟩
  · rw [← e.left_inv hx]
    exact e.symm.image_mem_nhds (e.map_source hx)
      ((EuclideanHalfSpace.isOpen_normalIio ε).mem_nhds (by simpa [h0] using hε))
  · have h0' : (EuclideanHalfSpace.homeomorphNormalIio ε).symm ⟨0, left_mem_Ico.2 hε⟩ =
        ⟨0, EuclideanHalfSpace.zero_mem_normalIio hε⟩ :=
      (EuclideanHalfSpace.homeomorphNormalIio ε).symm_apply_eq.2 (Subtype.ext (by simp))
    rw [Homeomorph.trans_apply, h0', homeomorphOfImageSubsetSource_apply_coe]
    simpa [hex] using e.left_inv hx

/-- **A chart into the half-line gives an open interval at the points sent to the interior.** If a
chart `e` with values in `EuclideanHalfSpace 1` sends `x` to a point of positive coordinate, then
`x` has a neighbourhood homeomorphic to an open subset of `ℝ`. -/
theorem exists_homeomorph_isOpen_of_val_zero_pos (hx : x ∈ e.source) (hpos : 0 < (e x).val 0) :
    ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  set S : Set (EuclideanHalfSpace 1) := e.target ∩ {t | 0 < t.val 0}
  have hS : IsOpen S := e.open_target.inter (isOpen_lt continuous_const (by fun_prop))
  -- The coordinate is an embedding of the half-line into `ℝ`, inverted by the normal ray.
  have hemb : IsEmbedding fun t : EuclideanHalfSpace 1 ↦ t.val 0 :=
    Function.LeftInverse.isEmbedding EuclideanHalfSpace.normalRay_normalCoord
      EuclideanHalfSpace.continuous_normalRay (by fun_prop)
  refine ⟨e.symm '' S, ?_, (fun t : EuclideanHalfSpace 1 ↦ t.val 0) '' S, ?_,
    ⟨(hemb.homeomorphImage S).symm.trans
      (e.symm.homeomorphOfImageSubsetSource inter_subset_left rfl)⟩⟩
  · rw [← e.left_inv hx]
    exact e.symm.image_mem_nhds (e.map_source hx) (hS.mem_nhds ⟨e.map_source hx, hpos⟩)
  -- The image of `S` is the set of positive `r` whose normal ray lies in `S`.
  have : (fun t : EuclideanHalfSpace 1 ↦ t.val 0) '' S =
      Ioi 0 ∩ EuclideanHalfSpace.normalRay ⁻¹' S := by
    ext r
    refine ⟨?_, fun ⟨hr, hrS⟩ ↦ ⟨_, hrS, EuclideanHalfSpace.normalRay_coe_apply_of_nonneg hr.le⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨ht.2, by rwa [mem_preimage, EuclideanHalfSpace.normalRay_normalCoord]⟩
  rw [this]
  exact isOpen_Ioi.inter (hS.preimage EuclideanHalfSpace.continuous_normalRay)

end OpenPartialHomeomorph

end
