/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BoxSemiflow
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.Basic
public import TauCeti.Geometry.Manifold.Morse.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Confinement
import SymplecticGeometry.Algebra.Order.Archimedean.Basic

/-!
# Orbits in a box that the negative gradient flow keeps in the box

`SymplecticGeometry.BoxChainData.ReadsFlow` goes from the box to the manifold: along an orbit of
`D.Φ j` that stays in the box of radius `D.r j`, the negative gradient flow on `M` is read from
the orbit. This file proves the converse along orbits that the flow on `M` keeps in a smaller
box. Let `D.Φ j` be a flow on the box of radius `r < D.r j` over the times `[-1, 1]`
(`SymplecticGeometry.IsBoxLocalFlow`), on which the chart of box `j` is defined, and `z` a
point of that box. If, over `[0, t]`, the flow on `M` from the point that box `j` reads as `z`
stays among the points that box `j` reads in the box of radius `r`, then so does the orbit of
`z` under `D.Φ j`, and the two orbits agree.

The proof moves along `[0, t]` in steps of length at most a fixed `δ > 0`, by
`SymplecticGeometry.forall_mem_Icc_of_step`: by compactness of the box of
radius `r`, the chart of box `j` is still defined on a box of radius `r' ∈ (r, D.r j]`, and short
orbits of `D.Φ j` from the box of radius `r` stay in it
(`SymplecticGeometry.IsBoxLocalFlow.eventually_forall_mem_forall_flow_mem_closedBall_of_lt`);
there `ReadsFlow` and the injectivity of the reading identify the orbit of `D.Φ j` with the box
points that the flow reads.

At a nondegenerate critical point, a passage of the flow on `M` between two points of a small
enough box stays in the box of radius `r`
(`NegGradientBoxChart.exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq_of_pos`), so
it is read from an orbit of `D.Φ j` that goes from the first point to the second.

The box must be strictly smaller than the box of `ReadsFlow`. On the box of radius `D.r j` itself
an orbit of `D.Φ j` may leave through the boundary while the flow on `M` stays in the box, since
neither `ReadsFlow` nor `IsBoxLocalFlow` says anything about `D.Φ j` outside its box.

## Main results

* `SymplecticGeometry.BoxChainData.ReadsFlow.forall_Φ_mem_box`: the orbit of `z` under `D.Φ j`
  stays in the box of radius `r` over `[0, t]`, and
  `SymplecticGeometry.BoxChainData.ReadsFlow.read_Φ_eq_negGradientFlow`: box `j` reads it as the
  orbit of the flow on `M`.
* `BoxChainData.ReadsFlow.exists_pos_forall_Φ_mem_box_and_Φ_eq_of_negGradientFlow_read_eq`:
  a passage of the flow on `M` between two points of a small box is read from an orbit of `D.Φ j`
  that stays in the box of radius `r` and ends at the second point.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}

namespace BoxChainData

variable {D : BoxChainData g hf} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Short orbits of `D.Φ j` from the box of radius `r < D.r j`, on which `D.Φ j` is a flow and the
chart of box `j` is defined, stay, uniformly over the box, in the box of radius `D.r j` and in the
set that `(D.B j).addL` maps into the target of the chart. -/
private theorem exists_pos_forall_Φ_mem {j : ℕ} {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < D.r j)
    (hbox : IsBoxLocalFlow (D.Φ j) r)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r)
      (D.B j).q.target) :
    ∃ δ > 0, ∀ p ∈ closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r,
      ∀ u ∈ Icc 0 δ, D.Φ j u p ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) ∧
        (D.B j).addL (D.Φ j u p) ∈ (D.B j).q.target := by
  -- A thickening of the box, hence a box of radius `r' ∈ (r, D.r j]`, is still read by the chart.
  obtain ⟨ε, hε, hεU⟩ := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).exists_thickening_subset_open
    ((D.B j).q.open_target.preimage (D.B j).addL.continuous) hread
  rw [closedBall_prod_same, Prod.mk_zero_zero, thickening_closedBall hε hr₀] at hεU
  set r' := min (ε / 2 + r) (D.r j)
  have hr'D : r' ≤ D.r j := min_le_right _ _
  have hU : closedBall (0 : (D.B j).stable) r' ×ˢ closedBall (0 : (D.B j).unstable) r' ⊆
      (D.B j).addL ⁻¹' (D.B j).q.target := by
    rw [closedBall_prod_same, Prod.mk_zero_zero]
    exact (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hεU
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1
    (hbox.eventually_forall_mem_forall_flow_mem_closedBall_of_lt (r' := r')
      (lt_min (by linarith) hr))
  refine ⟨δ / 2, half_pos hδ, fun p hp u hu ↦ ?_⟩
  have hmem := hδP (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    p hp u hu
  exact ⟨prod_mono (closedBall_subset_closedBall hr'D) (closedBall_subset_closedBall hr'D) hmem,
    hU hmem⟩

/-- **The orbit of a point in a box follows the flow on `M` wherever that flow stays in the box.**
Let each `Φ i` read the negative gradient flow forward in box `i` (`BoxChainData.ReadsFlow`), and
let `D.Φ j` be a flow on the box of radius `r < D.r j` over the times `[-1, 1]`
(`IsBoxLocalFlow`) on which the chart of box `j` is defined. Let `z` be a point of that box.
If at every time `s ∈ [0, t]` the flow on `M` from the point that box `j` reads as `z` is read
by box `j` from some point of the box of radius `r`, then the orbit of `z` under `D.Φ j` stays in
the box of radius `r` over `[0, t]`. -/
theorem ReadsFlow.forall_Φ_mem_box (hΦ : D.ReadsFlow) {j : ℕ} {r : ℝ} (hr : r < D.r j)
    (hbox : IsBoxLocalFlow (D.Φ j) r)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r)
      (D.B j).q.target)
    {z : (D.B j).stable × (D.B j).unstable} (hz : z ∈ closedBall 0 r ×ˢ closedBall 0 r) {t : ℝ}
    (hflow : ∀ s ∈ Icc 0 t, ∃ w ∈ closedBall (0 : (D.B j).stable) r ×ˢ
      closedBall (0 : (D.B j).unstable) r,
        negGradientFlow g hf s ((D.B j).read z) = (D.B j).read w) :
    ∀ u ∈ Icc 0 t, D.Φ j u z ∈ closedBall 0 r ×ˢ closedBall 0 r := by
  have hr₀ : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hz.1)
  obtain ⟨δ, hδ, hstep⟩ := exists_pos_forall_Φ_mem hr₀ hr hbox hread
  have hsub : closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r ⊆
      closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) :=
    prod_mono (closedBall_subset_closedBall hr.le) (closedBall_subset_closedBall hr.le)
  -- Induction on `[0, t]` in steps of length at most `δ`: at the time `s`, the orbit stays in the
  -- box up to the time `s`.
  suffices h : ∀ s ∈ Icc 0 t, ∀ u ∈ Icc 0 t, u ≤ s →
      D.Φ j u z ∈ closedBall 0 r ×ˢ closedBall 0 r from fun u hu ↦ h u hu u hu le_rfl
  refine forall_mem_Icc_of_step hδ (fun u hu hu0 ↦ ?_) fun s hs₀ v hv _ ih u hu hun ↦ ?_
  · rw [le_antisymm hu0 hu.1, hbox.map_zero z hz]
    exact hz
  rcases le_or_gt u s with h | h
  · exact ih u hu h
  have hs : s ∈ Icc 0 t := ⟨hs₀, h.le.trans hu.2⟩
  have hp := ih s hs le_rfl
  -- From the time `s` on, the orbit is a short orbit from the box point `D.Φ j s z`.
  have hshort : ∀ w ∈ Icc s u, D.Φ j w z ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) ∧
      (D.B j).addL (D.Φ j w z) ∈ (D.B j).q.target := fun w hw ↦ by
    rw [← sub_add_cancel w s, hbox.map_add (w - s) s z hz hp]
    exact hstep _ hp _ ⟨sub_nonneg.2 hw.1, by linarith [hw.2, hv.2]⟩
  -- So the orbit stays in the box of `ReadsFlow` over `[0, u]`.
  have horbit : ∀ w ∈ Icc 0 u, D.Φ j w z ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) :=
    fun w hw ↦ (le_or_gt w s).elim (fun hws ↦ hsub (ih w ⟨hw.1, hws.trans hs.2⟩ hws))
      fun hws ↦ (hshort w ⟨hws.le, hw.2⟩).1
  obtain ⟨w, hw, hflw⟩ := hflow u hu
  rw [(D.B j).injOn_read (s := (D.B j).addL ⁻¹' (D.B j).q.target) (fun _ h ↦ h)
    (hshort u ⟨h.le, le_rfl⟩).2 (hread hw)
    ((D.readsFlow_def.1 hΦ j u z hu.1 horbit).symm.trans hflw)]
  exact hw

/-- **Box `j` reads the orbit of a point as the flow on `M`, wherever that flow stays in the
box.** Under the hypotheses of `BoxChainData.ReadsFlow.forall_Φ_mem_box`, and for `t ≥ 0`, the
flow on `M` for the time `t` sends the point that box `j` reads as `z` to the point that it reads as
`D.Φ j t z`. -/
theorem ReadsFlow.read_Φ_eq_negGradientFlow (hΦ : D.ReadsFlow) {j : ℕ} {r : ℝ} (hr : r < D.r j)
    (hbox : IsBoxLocalFlow (D.Φ j) r)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r)
      (D.B j).q.target)
    {z : (D.B j).stable × (D.B j).unstable} (hz : z ∈ closedBall 0 r ×ˢ closedBall 0 r) {t : ℝ}
    (ht : 0 ≤ t)
    (hflow : ∀ s ∈ Icc 0 t, ∃ w ∈ closedBall (0 : (D.B j).stable) r ×ˢ
      closedBall (0 : (D.B j).unstable) r,
        negGradientFlow g hf s ((D.B j).read z) = (D.B j).read w) :
    (D.B j).read (D.Φ j t z) = negGradientFlow g hf t ((D.B j).read z) := by
  have hmem := hΦ.forall_Φ_mem_box hr hbox hread hz hflow
  refine (D.readsFlow_def.1 hΦ j t z ht fun u hu ↦ ?_).symm
  exact prod_mono (closedBall_subset_closedBall hr.le) (closedBall_subset_closedBall hr.le)
    (hmem u hu)

/-- **A passage of the flow on `M` between two points of a small box is an orbit of the box
flow.** Let each `Φ i` read the negative gradient flow forward in box `i`
(`BoxChainData.ReadsFlow`), let `D.Φ j` be a flow on the box of radius `r`, `0 < r < D.r j`, over
the times `[-1, 1]` (`IsBoxLocalFlow`), on which the chart of box `j` is defined, and let
`D.c (j + 1)` be a nondegenerate critical point. Then there is `ε > 0` such that for `w` and `w'`
in the box of radius `ε` and `m ≥ 0`, if the flow on `M` for the time `m` carries the point that
box `j` reads as `w` to the point that it reads as `w'`, then the orbit of `w` under `D.Φ j`
stays in the box of radius `r` over `[0, m]` and `D.Φ j m w = w'`. The norms of the box are
those of the ambient Riemannian structure. -/
theorem ReadsFlow.exists_pos_forall_Φ_mem_box_and_Φ_eq_of_negGradientFlow_read_eq
    (hΦ : D.ReadsFlow) {j : ℕ} {r : ℝ} (hr₀ : 0 < r) (hr : r < D.r j)
    (hbox : IsBoxLocalFlow (D.Φ j) r)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r)
      (D.B j).q.target)
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1))) :
    ∃ ε > 0, ∀ w ∈ closedBall (0 : (D.B j).stable) ε ×ˢ closedBall (0 : (D.B j).unstable) ε,
      ∀ w' ∈ closedBall (0 : (D.B j).stable) ε ×ˢ closedBall (0 : (D.B j).unstable) ε,
      ∀ m, 0 ≤ m → negGradientFlow g hf m ((D.B j).read w) = (D.B j).read w' →
        (∀ u ∈ Icc 0 m, D.Φ j u w ∈ closedBall 0 r ×ˢ closedBall 0 r) ∧ D.Φ j m w = w' := by
  obtain ⟨ε, hε, hconf⟩ :=
    (D.B j).exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq_of_pos hc hr₀
  -- Shrinking `ε` to at most `r` puts the two end points in the box of radius `r`.
  refine ⟨min ε r, lt_min hε hr₀, fun w hw w' hw' m hm hφ ↦ ?_⟩
  have hε' : closedBall (0 : (D.B j).stable) (min ε r) ×ˢ
      closedBall (0 : (D.B j).unstable) (min ε r) ⊆
      closedBall (0 : (D.B j).stable) ε ×ˢ closedBall (0 : (D.B j).unstable) ε :=
    prod_mono (closedBall_subset_closedBall (min_le_left _ _))
      (closedBall_subset_closedBall (min_le_left _ _))
  have hr' : closedBall (0 : (D.B j).stable) (min ε r) ×ˢ
      closedBall (0 : (D.B j).unstable) (min ε r) ⊆
      closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r :=
    prod_mono (closedBall_subset_closedBall (min_le_right _ _))
      (closedBall_subset_closedBall (min_le_right _ _))
  -- By confinement, the flow on `M` from the point read as `w` stays among the points read in
  -- the box of radius `r`.
  have hflow : ∀ s ∈ Icc 0 m, ∃ y ∈ closedBall (0 : (D.B j).stable) r ×ˢ
      closedBall (0 : (D.B j).unstable) r,
        negGradientFlow g hf s ((D.B j).read w) = (D.B j).read y := fun s hs ↦
    (hconf w (hε' hw) w' (hε' hw') m hφ s hs).imp fun _ hy ↦ ⟨hy.1, hy.2.2⟩
  have hmem := hΦ.forall_Φ_mem_box hr hbox hread (hr' hw) hflow
  refine ⟨hmem, (D.B j).injOn_read hread (hmem m ⟨hm, le_rfl⟩) (hr' hw') ?_⟩
  rw [hΦ.read_Φ_eq_negGradientFlow hr hbox hread (hr' hw) hm hflow, hφ]

end BoxChainData

end SymplecticGeometry

end
