/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BoxSemiflow
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import SymplecticGeometry.Topology.MetricSpace.Thickening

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

The proof moves along `[0, t]` in steps of a fixed length: by compactness of the box of radius
`r`, short orbits of `D.Φ j` from it stay in a box of radius `r' ∈ (r, D.r j]` on which the
reading of box `j` is still injective; there `ReadsFlow` and the injectivity identify the orbit of
`D.Φ j` with the box points that the flow reads.

The box must be strictly smaller than the box of `ReadsFlow`. On the box of radius `D.r j` itself
an orbit of `D.Φ j` may leave through the boundary while the flow on `M` stays in the box, since
neither `ReadsFlow` nor `IsBoxLocalFlow` says anything about `D.Φ j` outside its box.

## Main results

* `SymplecticGeometry.BoxChainData.ReadsFlow.forall_Φ_mem_box`: the orbit of `z` under `D.Φ j`
  stays in the box of radius `r` over `[0, t]`, and
  `SymplecticGeometry.BoxChainData.ReadsFlow.read_Φ_eq_negGradientFlow`: box `j` reads it as the
  orbit of the flow on `M`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Metric Set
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
  let P := closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r
  have hPc : IsCompact P := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  -- A thickening of the box is still read by the chart.
  obtain ⟨ε, hε, hεU⟩ := hPc.exists_thickening_subset_open
    ((D.B j).q.open_target.preimage (D.B j).addL.continuous) hread
  set r' := min (ε / 2 + r) (D.r j)
  have hrr' : r < r' := lt_min (by linarith) hr
  have hP' : P ⊆ ball 0 r' ×ˢ ball 0 r' :=
    prod_mono (closedBall_subset_ball hrr') (closedBall_subset_ball hrr')
  have hU : closedBall (0 : (D.B j).stable) r' ×ˢ closedBall (0 : (D.B j).unstable) r' ⊆
      (D.B j).addL ⁻¹' (D.B j).q.target := by
    have hball : closedBall (0 : (D.B j).stable) r' ×ˢ closedBall (0 : (D.B j).unstable) r' ⊆
        ball 0 (ε + r) ×ˢ ball 0 (ε + r) := by
      have : r' < ε + r := (min_le_left _ _).trans_lt (by linarith)
      exact prod_mono (closedBall_subset_ball this) (closedBall_subset_ball this)
    refine hball.trans (subset_trans ?_ hεU)
    rw [← thickening_closedBall hε hr₀, ← thickening_closedBall hε hr₀]
    exact (thickening_prod ε _ _).symm.subset
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1
    (SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact hPc hP'
      (fun q hq ↦ hbox.map_zero q hq) fun q hq ↦
        hbox.continuousOn_Icc_zero_one.mono subset_rfl _
          ⟨⟨le_rfl, zero_le_one⟩, hq⟩)
  refine ⟨δ / 2, half_pos hδ, fun p hp u hu ↦ ?_⟩
  have hmem := hδP (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    p hp u hu
  have hr'D : r' ≤ D.r j := min_le_right _ _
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
  -- By induction on `n`, the orbit stays in the box up to the time `n * δ`.
  have key : ∀ n : ℕ, ∀ u ∈ Icc 0 t, u ≤ n * δ →
      D.Φ j u z ∈ closedBall 0 r ×ˢ closedBall 0 r := by
    intro n
    induction n with
    | zero =>
      intro u hu hun
      rw [Nat.cast_zero, zero_mul] at hun
      rw [le_antisymm hun hu.1, hbox.map_zero z hz]
      exact hz
    | succ n ih =>
      intro u hu hun
      rcases le_or_gt u (n * δ) with h | h
      · exact ih u hu h
      have hn₀ : 0 ≤ (n : ℝ) * δ := by positivity
      set s := (n : ℝ) * δ
      have hs : s ∈ Icc 0 t := ⟨hn₀, h.le.trans hu.2⟩
      have hp := ih s hs le_rfl
      -- From the time `s` on, the orbit is a short orbit from the box point `D.Φ j s z`.
      have hshift : ∀ v ∈ Icc 0 (u - s), D.Φ j (s + v) z = D.Φ j v (D.Φ j s z) := fun v _ ↦ by
        rw [add_comm s v, hbox.map_add v s z hz hp]
      have hshort : ∀ v ∈ Icc 0 (u - s),
          D.Φ j v (D.Φ j s z) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) ∧
            (D.B j).addL (D.Φ j v (D.Φ j s z)) ∈ (D.B j).q.target := fun v hv ↦
        hstep _ hp v ⟨hv.1, hv.2.trans (by push_cast at hun; linarith)⟩
      -- So the orbit stays in the box of `ReadsFlow` over `[0, u]`.
      have horbit : ∀ v ∈ Icc 0 u, D.Φ j v z ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) := by
        intro v hv
        rcases le_or_gt v s with hvs | hvs
        · exact hsub (ih v ⟨hv.1, hvs.trans hs.2⟩ hvs)
        · have := hshift (v - s) ⟨by linarith, by linarith [hv.2]⟩
          rw [add_sub_cancel] at this
          rw [this]
          exact (hshort (v - s) ⟨by linarith, by linarith [hv.2]⟩).1
      obtain ⟨w, hw, hflw⟩ := hflow u hu
      have hreads := D.readsFlow_def.1 hΦ j u z hu.1 horbit
      have hu' : u - s ∈ Icc 0 (u - s) := ⟨by linarith, le_rfl⟩
      have hU : (D.B j).addL (D.Φ j u z) ∈ (D.B j).q.target := by
        have := hshift (u - s) hu'
        rw [add_sub_cancel] at this
        rw [this]
        exact (hshort _ hu').2
      have heq : D.Φ j u z = w :=
        (D.B j).injOn_read (s := (D.B j).addL ⁻¹' (D.B j).q.target) (fun _ h ↦ h) hU
          (hread hw) (hreads.symm.trans hflw)
      rw [heq]
      exact hw
  intro u hu
  obtain ⟨n, hn⟩ := exists_nat_ge (u / δ)
  exact key n u hu (by rwa [div_le_iff₀ hδ] at hn)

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

end BoxChainData

end SymplecticGeometry

end
