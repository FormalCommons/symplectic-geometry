/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Passage
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Confinement

/-!
# Orbits near a once-broken trajectory pass through a box chart

Let `B` be a box chart at a nondegenerate critical point `r` of a `C²` function `f`, `φ` the
negative gradient flow, and `ρ > 0` a radius on which a point read from the stable set of `r` is
read in `range B.P`. Take `y₀` in the stable set and `z₀` in the unstable set of `r`, points
`yₙ → y₀` and times `Tₙ → ∞` with `φ_{Tₙ} yₙ → z₀`: the orbits of the `yₙ` converge to the
broken trajectory through `y₀`, `r` and `z₀`.

This file chooses, for every small `δ > 0`, a time `s₁` at which the orbit of `y₀` has entered a
small box of `B` and a time `s` before which the orbit of `z₀` lies in it, and shows that the
pieces of the orbits of the `yₙ` from time `s₁` to time `Tₙ - s` then stay in the open box
`ball 0 δ ×ˢ ball 0 δ` of `B.stable × B.unstable`. Read in `B`, this gives the hypotheses on the
entrance and the passage of
`NegGradientBoxChart.exists_continuousLinearEquiv_eq_and_orientation_map_eq` and of
`NegGradientBoxChart.eventually_exists_tendsto_zero_map_range_prod_eq_and_orientation_map_eq`.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.eventually_exists_passage_of_tendsto`: the times `s₁`
  and `s`, the readings `wₙ → w₀` of the orbits at time `s₁`, and the passages through the box.

The orbits of `y₀` and of `z₀` reach every neighbourhood of `r`, forward and backward in time, and
so do the orbits of `yₙ` near times `s₁` and `Tₙ - s` for large `n`, by continuity of the time
maps. Between two points of a small box, a piece of an orbit stays in the box
(`NegGradientBoxChart.exists_pos_forall_negGradientFlow_mem_box`), and so do the forward orbit of
`φ_{s₁} y₀` and the backward orbit of `φ_{-s} z₀`
(`NegGradientBoxChart.exists_pos_forall_nonneg_negGradientFlow_mem_box_of_mem_stableSet`,
`NegGradientBoxChart.exists_pos_forall_nonpos_negGradientFlow_mem_box_of_mem_unstableSet`). This is
how orbits near a broken trajectory are followed past the critical point in the λ-lemma
([PalisdeMelo1982], Chapter 2, §7).

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {r : M} (B : NegGradientBoxChart g hf r)

/-- **Orbits near a once-broken trajectory pass through a box chart.** Let `B` be a box chart at
a nondegenerate critical point `r`, `φ` the negative gradient flow, and `ρ > 0` a radius such that
a point `w` of the closed ball of radius `ρ` lies in `range B.P` when `B.q.symm w` lies in the
stable set of `r`. Let `y₀` lie in the stable set and `z₀` in the unstable set of `r`, and let
`yₙ → y₀` and `Tₙ → ∞` with `φ_{Tₙ} yₙ → z₀`. Give `B.stable` and `B.unstable` the norms of `g`
at `r`.

Then for every small `δ > 0` there are times `s₁` and `s` such that, with
`wₙ = B.addLEquiv.symm (B.q (φ_{s₁} yₙ))`, `w₀ = B.addLEquiv.symm (B.q (φ_{s₁} y₀))` and
`tₙ = Tₙ - s₁ - s`:

* the forward orbit of `φ_{s₁} y₀` lies in the source of `B.q`, with chart values in the open
  ball of radius `ρ`, and its readings `B.addLEquiv.symm (B.q ·)` lie in the open box
  `ball 0 δ ×ˢ ball 0 δ` of `B.stable × B.unstable`, with unstable coordinate `0`;
* the backward orbit of `φ_{-s} z₀` lies in the source of `B.q`, with readings in the open ball of
  radius `ρ`;
* `wₙ → w₀`, `B.read wₙ = φ_{s₁} yₙ` for large `n`, `B.read w₀ = φ_{s₁} y₀`, and
  `B.addL w₀` lies in the target of `B.q`;
* `tₙ → ∞`, and for large `n` the orbit of `B.read wₙ` lies in the source of `B.q`, with readings
  in the open box, at every time in `[0, tₙ]`;
* `φ_{tₙ} (B.read wₙ) → φ_{-s} z₀`. -/
theorem eventually_exists_passage_of_tendsto
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ (negGradientFlow g hf).stableSet r → w ∈ range B.P)
    {y₀ z₀ : M} (hy₀ : y₀ ∈ (negGradientFlow g hf).stableSet r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r) {y : ℕ → M} {T : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hyz : Tendsto (fun n ↦ negGradientFlow g hf (T n) (y n)) atTop (𝓝 z₀)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0, ∃ (s₁ s : ℝ) (w : ℕ → B.stable × B.unstable) (w₀ : B.stable × B.unstable)
      (t : ℕ → ℝ),
      (∀ n, w n = B.addLEquiv.symm (B.q (negGradientFlow g hf s₁ (y n)))) ∧
      w₀ = B.addLEquiv.symm (B.q (negGradientFlow g hf s₁ y₀)) ∧
      (∀ n, t n = T n - s₁ - s) ∧
      (∀ u, 0 ≤ u → negGradientFlow g hf u (negGradientFlow g hf s₁ y₀) ∈ B.q.source ∧
        ‖B.q (negGradientFlow g hf u (negGradientFlow g hf s₁ y₀))‖ < ρ) ∧
      (B.MapsToBox δ (Ici 0) w₀ ∧
        ∀ u, 0 ≤ u → B.readUnstable (negGradientFlow g hf u (B.read w₀)) = 0) ∧
      (∀ u ≤ 0, negGradientFlow g hf u (negGradientFlow g hf (-s) z₀) ∈ B.q.source ∧
        ‖B.q (negGradientFlow g hf u (negGradientFlow g hf (-s) z₀))‖ < ρ) ∧
      Tendsto w atTop (𝓝 w₀) ∧
      (∀ᶠ n in atTop, B.read (w n) = negGradientFlow g hf s₁ (y n)) ∧
      B.read w₀ = negGradientFlow g hf s₁ y₀ ∧ B.addL w₀ ∈ B.q.target ∧
      Tendsto t atTop atTop ∧
      (∀ᶠ n in atTop, B.MapsToBox δ (Icc 0 (t n)) (w n)) ∧
      Tendsto (fun n ↦ negGradientFlow g hf (t n) (B.read (w n))) atTop
        (𝓝 (negGradientFlow g hf (-s) z₀)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set φ := negGradientFlow g hf
  have hφc (t : ℝ) : Continuous (φ t) := φ.continuous continuous_const continuous_id
  obtain ⟨r₀, hr₀, hpass⟩ := B.exists_pos_forall_negGradientFlow_mem_box hr
  obtain ⟨r₁, hr₁, hfwd⟩ :=
    B.exists_pos_forall_nonneg_negGradientFlow_mem_box_of_mem_stableSet hr
  obtain ⟨r₂, hr₂, hbwd⟩ :=
    B.exists_pos_forall_nonpos_negGradientFlow_mem_box_of_mem_unstableSet hr
  filter_upwards [B.eventually_mapsTo_addL (ball_mem_nhds 0 hρ), self_mem_nhdsWithin]
    with δ hδρ (hδ : 0 < δ)
  set ε := min (min r₀ (min r₁ r₂)) (δ / 2)
  have hε : 0 < ε := lt_min (lt_min hr₀ (lt_min hr₁ hr₂)) (half_pos hδ)
  have hεr₀ : ε ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεr₁ : ε ≤ r₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεr₂ : ε ≤ r₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- A pair of the closed box of radius `ε` lies in the open box of radius `δ` and is read in
  -- the open ball of radius `ρ`.
  have hεδ (v : B.stable × B.unstable)
      (hv : v ∈ closedBall (0 : B.stable) ε ×ˢ closedBall (0 : B.unstable) ε) :
      v ∈ ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧ ‖B.addL v‖ < ρ := by
    have hεδ' : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    refine ⟨prod_mono (closedBall_subset_ball hεδ') (closedBall_subset_ball hεδ') hv, ?_⟩
    exact mem_ball_zero_iff.1 (hδρ (prod_mono (closedBall_subset_closedBall hεδ'.le)
      (closedBall_subset_closedBall hεδ'.le) hv))
  -- The points of the source of `B.q` read in the open box of radius `ε`.
  set O : Set M := B.q.source ∩ (fun x ↦ B.addLEquiv.symm (B.q x)) ⁻¹'
    (ball (0 : B.stable) ε ×ˢ ball (0 : B.unstable) ε)
  have hOo : IsOpen O := (B.addLEquiv.symm.continuous.comp_continuousOn B.q.continuousOn
    ).isOpen_inter_preimage B.q.open_source (isOpen_ball.prod isOpen_ball)
  have hrO : r ∈ O := ⟨B.mem_source, by simp [B.apply_self, hε]⟩
  have hOc {x : M} (hx : x ∈ O) :
      B.addLEquiv.symm (B.q x) ∈ closedBall (0 : B.stable) ε ×ˢ closedBall (0 : B.unstable) ε :=
    prod_mono ball_subset_closedBall ball_subset_closedBall hx.2
  -- The times `s₁` and `s`.
  obtain ⟨s₁, hs₁O⟩ := ((Flow.mem_stableSet.1 hy₀).eventually_mem (hOo.mem_nhds hrO)).exists
  obtain ⟨s, hsO⟩ := (((Flow.mem_unstableSet.1 hz₀).comp tendsto_neg_atTop_atBot)
    |>.eventually_mem (hOo.mem_nhds hrO)).exists
  simp only [Function.comp_apply] at hs₁O hsO
  have hy₁ : φ s₁ y₀ ∈ φ.stableSet r := (Flow.apply_mem_stableSet_iff φ s₁).2 hy₀
  have hx₀ : φ (-s) z₀ ∈ φ.unstableSet r := (Flow.apply_mem_unstableSet_iff φ (-s)).2 hz₀
  -- Eventually the orbits of `yₙ` lie in `O` at times `s₁` and `Tₙ - s`.
  have hyO : ∀ᶠ n in atTop, φ s₁ (y n) ∈ O :=
    ((hφc s₁).tendsto y₀).comp hy (hOo.mem_nhds hs₁O)
  have hxT : Tendsto (fun n ↦ φ (T n - s) (y n)) atTop (𝓝 (φ (-s) z₀)) := by
    refine (((hφc (-s)).tendsto z₀).comp hyz).congr fun n ↦ ?_
    rw [Function.comp_apply, ← Flow.map_add, neg_add_eq_sub]
  have hxO : ∀ᶠ n in atTop, φ (T n - s) (y n) ∈ O := hxT (hOo.mem_nhds hsO)
  have ht : Tendsto (fun n ↦ T n - s₁ - s) atTop atTop := by
    exact (tendsto_atTop_add_const_right _ (-(s₁ + s)) hT).congr fun n ↦ by ring
  have hTs (n : ℕ) : φ (T n - s₁ - s) (φ s₁ (y n)) = φ (T n - s) (y n) := by
    rw [← Flow.map_add, sub_sub, add_comm s₁ s, ← sub_sub, sub_add_cancel]
  have hreadn : ∀ᶠ n in atTop, B.read (B.addLEquiv.symm (B.q (φ s₁ (y n)))) = φ s₁ (y n) := by
    filter_upwards [hyO] with n hn using B.read_addLEquiv_symm_q hn.1
  have hread₀ : B.read (B.addLEquiv.symm (B.q (φ s₁ y₀))) = φ s₁ y₀ :=
    B.read_addLEquiv_symm_q hs₁O.1
  refine ⟨s₁, s, fun n ↦ B.addLEquiv.symm (B.q (φ s₁ (y n))),
    B.addLEquiv.symm (B.q (φ s₁ y₀)), fun n ↦ T n - s₁ - s, fun _ ↦ rfl, rfl, fun _ ↦ rfl,
    fun u hu ↦ ?_, ⟨mapsToBox_iff.2 fun u hu ↦ ?_, fun u hu ↦ ?_⟩, fun u hu ↦ ?_, ?_,
    hreadn, hread₀, ?_, ht, ?_, ?_⟩
  · obtain ⟨hsrc, hv⟩ := mapsToReading_iff.1 (hfwd ε hε hεr₁ _ hs₁O.1 (hOc hs₁O) hy₁) u hu
    exact ⟨hsrc, by simpa using (hεδ _ hv).2⟩
  · rw [hread₀]
    obtain ⟨hsrc, hv⟩ := mapsToReading_iff.1 (hfwd ε hε hεr₁ _ hs₁O.1 (hOc hs₁O) hy₁) u hu
    exact ⟨hsrc, (hεδ _ hv).1⟩
  · rw [hread₀]
    obtain ⟨hsrc, hv⟩ := mapsToReading_iff.1 (hfwd ε hε hεr₁ _ hs₁O.1 (hOc hs₁O) hy₁) u hu
    have hρv := (hεδ _ hv).2
    refine (B.q_mem_range_P_iff_readUnstable_eq_zero _).1 ?_
    -- The point lies in the stable set and is read in the ball of radius `ρ`, so on `range B.P`.
    refine hS _ (mem_closedBall_zero_iff.2 (by simpa using hρv.le)) ?_
    rw [B.q.left_inv hsrc]
    exact (Flow.apply_mem_stableSet_iff φ u).2 hy₁
  · obtain ⟨hsrc, hv⟩ := mapsToReading_iff.1 (hbwd ε hε hεr₂ _ hsO.1 (hOc hsO) hx₀) u hu
    exact ⟨hsrc, by simpa using (hεδ _ hv).2⟩
  · exact (B.addLEquiv.symm.continuous.tendsto _).comp
      (((B.q.continuousAt hs₁O.1).tendsto).comp (((hφc s₁).tendsto y₀).comp hy))
  · rw [addL_addLEquiv_symm]
    exact B.q.map_source hs₁O.1
  · filter_upwards [hyO, hxO, hreadn] with n hn hxn hrn
    refine mapsToBox_iff.2 fun u hu ↦ ?_
    rw [hrn]
    obtain ⟨hsrc, hv⟩ := mapsToReading_iff.1 (hpass ε hεr₀ _ hn.1 (hOc hn) _
      (by rw [hTs]; exact hxn.1) (by rw [hTs]; exact hOc hxn)) u hu
    exact ⟨hsrc, (hεδ _ hv).1⟩
  · refine hxT.congr' ?_
    filter_upwards [hreadn] with n hrn
    rw [hrn, hTs]

end NegGradientBoxChart

end SymplecticGeometry

end
