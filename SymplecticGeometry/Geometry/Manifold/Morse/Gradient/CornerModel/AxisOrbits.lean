/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.BoxFlow
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.Basic

/-!
# Orbits on the axes of a box tend to the critical point

Let `D.Φ j` be a flow on the box of radius `r ≤ D.r j` (`SymplecticGeometry.IsBoxFlow`) that
reads the negative gradient flow on `M` forward in box `j`
(`SymplecticGeometry.BoxChainData.ReadsFlow`), with the chart of box `j` defined on that box.
This file shows that the forward orbit of a point `(y, 0)` of the stable axis of the box, and the
backward orbit of a point `(0, v)` of its unstable axis, tend to `0`, provided that box `j`
reads them in the stable and in the unstable set of the critical point `D.c (j + 1)`.

The box estimates alone do not give this decay: `SymplecticGeometry.FlowBoxEstimates` allows the
stable coordinate to be contracted with the factor `k = 1`, while the decay of
`SymplecticGeometry.eventually_norm_fst_flow_le_of_forall_flow_mem` asks for `k < 1`. The proof
goes through the flow on `M` instead. Both orbits stay in the box for all times `t ≥ 0`, so box
`j` reads them as orbits of the flow on `M`, which tend to `D.c (j + 1)`. Near the critical point
the coordinates of a point read by the chart are recovered from its chart value
(`SymplecticGeometry.NegGradientBoxChart.tendsto_nhds_zero_of_tendsto_read`), so the orbits in the
box tend to `0`.

## Main results

* `SymplecticGeometry.BoxChainData.ReadsFlow.tendsto_Φ_mk_zero_right`: the forward orbit of a
  point `(y, 0)` of the box tends to `0`, and
  `SymplecticGeometry.BoxChainData.ReadsFlow.tendsto_Φ_neg_mk_zero_left`: so does the backward
  orbit of a point `(0, v)`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Metric Set Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

section BoxFlow

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- Backward from a point `(0, y)` of the box, its boundary included, an orbit of a flow on a box
of positive radius stays in the box. -/
private theorem IsBoxFlow.apply_neg_mk_zero_left_mem [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r)
    (hr : 0 < r) {y : Eᵤ} (hy : ‖y‖ ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    Φ (-t) (0, y) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  have hexp : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.1 = 0 → ‖x.2‖ ≤ ‖(Φ s x).2‖ := fun s hs x hx _ ↦ hΦ.norm_snd_le_norm_snd_apply s hs x hx
  rcases hy.lt_or_eq with hlt | heq
  · exact (forall_flow_neg_mem_of_fst_eq_zero hΦ.toIsBoxLocalFlow hexp (x := (0, y)) rfl hlt t
      ht).1
  have hy0 : y ≠ 0 := fun h ↦ hr.ne (by simpa [h] using heq)
  have hy' : ((0 : Eₛ), y) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨mem_closedBall_self hr.le, mem_closedBall_zero_iff.2 hy⟩
  rcases ht.eq_or_lt with rfl | ht₀
  · rw [neg_zero, hΦ.map_zero _ hy']
    exact hy'
  rcases le_or_gt t 1 with ht₁ | ht₁
  · exact (hΦ.apply_neg_mem_and_norm_snd_lt hy hy0 ⟨ht₀, ht₁⟩).1
  -- After the time `1` backward, the orbit is strictly inside the box on the unstable axis.
  obtain ⟨hwK, hw0, hwr⟩ := hΦ.apply_neg_mem_and_norm_snd_lt hy hy0 ⟨one_pos, le_rfl⟩
  rw [show -t = -(t - 1) + -1 by ring, hΦ.map_add _ _ _ hy' hwK]
  exact (forall_flow_neg_mem_of_fst_eq_zero hΦ.toIsBoxLocalFlow hexp hw0 (hwr.trans_le hy)
    (t - 1) (by linarith)).1

end BoxFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}

namespace BoxChainData

variable {D : BoxChainData g hf} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Forward on the stable axis, an orbit in a box tends to the critical point.** Let each
`Φ i` read the negative gradient flow forward in box `i` (`BoxChainData.ReadsFlow`), let `D.Φ j`
be a flow on the box of radius `r ≤ D.r j` (`IsBoxFlow`) on which the chart of box `j` is
defined, and let `‖y‖ ≤ r`. If box `j` reads `(y, 0)` in the stable set of `D.c (j + 1)`, then
the orbit of `(y, 0)` under `D.Φ j` tends to `0` as `t → ∞`. -/
theorem ReadsFlow.tendsto_Φ_mk_zero_right (hΦ : D.ReadsFlow) {j : ℕ} {r : ℝ} (hr : r ≤ D.r j)
    (hbox : IsBoxFlow (D.Φ j) r)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r)
      (D.B j).q.target)
    {y : (D.B j).stable} (hy : ‖y‖ ≤ r)
    (hS : (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1))) :
    Tendsto (fun t ↦ D.Φ j t (y, 0)) atTop (𝓝 0) := by
  have hy' : (y, (0 : (D.B j).unstable)) ∈ closedBall 0 r ×ˢ closedBall 0 r :=
    ⟨mem_closedBall_zero_iff.2 hy, mem_closedBall_self ((norm_nonneg y).trans hy)⟩
  have hmem : ∀ t, 0 ≤ t → D.Φ j t (y, 0) ∈ closedBall 0 r ×ˢ closedBall 0 r :=
    fun t ht ↦ (hbox.apply_mem_and_snd_eq_zero hy' rfl ht).1
  refine (D.B j).tendsto_nhds_zero_of_tendsto_read ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using hread (hmem t ht)
  -- Box `j` reads the orbit as the orbit of the flow on `M`, which tends to `D.c (j + 1)`.
  refine (Flow.mem_stableSet.1 hS).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact D.readsFlow_def.1 hΦ j t _ ht fun u hu ↦
    prod_mono (closedBall_subset_closedBall hr) (closedBall_subset_closedBall hr) (hmem u hu.1)

/-- **Backward on the unstable axis, an orbit in a box tends to the critical point.** Let each
`Φ i` read the negative gradient flow forward in box `i` (`BoxChainData.ReadsFlow`), let `D.Φ j`
be a flow on the box of radius `r ≤ D.r j`, `r > 0` (`IsBoxFlow`), on which the chart of box `j`
is defined, and let `‖v‖ ≤ r`. If box `j` reads `(0, v)` in the unstable set of `D.c (j + 1)`,
then the backward orbit `t ↦ D.Φ j (-t) (0, v)` tends to `0` as `t → ∞`. -/
theorem ReadsFlow.tendsto_Φ_neg_mk_zero_left (hΦ : D.ReadsFlow) {j : ℕ} {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ D.r j) (hbox : IsBoxFlow (D.Φ j) r)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r)
      (D.B j).q.target)
    {v : (D.B j).unstable} (hv : ‖v‖ ≤ r)
    (hU : (D.B j).read (0, v) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1))) :
    Tendsto (fun t ↦ D.Φ j (-t) (0, v)) atTop (𝓝 0) := by
  have hv' : ((0 : (D.B j).stable), v) ∈ closedBall 0 r ×ˢ closedBall 0 r :=
    ⟨mem_closedBall_self hr₀.le, mem_closedBall_zero_iff.2 hv⟩
  have hmem : ∀ t, 0 ≤ t → D.Φ j (-t) (0, v) ∈ closedBall 0 r ×ˢ closedBall 0 r :=
    fun t ht ↦ hbox.apply_neg_mk_zero_left_mem hr₀ hv ht
  refine (D.B j).tendsto_nhds_zero_of_tendsto_read ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using hread (hmem t ht)
  -- Box `j` reads `D.Φ j (-t) (0, v)` as the image of the point read as `(0, v)` under the flow
  -- on `M` for the time `-t`, which tends to `D.c (j + 1)`.
  refine ((Flow.mem_unstableSet.1 hU).comp tendsto_neg_atTop_atBot).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  -- The forward orbit of `D.Φ j (-t) (0, v)` over `[0, t]` is the backward orbit of `(0, v)`.
  have hseg : ∀ u ∈ Icc 0 t, D.Φ j u (D.Φ j (-t) (0, v)) ∈ closedBall 0 r ×ˢ closedBall 0 r :=
    fun u hu ↦ by
      rw [← hbox.map_add u (-t) _ hv' (hmem t ht), show u + -t = -(t - u) by ring]
      exact hmem _ (sub_nonneg.2 hu.2)
  have hback : D.Φ j t (D.Φ j (-t) (0, v)) = (0, v) := by
    rw [← hbox.map_add t (-t) _ hv' (hmem t ht), add_neg_cancel, hbox.map_zero _ hv']
  have hflow := D.readsFlow_def.1 hΦ j t _ ht fun u hu ↦
    prod_mono (closedBall_subset_closedBall hr) (closedBall_subset_closedBall hr) (hseg u hu)
  rw [hback] at hflow
  rw [Function.comp_apply, ← hflow, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

end BoxChainData

end SymplecticGeometry

end
