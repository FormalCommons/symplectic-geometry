/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.AxisOrbits
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.BoxOrbits
import SymplecticGeometry.Analysis.Normed.Group.Prod

/-!
# A long passage through a box is an orbit of the box flow

Let `D.Φ j` be a flow on the box of radius `r ≤ D.r j` (`SymplecticGeometry.IsBoxFlow`) that reads
the negative gradient flow on `M` forward in box `j` (`SymplecticGeometry.BoxChainData.ReadsFlow`),
and let `(y₁, 0)` and `(0, v₁)` be points of the stable and of the unstable axis of that box, its
boundary allowed, that box `j` reads in the stable and in the unstable set of the critical point.
This file shows that an orbit of the flow on `M` that goes, in a long enough time, from a point
that box `j` reads near `(y₁, 0)` to one that it reads near `(0, v₁)` is read from an orbit of
`D.Φ j` that stays in the box.

The radius `r` may be larger than the radius below which a passage of the flow on `M` through the
box is known to stay in it
(`NegGradientBoxChart.exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq_of_pos`).
So the passage is cut into three stretches. Near `(y₁, 0)` the orbit of `D.Φ j` follows the orbit
of `(y₁, 0)`, which tends to `0`, for a fixed time `T₁`, and ends in a box of radius `ε` small
enough for that confinement lemma
(`SymplecticGeometry.IsBoxFlow.eventually_forall_apply_mem_and_tendsto`,
`SymplecticGeometry.BoxChainData.ReadsFlow.tendsto_Φ_mk_zero`). Near `(0, v₁)` the same holds
backward in time over a fixed time `T₂`
(`SymplecticGeometry.IsBoxFlow.forall_apply_neg_mem_and_eventually_apply_neg_mem`,
`SymplecticGeometry.BoxChainData.ReadsFlow.tendsto_Φ_neg_zero_mk`). In between, the passage of the
flow on `M` from the `ε`-box to the `ε`-box is read from an orbit of `D.Φ j` that stays in the box
(`BoxChainData.ReadsFlow.exists_pos_forall_Φ_mem_box_and_Φ_eq_of_negGradientFlow_read_eq`),
and the group law glues the three stretches.

The norms of the box are those of the ambient Riemannian structure. The confinement lemma measures
boxes with the metric `g` at the critical point, and the two norms are equivalent, which is where
the change of radius in the middle stretch comes from.

## Main results

* `SymplecticGeometry.BoxChainData.ReadsFlow.exists_forall_Φ_mem_box_and_Φ_eq`: a passage of the
  flow on `M` through box `j` from near `(y₁, 0)` to near `(0, v₁)` in a long enough time is read
  from an orbit of `D.Φ j` that stays in the box.
* `SymplecticGeometry.BoxChainData.ReadsFlow.exists_nhds_forall_Φ_mem_ball_of_mem_stableSet` and
  `SymplecticGeometry.BoxChainData.ReadsFlow.exists_nhds_forall_Φ_neg_mem_ball_of_mem_unstableSet`:
  the entry and the exit stretches, between the box and a small ball.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}

namespace BoxChainData

variable {D : BoxChainData g hf} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Entry into a small box from near the stable axis.** Let each `Φ i` read the negative
gradient flow forward in box `i` (`BoxChainData.ReadsFlow`), let `D.Φ j` be a flow on the box of
radius `r ≤ D.r j` (`IsBoxFlow`), on which the chart of box `j` is defined, and let box `j` read
`(y₁, 0)`, with `‖y₁‖ ≤ r`, in the stable set of `D.c (j + 1)`. Then for every `ε > 0` there are
a time `T ≥ 0` and a neighbourhood `N` of `(y₁, 0)` such that the orbit under `D.Φ j` of each
`z ∈ N` in the box stays in the box over `[0, T]` and is in the open ball of radius `ε` at
time `T`. -/
theorem ReadsFlow.exists_nhds_forall_Φ_mem_ball_of_mem_stableSet
    (hΦ : D.ReadsFlow) {j : ℕ} {r : ℝ} (hr : r ≤ D.r j)
    (hbox : IsBoxFlow (D.Φ j) r)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r)
      (D.B j).q.target)
    {y₁ : (D.B j).stable} (hy₁ : ‖y₁‖ ≤ r)
    (hS : (D.B j).read (y₁, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T, 0 ≤ T ∧ ∃ N ∈ 𝓝 (y₁, (0 : (D.B j).unstable)),
      ∀ z ∈ N, z ∈ closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r →
        (∀ u ∈ Icc 0 T, D.Φ j u z ∈ closedBall 0 r ×ˢ closedBall 0 r) ∧
          D.Φ j T z ∈ ball 0 ε := by
  -- The orbit of `(y₁, 0)` tends to `0`, and orbits from near it follow it for a fixed time.
  obtain ⟨T, hTε, hT⟩ := (((hΦ.tendsto_Φ_mk_zero hr hbox hread hy₁ hS).eventually
    (ball_mem_nhds 0 hε)).and (eventually_ge_atTop 0)).exists
  have hq : (y₁, (0 : (D.B j).unstable)) ∈ closedBall 0 r ×ˢ closedBall 0 r :=
    Prod.mk_zero_mem_closedBall_prod_iff.2 hy₁
  obtain ⟨hseg, htend⟩ := hbox.eventually_forall_apply_mem_and_tendsto hq rfl hT
  exact ⟨T, hT, (eventually_nhdsWithin_iff.1
    (hseg.and (htend.eventually (isOpen_ball.mem_nhds hTε)))).exists_mem⟩

/-- **Exit from a small box towards the unstable axis.** Let each `Φ i` read the negative
gradient flow forward in box `i` (`BoxChainData.ReadsFlow`), let `D.Φ j` be a flow on the box of
radius `r ≤ D.r j` (`IsBoxFlow`), on which the chart of box `j` is defined, and let box `j` read
`(0, v₁)`, with `‖v₁‖ ≤ r`, in the unstable set of `D.c (j + 1)`. Then for every `ε > 0` there
are a time `T ≥ 0` and a neighbourhood `V` of `(0, v₁)` such that for each `z' ∈ V` in the box,
`w = D.Φ j (-T) z'` is in the open ball of radius `ε`, its orbit stays in the box over `[0, T]`,
and `D.Φ j T w = z'`. -/
theorem ReadsFlow.exists_nhds_forall_Φ_neg_mem_ball_of_mem_unstableSet
    (hΦ : D.ReadsFlow) {j : ℕ} {r : ℝ} (hr : r ≤ D.r j)
    (hbox : IsBoxFlow (D.Φ j) r)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r)
      (D.B j).q.target)
    {v₁ : (D.B j).unstable} (hv₁ : ‖v₁‖ ≤ r)
    (hU : (D.B j).read (0, v₁) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T, 0 ≤ T ∧ ∃ V ∈ 𝓝 ((0 : (D.B j).stable), v₁),
      ∀ z' ∈ V, z' ∈ closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r →
        D.Φ j (-T) z' ∈ ball 0 ε ∧
          (∀ u ∈ Icc 0 T, D.Φ j u (D.Φ j (-T) z') ∈ closedBall 0 r ×ˢ closedBall 0 r) ∧
          D.Φ j T (D.Φ j (-T) z') = z' := by
  -- The orbit of `(0, v₁)` tends to `0` backward, and orbits from near it follow it.
  obtain ⟨T, hTε, hT⟩ := (((hΦ.tendsto_Φ_neg_zero_mk hr hbox hread hv₁ hU).eventually
    (ball_mem_nhds 0 hε)).and (eventually_ge_atTop 0)).exists
  obtain ⟨-, hexit⟩ := hbox.forall_apply_neg_mem_and_eventually_apply_neg_mem hv₁ hT
    (isOpen_ball.mem_nhds hTε)
  obtain ⟨V, hV, hVP⟩ := hexit.exists_mem
  exact ⟨T, hT, V, hV, fun z' hz'V hz' ↦ (hVP z' hz'V hz').2⟩

/-- **A long passage through a box from near its stable axis to near its unstable axis is an
orbit of the box flow.** Let each `Φ i` read the negative gradient flow forward in box `i`
(`BoxChainData.ReadsFlow`), let `D.Φ j` be a flow on the box of radius `r`, `0 < r ≤ D.r j`
(`IsBoxFlow`), on which the chart of box `j` is defined, at a nondegenerate critical point
`D.c (j + 1)`. Let `‖y₁‖ ≤ r` and `‖v₁‖ ≤ r`, and let box `j` read `(y₁, 0)` in the stable set and
`(0, v₁)` in the unstable set of `D.c (j + 1)`. Then there are neighbourhoods `N'` of `(y₁, 0)`
and `V'` of `(0, v₁)` and a time `T` such that for all `z ∈ N'` and `z' ∈ V'` in the box and all
`t ≥ T`, if the flow on `M` for the time `t` carries the point that box `j` reads as `z` to the
point that it reads as `z'`, then the orbit of `z` under `D.Φ j` stays in the box over `[0, t]`
and `D.Φ j t z = z'`. The norms of the box are those of the ambient Riemannian structure, which
need not be that of `g`. -/
theorem ReadsFlow.exists_forall_Φ_mem_box_and_Φ_eq (hΦ : D.ReadsFlow) {j : ℕ} {r : ℝ}
    (hr₀ : 0 < r) (hr : r ≤ D.r j)
    (hbox : IsBoxFlow (D.Φ j) r)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r)
      (D.B j).q.target)
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    {y₁ : (D.B j).stable} (hy₁ : ‖y₁‖ ≤ r)
    (hS : (D.B j).read (y₁, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    {v₁ : (D.B j).unstable} (hv₁ : ‖v₁‖ ≤ r)
    (hU : (D.B j).read (0, v₁) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1))) :
    ∃ N' ∈ 𝓝 (y₁, (0 : (D.B j).unstable)), ∃ V' ∈ 𝓝 ((0 : (D.B j).stable), v₁), ∃ T : ℝ,
      ∀ z ∈ N', z ∈ closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r →
      ∀ z' ∈ V', z' ∈ closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r →
      ∀ t, T ≤ t → negGradientFlow g hf t ((D.B j).read z) = (D.B j).read z' →
        (∀ u ∈ Icc 0 t, D.Φ j u z ∈ closedBall 0 r ×ˢ closedBall 0 r) ∧ D.Φ j t z = z' := by
  have hr₂ : r / 2 < r := half_lt_self hr₀
  have hKD : closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r ⊆
      closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) := by gcongr
  have hK₂ : closedBall (0 : (D.B j).stable) (r / 2) ×ˢ closedBall (0 : (D.B j).unstable) (r / 2) ⊆
      closedBall 0 r ×ˢ closedBall 0 r := by gcongr
  set K := closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r
  -- A radius `ε ≤ r / 2` such that a passage of the flow on `M` between points of the `ε`-box is
  -- an orbit of `D.Φ j` that stays in the box of radius `r / 2`.
  obtain ⟨ε, ⟨hε, hεr⟩, hmid⟩ :=
    hΦ.exists_pos_forall_Φ_mem_box_and_Φ_eq_of_negGradientFlow_read_eq (half_pos hr₀)
      (hr₂.trans_le hr) (hbox.toIsBoxLocalFlow.mono hr₂.le) (hread.mono_left hK₂) hc
  have hball : ball (0 : (D.B j).stable × (D.B j).unstable) ε ⊆
      closedBall (0 : (D.B j).stable) ε ×ˢ closedBall (0 : (D.B j).unstable) ε := by
    rw [closedBall_prod_same, Prod.mk_zero_zero]
    exact ball_subset_closedBall
  have hεK : closedBall (0 : (D.B j).stable) ε ×ˢ closedBall (0 : (D.B j).unstable) ε ⊆ K :=
    (by gcongr : _ ⊆ closedBall _ (r / 2) ×ˢ closedBall _ (r / 2)).trans hK₂
  -- Entry over a time `T₁` and exit over a time `T₂`, between the box and the open `ε`-ball.
  obtain ⟨T₁, hT₁, N', hN', hN'P⟩ :=
    hΦ.exists_nhds_forall_Φ_mem_ball_of_mem_stableSet hr hbox hread hy₁ hS hε
  obtain ⟨T₂, hT₂, V', hV', hV'P⟩ :=
    hΦ.exists_nhds_forall_Φ_neg_mem_ball_of_mem_unstableSet hr hbox hread hv₁ hU hε
  refine ⟨N', hN', V', hV', T₁ + T₂, fun z hzN hz z' hzV hz' t ht hzz' ↦ ?_⟩
  obtain ⟨hzseg, hzε⟩ := hN'P z hzN hz
  obtain ⟨hz'ε, hz'seg, hz'ret⟩ := hV'P z' hzV hz'
  set w := D.Φ j T₁ z
  set w' := D.Φ j (-T₂) z'
  set m := t - T₁ - T₂
  have hm : 0 ≤ m := by linarith
  have hw := hball hzε
  have hw' := hball hz'ε
  -- The flow on `M` reads the entry and the exit stretches.
  have hφ₁ : negGradientFlow g hf T₁ ((D.B j).read z) = (D.B j).read w :=
    (D.readsFlow_def.1 hΦ j).negGradientFlow_read_eq (t := T₁) (y := z) hT₁ fun u hu ↦
      hKD (hzseg u hu)
  have hφ₂ : negGradientFlow g hf T₂ ((D.B j).read w') = (D.B j).read z' := by
    rw [← hz'ret]
    exact (D.readsFlow_def.1 hΦ j).negGradientFlow_read_eq (t := T₂) (y := w') hT₂ fun u hu ↦
      hKD (hz'seg u hu)
  -- So the flow on `M` carries the point read as `w` to the point read as `w'` in the time `m`.
  have hφm : negGradientFlow g hf m ((D.B j).read w) = (D.B j).read w' := by
    refine ((negGradientFlow g hf).toHomeomorph T₂).injective ?_
    rw [Flow.toHomeomorph_apply, Flow.toHomeomorph_apply, hφ₂, ← hφ₁, ← Flow.map_add,
      ← Flow.map_add, ← hzz']
    congr 1
    ring
  -- Middle: that passage is an orbit of `D.Φ j` in the box.
  obtain ⟨hmidseg, hmw⟩ := hmid w hw w' hw' m hm hφm
  -- Gluing the three stretches with the group law.
  have hsplit₁ : ∀ u, D.Φ j (u + T₁) z = D.Φ j u w := fun u ↦ hbox.map_add u T₁ z hz (hεK hw)
  have hsplit₂ : ∀ u, D.Φ j u w' = D.Φ j (u + m + T₁) z := fun u ↦ by
    rw [hsplit₁, ← hmw, hbox.map_add u m w (hεK hw) (hmw ▸ hεK hw')]
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · rcases le_or_gt u T₁ with h₁ | h₁
    · exact hzseg u ⟨hu.1, h₁⟩
    rcases le_or_gt u (m + T₁) with h₂ | h₂
    · rw [← sub_add_cancel u T₁, hsplit₁]
      exact hK₂ (hmidseg _ ⟨by linarith, by linarith⟩)
    · have := hz'seg (u - m - T₁) ⟨by linarith, by linarith [hu.2]⟩
      rwa [hsplit₂, show u - m - T₁ + m + T₁ = u by ring] at this
  · rw [← hz'ret, hsplit₂, show T₂ + m + T₁ = t by ring]

end BoxChainData

end SymplecticGeometry

end
