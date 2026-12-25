/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Confinement
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.AxisOrbits
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.BoxOrbits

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
(`NegGradientBoxChart.exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq`).
So the passage is cut into three stretches. Near `(y₁, 0)` the orbit of `D.Φ j` follows the orbit
of `(y₁, 0)`, which tends to `0`, for a fixed time `T₁`, and ends in a box of radius `ε` small
enough for that confinement lemma
(`SymplecticGeometry.IsBoxFlow.eventually_forall_apply_mem_and_tendsto`,
`SymplecticGeometry.BoxChainData.ReadsFlow.tendsto_Φ_mk_zero`). Near `(0, v₁)` the same holds
backward in time over a fixed time `T₂`
(`SymplecticGeometry.IsBoxFlow.forall_apply_neg_mem_and_eventually_apply_neg_mem`,
`SymplecticGeometry.BoxChainData.ReadsFlow.tendsto_Φ_neg_zero_mk`). In between, the flow on `M`
stays in the box of radius `ε` by the confinement lemma, so it is read from an orbit of `D.Φ j`
(`SymplecticGeometry.BoxChainData.ReadsFlow.forall_Φ_mem_box`), and the injectivity of the
reading and the group law glue the three stretches.

The confinement lemma measures the box with the metric `g` at the critical point, so the norms of
the box are those of the Riemannian structure that `g` defines.

## Main results

* `SymplecticGeometry.BoxChainData.ReadsFlow.exists_forall_Φ_mem_box_and_Φ_eq`: a passage of the
  flow on `M` through box `j` from near `(y₁, 0)` to near `(0, v₁)` in a long enough time is read
  from an orbit of `D.Φ j` that stays in the box.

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

variable {D : BoxChainData g hf} [inst : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **A long passage through a box from near its stable axis to near its unstable axis is an
orbit of the box flow.** Let the Riemannian structure be that of `g`, let each `Φ i` read the
negative gradient flow forward in box `i` (`BoxChainData.ReadsFlow`), let `D.Φ j` be a flow on the
box of radius `r`, `0 < r ≤ D.r j` (`IsBoxFlow`), on which the chart of box `j` is defined, at a
nondegenerate critical point `D.c (j + 1)`. Let `‖y₁‖ ≤ r` and `‖v₁‖ ≤ r`, and let box `j` read
`(y₁, 0)` in the stable set and `(0, v₁)` in the unstable set of `D.c (j + 1)`. Then there are
neighbourhoods `N'` of `(y₁, 0)` and `V'` of `(0, v₁)` and a time `T` such that for all `z ∈ N'`
and `z' ∈ V'` in the box and all `t ≥ T`, if the flow on `M` for the time `t` carries the point
that box `j` reads as `z` to the point that it reads as `z'`, then the orbit of `z` under `D.Φ j`
stays in the box over `[0, t]` and `D.Φ j t z = z'`. -/
theorem ReadsFlow.exists_forall_Φ_mem_box_and_Φ_eq (hg : inst = ⟨g.toRiemannianMetric⟩)
    (hΦ : D.ReadsFlow) {j : ℕ} {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ D.r j)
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
  set K := closedBall (0 : (D.B j).stable) r ×ˢ closedBall (0 : (D.B j).unstable) r
  set φ := negGradientFlow g hf
  -- A radius `ε` at which passages of the flow on `M` through the box stay in the box. This is
  -- where the norms of the box have to be those of `g`.
  obtain ⟨r₀, hr₀', hconf⟩ : ∃ r₀ > 0, ∀ ρ, ρ ≤ r₀ →
      ∀ z ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ closedBall (0 : (D.B j).unstable) ρ,
      ∀ z' ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ closedBall (0 : (D.B j).unstable) ρ, ∀ t,
      φ t ((D.B j).read z) = (D.B j).read z' →
      ∀ s ∈ Icc 0 t,
        ∃ y ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ closedBall (0 : (D.B j).unstable) ρ,
        (D.B j).addL y ∈ (D.B j).q.target ∧ φ s ((D.B j).read z) = (D.B j).read y := by
    subst hg
    exact (D.B j).exists_pos_forall_exists_mem_box_of_negGradientFlow_read_eq hc
  set ε := min r₀ (r / 2)
  have hε : 0 < ε := lt_min hr₀' (half_pos hr₀)
  have hεr : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  set Kε := closedBall (0 : (D.B j).stable) ε ×ˢ closedBall (0 : (D.B j).unstable) ε
  have hKε : Kε ⊆ K := Set.prod_mono (closedBall_subset_closedBall hεr.le)
    (closedBall_subset_closedBall hεr.le)
  have hKD : K ⊆ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) :=
    Set.prod_mono (closedBall_subset_closedBall hr) (closedBall_subset_closedBall hr)
  have hball : ball (0 : (D.B j).stable × (D.B j).unstable) ε ⊆ Kε := fun p hp ↦
    ⟨mem_closedBall_zero_iff.2 ((norm_fst_le p).trans (mem_ball_zero_iff.1 hp).le),
      mem_closedBall_zero_iff.2 ((norm_snd_le p).trans (mem_ball_zero_iff.1 hp).le)⟩
  -- Entry: a time `T₁` at which the orbit of `(y₁, 0)` is in the open `ε`-ball, and orbits from
  -- near `(y₁, 0)` that stay in the box over `[0, T₁]` and end in the `ε`-box.
  obtain ⟨T₁, hT₁, hT₁ε⟩ : ∃ T₁, 0 ≤ T₁ ∧ D.Φ j T₁ (y₁, 0) ∈ ball 0 ε :=
    (((hΦ.tendsto_Φ_mk_zero hr hbox hread hy₁ hS).eventually (ball_mem_nhds 0 hε)).and
      (eventually_ge_atTop 0)).exists.imp fun _ h ↦ ⟨h.2, h.1⟩
  have hq : (y₁, (0 : (D.B j).unstable)) ∈ K :=
    ⟨mem_closedBall_zero_iff.2 hy₁, mem_closedBall_self hr₀.le⟩
  obtain ⟨hseg₁, htend₁⟩ := hbox.eventually_forall_apply_mem_and_tendsto hq rfl hT₁
  obtain ⟨N', hN', hN'P⟩ := (eventually_nhdsWithin_iff.1 (hseg₁.and
    (htend₁.eventually (isOpen_ball.mem_nhds hT₁ε)))).exists_mem
  -- Exit: the same backward from `(0, v₁)`, over a time `T₂`.
  obtain ⟨T₂, hT₂, hT₂ε⟩ : ∃ T₂, 0 ≤ T₂ ∧ D.Φ j (-T₂) (0, v₁) ∈ ball 0 ε :=
    (((hΦ.tendsto_Φ_neg_zero_mk hr hbox hread hv₁ hU).eventually (ball_mem_nhds 0 hε)).and
      (eventually_ge_atTop 0)).exists.imp fun _ h ↦ ⟨h.2, h.1⟩
  obtain ⟨-, hexit⟩ := hbox.forall_apply_neg_mem_and_eventually_apply_neg_mem hv₁ hT₂
    (isOpen_ball.mem_nhds hT₂ε)
  obtain ⟨V', hV', hV'P⟩ := hexit.exists_mem
  refine ⟨N', hN', V', hV', T₁ + T₂, fun z hzN hz z' hzV hz' t ht hzz' ↦ ?_⟩
  obtain ⟨hzseg, hzε⟩ := hN'P z hzN hz
  obtain ⟨-, hz'ε, hz'seg, hz'ret⟩ := hV'P z' hzV hz'
  set w := D.Φ j T₁ z
  set w' := D.Φ j (-T₂) z'
  set m := t - T₁ - T₂
  have hm : 0 ≤ m := by linarith
  have hw : w ∈ Kε := hball hzε
  have hw' : w' ∈ Kε := hball hz'ε
  -- The flow on `M` reads the entry and the exit stretches.
  have hφ₁ : φ T₁ ((D.B j).read z) = (D.B j).read w :=
    D.readsFlow_def.1 hΦ j T₁ z hT₁ fun u hu ↦ hKD (hzseg u hu)
  have hφ₂ : φ T₂ ((D.B j).read w') = (D.B j).read z' := by
    rw [← hz'ret]
    exact D.readsFlow_def.1 hΦ j T₂ w' hT₂ fun u hu ↦ hKD (hz'seg u hu)
  -- So the flow on `M` carries the point read as `w` to the point read as `w'` in the time `m`.
  have hφm : φ m ((D.B j).read w) = (D.B j).read w' := by
    refine (φ.toHomeomorph T₂).injective ?_
    rw [Flow.toHomeomorph_apply, Flow.toHomeomorph_apply, hφ₂, ← hφ₁, ← Flow.map_add,
      ← Flow.map_add, ← hzz']
    congr 1
    ring
  -- Middle: by confinement, that stretch stays in the `ε`-box, so it is an orbit of `D.Φ j`.
  have hreadε : MapsTo (D.B j).addL Kε (D.B j).q.target := hread.mono_left hKε
  have hflow := hconf ε (min_le_left _ _) w hw w' hw' m hφm
  have hmid := hΦ.forall_Φ_mem_box (hεr.trans_le hr) (hbox.toIsBoxLocalFlow.mono hεr.le) hreadε hw
    fun s hs ↦ (hflow s hs).imp fun y hy ↦ ⟨hy.1, hy.2.2⟩
  have hmw : D.Φ j m w = w' := by
    refine (D.B j).injOn_read (s := (D.B j).addL ⁻¹' (D.B j).q.target) (fun _ h ↦ h)
      (hreadε (hmid m ⟨hm, le_rfl⟩)) (hreadε hw') ?_
    rw [hΦ.read_Φ_eq_negGradientFlow (hεr.trans_le hr) (hbox.toIsBoxLocalFlow.mono hεr.le) hreadε
      hw hm fun s hs ↦ (hflow s hs).imp fun y hy ↦ ⟨hy.1, hy.2.2⟩, hφm]
  -- Gluing the three stretches with the group law.
  have hwK : w ∈ K := hKε hw
  have hsplit₁ : ∀ u, D.Φ j (u + T₁) z = D.Φ j u w := fun u ↦ hbox.map_add u T₁ z hz hwK
  have hsplit₂ : ∀ u, D.Φ j u w' = D.Φ j (u + m + T₁) z := fun u ↦ by
    rw [hsplit₁, ← hmw, hbox.map_add u m w hwK (hmw ▸ hKε hw')]
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · rcases le_or_gt u T₁ with h₁ | h₁
    · exact hzseg u ⟨hu.1, h₁⟩
    rcases le_or_gt u (m + T₁) with h₂ | h₂
    · rw [← sub_add_cancel u T₁, hsplit₁]
      exact hKε (hmid _ ⟨by linarith, by linarith⟩)
    · have := hz'seg (u - m - T₁) ⟨by linarith, by linarith [hu.2]⟩
      rwa [hsplit₂, show u - m - T₁ + m + T₁ = u by ring] at this
  · rw [← hz'ret, hsplit₂, show T₂ + m + T₁ = t by ring]

end BoxChainData

end SymplecticGeometry

end
