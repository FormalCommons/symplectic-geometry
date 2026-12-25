/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.BoxPassage
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainPassage

/-!
# The gluing through several boxes: a piece of one box at a positive parameter near the broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, and `u₀` the broken trajectory from `p` to `q` that its points on dense levels record.
Let `e` and `o` be the entrance and exit points of `P (0, s, v₀)` in box `j`, read from `(y₁, 0)`
and `(0, v₁)`. This file builds, for a broken trajectory `u` near `u₀` that does not stop at the
critical point `D.c (j + 1)` (its transit time between the levels of `e` and `o` is finite), the
segments of the box flow `D.Φ j` that `SymplecticGeometry.BoxChainData.segmentPieces` reads along
`u`: from every point of the box that is read near `e` on the orbit of `u`, the box flow runs, in
a time as long as we like, to a point read near `o` on the orbit of `u`, and stays in the box.

The proof puts three facts together:
* the transit time of `u` from the level of `e` to the level of `o` tends to `∞`
  (`BoxChainData.IsGluingTower.tendsto_exp_neg_brokenTrajectoryTransitTime_entrance_exit`), while
  the time from a point near `e` to the level of `e` stays small, since the crossing time of that
  level is continuous at the non-critical point `e` and vanishes there
  (`SymplecticGeometry.contMDiffAt_levelCrossingTime_negGradientFlow`);
* the point of `u` on the level of `o` tends to `o`
  (`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq`); flowing it
  back for a short time gives a point near a point read from the unstable factor strictly inside
  the box, even when `o` lies on its boundary
  (`SymplecticGeometry.BoxChainData.exists_read_zero_eq_negGradientFlow_neg_mem_interior`);
* a long passage of the flow on `M` from near the stable axis to near the unstable axis of the box
  is read from an orbit of `D.Φ j` that stays in the box
  (`BoxChainData.ReadsFlow.exists_forall_Φ_mem_box_and_Φ_eq`).

## Main results

* `BoxChainData.IsGluingTower.exists_nhds_eventually_mem_segmentPieces`: near `u₀`, a broken
  trajectory that passes box `j` in a finite time gives pieces of box `j` at times `≥ t₀`, from
  the points of the box read near `e` on its orbit to points near `o` on its orbit.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}

open Filter Metric Topology

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {ι : Type*} {lv : ι → ℝ}
  {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
  {v₀ : (D.B n).unstable} {p q : M}

/-- **Near the broken chain, a broken trajectory that passes a box in a finite time gives long
pieces of that box.** Under the hypotheses of
`BoxChainData.IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff`, let
`e` and `o` be the entrance and exit points of `P (0, s, v₀)` for its box `j ≤ n`. Let `D.Φ j`
read the flow in box `j` (`BoxChainData.ReadsFlow`) and be a flow on the box of radius
`r₁`, `0 < r₁ ≤ D.r j` (`SymplecticGeometry.IsBoxFlow`), read by box `j` inside its chart, at a
nondegenerate critical point `D.c (j + 1)`; the tower gives these at its radius `r j`
(`BoxChainData.IsGluingTower.isBoxFlow`, `BoxChainData.IsGluingTower.mapsTo_addL`).
Let `e` be read from `(y₁, 0)` and `o` from `(0, v₁)`, with `‖y₁‖, ‖v₁‖ ≤ r₁`, and let `e` lie in
the stable and `o` in the unstable set of `D.c (j + 1)`.

Then for every time `t₀` and every neighbourhood `V` of `o` there is a neighbourhood `N` of `e`
with the following property. For every broken trajectory `u` from `p` to `q` near the one
recorded by `P (0, s, v₀)` whose transit time from the level of `e` to the level of `o` is finite,
and every point `z` of the box of radius `r₁` with `‖z.2‖ ≤ ρ₁` that box `j` reads in `N` on
the orbit of the point of `u` on the level of `e`, there is a time `t ≥ t₀` such that the point
`y` read from `D.Φ j t z` lies in `V` and on the orbit of the point of `u` on the level of `o`,
and `((D.B j).read z, y)` is a piece of box `j` at the time `t` with any exit
(`BoxChainData.segmentPieces`), along every disc `γ'` with `γ' z.2 = z.1`, for the data whose box
`j` has the radius `r₁` and the entrance radius `ρ₁` (`BoxChainData.updateBox`; the transition
time `T₁` is not read). For `ρ₁ = D.ρ₀ j` and `r₁ = D.r j` these are the pieces of `D`
(`BoxChainData.segmentPieces_updateBox_self`). -/
theorem IsGluingTower.exists_nhds_eventually_mem_segmentPieces
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hΦ : D.ReadsFlow) (j : Fin (n + 1)) {r₁ : ℝ} (hr : 0 < r₁) (hr₁ : r₁ ≤ D.r j)
    (hΦj : IsBoxFlow (D.Φ j) r₁)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r₁ ×ˢ closedBall (0 : (D.B j).unstable) r₁)
      (D.B j).q.target)
    (hnd : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2)
    (hc : f (D.c (j + 1)) ∈ Ioo (f ((P (0, s, v₀)).2.2 j).2) (f ((P (0, s, v₀)).2.2 j).1))
    {y₁ : (D.B j).stable} (hy₁ : ‖y₁‖ ≤ r₁)
    (he₁ : ((P (0, s, v₀)).2.2 j).1 = (D.B j).read (y₁, 0))
    (hS : ((P (0, s, v₀)).2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    {v₁ : (D.B j).unstable} (hv₁ : ‖v₁‖ ≤ r₁)
    (ho₁ : ((P (0, s, v₀)).2.2 j).2 = (D.B j).read (0, v₁))
    (hU : ((P (0, s, v₀)).2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (ρ₁ T₁ t₀ : ℝ) {V : Set M} (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 j).2) :
    ∃ N ∈ 𝓝 ((P (0, s, v₀)).2.2 j).1,
      ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
          D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
        (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
            ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1)
            (f ((P (0, s, v₀)).2.2 j).2) ≠ ⊤ →
          ∀ z ∈ closedBall (0 : (D.B j).stable) r₁ ×ˢ
              closedBall (0 : (D.B j).unstable) r₁,
            ‖z.2‖ ≤ ρ₁ → (D.B j).read z ∈ N →
            (D.B j).read z ∈ (negGradientFlow g hf).orbit
                ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                  ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1)) →
            ∃ t, t₀ ≤ t ∧
              (D.B j).read (D.Φ j t z) ∈ V ∧
              (D.B j).read (D.Φ j t z) ∈ (negGradientFlow g hf).orbit
                ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                  ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).2)) ∧
              ∀ γ' : (D.B j).unstable → (D.B j).stable, γ' z.2 = z.1 →
                ((D.B j).read z, (D.B j).read (D.Φ j t z)) ∈
                  (D.updateBox j ρ₁ r₁ T₁).segmentPieces j γ' univ t := by
  set φ := negGradientFlow g hf
  set e := ((P (0, s, v₀)).2.2 j).1
  set o := ((P (0, s, v₀)).2.2 j).2
  set K := closedBall (0 : (D.B j).stable) r₁ ×ˢ closedBall (0 : (D.B j).unstable) r₁
  have hoe : f o < f e := hc.1.trans hc.2
  -- The exit point is not the critical point, so `v₁ ≠ 0`.
  have hv0 : v₁ ≠ 0 := by
    rintro rfl
    have : o = D.c (j + 1) := by rw [ho₁, Prod.mk_zero_zero, (D.B j).read_zero]
    exact hc.1.ne (congrArg f this)
  -- Flow `o` back for a short time `s'` that keeps it in `V`; the point of the box that is read
  -- there lies strictly inside the box.
  obtain ⟨s', -, v₂, hlt, hw, hs'V⟩ :=
    D.exists_read_zero_eq_negGradientFlow_neg_mem_interior hΦ hr₁ hΦj hv₁ hv0 (by rwa [ho₁] at hV)
  rw [← ho₁] at hw
  rw [hw] at hs'V
  have hv₂ : ‖v₂‖ < r₁ := hlt.trans_le hv₁
  have hU₂ : (D.B j).read (0, v₂) ∈ φ.unstableSet (D.c (j + 1)) := by
    rw [hw]
    exact (Flow.apply_mem_unstableSet_iff φ (-s')).2 hU
  -- The passage through the box, from near `(y₁, 0)` to near `(0, v₂)`.
  obtain ⟨N', hN', V', hV', T', hpass⟩ := hΦ.exists_forall_Φ_mem_box_and_Φ_eq hr hr₁ hΦj
    hread hnd hy₁ (he₁ ▸ hS) hv₂.le hU₂
  -- Near `φ (-s') o`, points are read from pairs in `V'` strictly inside the box, and lie in `V`.
  have h02 : ((0 : (D.B j).stable), v₂) ∈ K :=
    ⟨mem_closedBall_self hr.le, mem_closedBall_zero_iff.2 hv₂.le⟩
  have hball : ball (0 : (D.B j).stable) r₁ ×ˢ ball (0 : (D.B j).unstable) r₁ ∈
      𝓝 (((0 : (D.B j).stable), v₂)) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_zero_iff.2 hv₂⟩
  have hexit : ∀ᶠ x in 𝓝 (φ (-s') o), x ∈ (D.B j).q.source ∧
      (D.B j).addLEquiv.symm ((D.B j).q x) ∈ V' ∩
        ball (0 : (D.B j).stable) r₁ ×ˢ ball (0 : (D.B j).unstable) r₁ ∧
      x ∈ interior V := by
    have h1 := (D.B j).q.open_source.mem_nhds ((D.B j).read_mem_source (hread h02))
    have h2 := ((D.B j).tendsto_addLEquiv_symm_q_read (hread h02)).eventually
      (inter_mem hV' hball)
    rw [hw] at h1 h2
    filter_upwards [h1, h2, isOpen_interior.mem_nhds hs'V] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  -- The point of `u` on the level of `o`, flowed back for the time `s'`, tends to `φ (-s') o`.
  have hfo : f o ∈ Icc (f q) (f p) := ⟨ho, hoe.le.trans he⟩
  have hfe : f e ∈ Icc (f q) (f p) := ⟨ho.trans hoe.le, he⟩
  have hlo := continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol hb.dense
    (f o) _ hb.mem_brokenTrajectorySpace
  rw [ContinuousWithinAt,
    IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq hb j hfo] at hlo
  have hlim := ((φ.continuous (continuous_const (y := -s')) continuous_id).tendsto o).comp hlo
  -- The entrance point is not critical, and the crossing time of its level is continuous there
  -- and vanishes.
  have hecrit : e ∉ criticalPoints 𝓘(ℝ, E) f := fun hcrit ↦ hc.2.ne' (congrArg f
    (eq_of_mem_criticalPoints_of_mem_stableSet_negGradientFlow g hf hcrit hS))
  have hanti_e : StrictAnti fun t ↦ f (φ t e) :=
    strictAnti_negGradientFlow_of_notMem_criticalPoints g hf hecrit
  have hne : φ 1 e ≠ e := fun h1 ↦ (hanti_e zero_lt_one).ne (by simp only [h1, Flow.map_zero_apply])
  have hL : ContinuousAt (Flow.levelCrossingTime φ f (f e)) e :=
    (contMDiffAt_levelCrossingTime_negGradientFlow g hf le_rfl hf hecrit ⟨0, by
        rw [Flow.map_zero_apply]⟩).continuousAt
  have hL0 : Flow.levelCrossingTime φ f (f e) e = 0 :=
    (Flow.levelCrossingTime_eq_zero_iff hanti_e ⟨0, by rw [Flow.map_zero_apply]⟩).2 rfl
  have he0 : (y₁, (0 : (D.B j).unstable)) ∈ K :=
    ⟨mem_closedBall_zero_iff.2 hy₁, mem_closedBall_self hr.le⟩
  have hN : ∀ᶠ x in 𝓝 e, (D.B j).addLEquiv.symm ((D.B j).q x) ∈ N' ∧ φ 1 x ≠ x ∧
      Flow.levelCrossingTime φ f (f e) x ∈ Ioo (-1) 1 := by
    have hne' : ∀ᶠ x in 𝓝 e, φ 1 x ≠ x := (isOpen_ne_fun (φ.continuous continuous_const
      continuous_id) continuous_id).mem_nhds hne
    refine (?_ : ∀ᶠ x in 𝓝 e, _).and (hne'.and
        (hL.eventually (Ioo_mem_nhds (by rw [hL0]; norm_num) (by rw [hL0]; norm_num))))
    rw [he₁]
    exact ((D.B j).tendsto_addLEquiv_symm_q_read (hread he0)).eventually hN'
  -- The transit time tends to `∞`.
  set K₀ := max T' t₀ + 1 + s'
  have htime := (IsGluingTower.tendsto_exp_neg_brokenTrajectoryTransitTime_entrance_exit hb hisol
    j he ho hoe).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (Real.exp_pos (-K₀))))
  refine ⟨_, hN, ?_⟩
  filter_upwards [htime, hlim.eventually hexit, self_mem_nhdsWithin] with u hTu hxu hu hT z hz
    hρ hzN hzo
  simp only [Function.comp_apply, id_eq] at hxu
  set pe := φ.brokenTrajectoryLevelPoint f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f e)
  set po := φ.brokenTrajectoryLevelPoint f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f o)
  have hpo : po = φ (φ.brokenTrajectoryTransitTime f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f e) (f o)).toReal pe :=
    brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime g hf hb.dense hu hfe hoe.le hT
  -- The transit time is longer than `K₀`.
  have hτ : K₀ < (φ.brokenTrajectoryTransitTime f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f e) (f o)).toReal := by
    rw [← EReal.coe_ennreal_toReal hT, ← EReal.coe_neg, EReal.exp_coe,
      ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp] at hTu
    linarith
  -- The point read from `z` is `φ b pe` for a time `|b| < 1`.
  obtain ⟨hzN', hz1, hzL⟩ := hzN
  obtain ⟨b, hb'⟩ := (Flow.mem_orbit_iff _).1 hzo
  have hanti_z : StrictAnti fun t ↦ f (φ t ((D.B j).read z)) :=
    strictAnti_negGradientFlow g hf ⟨1, hz1⟩
  have hlev : f (φ (-b) ((D.B j).read z)) = f e := by
    rw [← hb', Flow.map_neg_apply_map]
    exact apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hu hfe
  rw [← (Flow.eq_levelCrossingTime_iff hanti_z ⟨-b, hlev⟩).2 hlev] at hzL
  have ht : max T' t₀ ≤ (φ.brokenTrajectoryTransitTime f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f e) (f o)).toReal - s' - b := by
    linarith [hzL.1]
  -- The end point, read from a pair `z'` strictly inside the box.
  obtain ⟨hxsrc, ⟨hxV', hxball⟩, hxV⟩ := hxu
  have hz'K : (D.B j).addLEquiv.symm ((D.B j).q (φ (-s') po)) ∈ K :=
    ⟨ball_subset_closedBall hxball.1, ball_subset_closedBall hxball.2⟩
  have hreadz' :
      (D.B j).read ((D.B j).addLEquiv.symm ((D.B j).q (φ (-s') po))) = φ (-s') po := by
    rw [NegGradientBoxChart.addLEquiv_symm_q]
    exact (D.B j).read_readStable_readUnstable hxsrc
  have hzz : z ∈ N' := by
    rw [← (D.B j).addLEquiv_symm_q_read (hread hz)]
    exact hzN'
  have hflow : φ ((φ.brokenTrajectoryTransitTime f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f e) (f o)).toReal - s' - b)
        ((D.B j).read z) = (D.B j).read ((D.B j).addLEquiv.symm ((D.B j).q (φ (-s') po))) := by
    rw [hreadz', ← hb', hpo, ← Flow.map_add, ← Flow.map_add]
    congr 1
    ring
  obtain ⟨hseg', hΦt⟩ := hpass z hzz hz _ hxV' hz'K _ ((le_max_left _ _).trans ht) hflow
  refine ⟨_, (le_max_right _ _).trans ht, ?_, ?_, fun γ' hγ' ↦ ?_⟩
  · rw [hΦt, hreadz']
    exact interior_subset hxV
  · rw [hΦt, hreadz']
    exact (Flow.mem_orbit_iff _).2 ⟨-s', rfl⟩
  · have hzγ : (γ' z.2, z.2) = z := Prod.ext hγ' rfl
    rw [mem_segmentPieces, ρ₀_updateBox_self, r_updateBox_self]
    exact ⟨z.2, mem_closedBall_zero_iff.2 hρ, by rw [hzγ]; exact hseg',
      by rw [hzγ]; exact mem_univ _, by rw [hzγ]⟩

end BoxChainData

end SymplecticGeometry

end
