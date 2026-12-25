/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainAlong
import SymplecticGeometry.Analysis.SpecialFunctions.Exp
import SymplecticGeometry.Dynamics.Flow.Tube
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Succ.Uniform
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Piece
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainStages
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory

/-!
# The gluing through several boxes: one more box near a broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, and `u₀` the broken trajectory that it records. This file proves the step of the
induction over the boxes that builds, near `u₀`, chains running along the orbits of a broken
trajectory `u` (`SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory`): a chain through the
first `k + 1` boxes, close to the broken chain and along the orbits of `u`, is moved along its
orbits by times as small as wanted and continued through box `k + 1`, with a small box parameter,
to a chain through `k + 2` boxes that still runs along the orbits of `u`. The base case is
`IsGluingTower.eventually_exists_chain_boxZero_runsAlongBrokenTrajectory`.

The proof takes the stage through `k + 2` boxes of the tower
(`BoxChainData.IsGluingTower.exists_stage`), moves the chain onto a value of the chart before
the step (`BoxChainData.IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains`), reads its
entrance point into box `k + 1` on the disc of the step
(`BoxChainData.IsSuccChart.exists_succDisc_eq`), and appends the piece of box `k + 1` along `u`.
That piece is the one of `BoxChainData.IsGluingTower.exists_nhds_eventually_exists_mem_boxPieces`,
except when box `k + 1` is the last box and `q` is its critical point: then `u` ends at `q`, the
new entrance point lies on the stable factor of the box, and the piece is the broken one, at
parameter `0`, that leaves the box at the exit point of the broken chain.

## Main results

* `IsGluingTower.eventually_exists_snoc_runsAlongBrokenTrajectory`: near `u₀`, a chain through
  `k + 1` boxes along the orbits of `u` continues through box `k + 1`.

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

/-- **Near the broken chain, the piece of box `k + 1` along a broken trajectory.** This is the
step of `BoxChainData.IsGluingTower.eventually_exists_snoc_runsAlongBrokenTrajectory` that appends
the new piece. Under its hypotheses, there is a neighbourhood `Ne` of the entrance point `e` of
`P (0, s, v₀)` into box `k + 1` such that, for every broken trajectory `u` from `p` to `q` near
`u₀` and every point `(D.B (k + 1)).read z` of `Ne` on the orbit of the point of `u` on the level
of `e`, with `z` in the box and `‖z.2‖ ≤ ρ₀ (k + 1)`, there is a piece of box `k + 1` from
`(D.B (k + 1)).read z` to a point `y ∈ V`, with a box parameter `b ∈ [0, δ)`, whose exit point `y`
satisfies the conditions of `BoxChainData.RunsAlongBrokenTrajectory` for that box: on the orbits
of `u`, and through the critical point of the box when the transit time of `u` is `∞`.

Outside the case where box `k + 1` is the last box and `q` is its critical point, the piece is
that of `BoxChainData.IsGluingTower.exists_nhds_eventually_exists_mem_boxPieces`. In that case,
`u` ends at `q`, so the point `(D.B (k + 1)).read z` lies in the stable set of `q`; then `z` lies
on the stable factor, and the piece is the one at parameter `0` that leaves the box at the exit
point of `P (0, s, v₀)`, as for box `0` in `Morse/Gradient/ParamChainNear/BoxZero/End.lean`. -/
private theorem IsGluingTower.exists_nhds_eventually_exists_mem_boxPieces_succ
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hΦ : D.ReadsFlow) {k : ℕ} (hk : k + 1 ≤ n)
    (hnd : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (k + 1 + 1)))
    (hSB : ∀ y ∈ closedBall (0 : (D.B (k + 1)).stable) (r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (r (k + 1)),
      (D.B (k + 1)).read y ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)) → y.2 = 0)
    (hUB : ∀ y ∈ closedBall (0 : (D.B (k + 1)).stable) (r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (r (k + 1)),
      (D.B (k + 1)).read y ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1)) → y.1 = 0)
    (hr : 0 < r (k + 1)) {δ : ℝ} (hδ : 0 < δ) {V : Set M}
    (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2) :
    ∃ Ne ∈ 𝓝 ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1,
      ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
          D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
        ∀ z ∈ closedBall (0 : (D.B (k + 1)).stable) (r (k + 1)) ×ˢ
            closedBall (0 : (D.B (k + 1)).unstable) (r (k + 1)),
          ‖z.2‖ ≤ ρ₀ (k + 1) → (D.B (k + 1)).read z ∈ Ne →
          (D.B (k + 1)).read z ∈ (negGradientFlow g hf).orbit
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u
                (f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1)) →
          ∀ γ' : (D.B (k + 1)).unstable → (D.B (k + 1)).stable, γ' z.2 = z.1 →
            ∃ b y, 0 ≤ b ∧ b < δ ∧ y ∈ V ∧
              (f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2 ∈ Icc (f q) (f p) →
                y ∈ (negGradientFlow g hf).orbit
                  ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                    ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u
                    (f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2))) ∧
              (f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1 ≤ f p →
                f q ≤ f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2 →
                (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
                  ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u
                  (f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1)
                  (f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2) = ⊤ →
                (D.B (k + 1)).read z ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)) ∧
                  y ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1)) ∧
                  (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                    ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (D.c (k + 1 + 1))) =
                    D.c (k + 1 + 1)) ∧
              ((D.B (k + 1)).read z, y) ∈
                (D.updateBox (k + 1) (ρ₀ (k + 1)) (r (k + 1)) (T (k + 1))).boxPieces (k + 1) γ'
                  univ b := by
  have hfe := hb.entrance_succ_mem_Ioo ⟨k, by omega⟩
  obtain ⟨v₁, hv₁, ho₁⟩ := hb.exists_exit_eq_read ⟨k + 1, by omega⟩
  by_cases hnq : k + 1 < n ∨ q ≠ D.c (n + 1)
  · -- The broken chain leaves box `k + 1` strictly between the levels of `q` and of its critical
    -- point, and enters it at a point read as `(y₁, 0)`.
    have hoq := hb.exit_mem_Ioo ⟨k + 1, by omega⟩ hnq
    obtain ⟨y₁, hy₁, he₁⟩ := hb.exists_entrance_succ_eq_read hk
    obtain ⟨Ne, hNe, hpiece⟩ := ht.exists_nhds_eventually_exists_mem_boxPieces hb hisol hΦ
      ⟨k + 1, by omega⟩ hr (ht.r_le (k + 1)) (ht.isBoxFlow hk) (ht.mapsTo_addL hk) hnd hSB hUB
      (hfe.2.le.trans (hb.c_le ⟨k, by omega⟩)) hoq.1.le ⟨hoq.2, hfe.1⟩ hy₁ he₁
      (hb.entrance_mem_stableSet ⟨k + 1, by omega⟩) (mem_closedBall_zero_iff.1 hv₁) ho₁
      (hb.exit_mem_unstableSet ⟨k + 1, by omega⟩) (ρ₀ (k + 1)) (T (k + 1)) hδ hV
    refine ⟨Ne, hNe, ?_⟩
    filter_upwards [hpiece,
      IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff hb hisol
        ⟨k + 1, by omega⟩ (hfe.2.le.trans (hb.c_le ⟨k, by omega⟩)) hoq.1.le ⟨hoq.2, hfe.1⟩]
      with u hpu hiff
    intro z hz hzρ hzN hzo γ' hγ'
    obtain ⟨b, y, hb0, hbδ, hbT, hyV, hyo, hb0S, hpc⟩ := hpu z hz hzρ hzN hzo γ' hγ'
    exact ⟨b, y, hb0, hbδ, hyV, fun _ ↦ hyo,
      fun _ _ hT ↦ ⟨(hb0S (hbT.2 hT)).1, (hb0S (hbT.2 hT)).2, hiff.1 hT⟩, hpc⟩
  · -- Box `k + 1` is the last box, and the broken trajectory ends at its critical point.
    have hn : n = k + 1 := by
      by_contra hn
      exact hnq (Or.inl (by omega))
    have hq : q = D.c (k + 1 + 1) := by
      by_contra hq
      exact hnq (Or.inr (by rw [hn]; exact hq))
    clear hnq
    have hc : D.c (k + 1 + 1) ∈ criticalPoints 𝓘(ℝ, E) f := hb.c_mem_criticalPoints (k + 1) hk
    -- The broken chain passes through no critical point strictly between `q` and `e`.
    have hnone : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
        f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
        (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f q') = q' →
        f q' ∉ Ioc (f (D.c (k + 1 + 1))) (f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1) := by
      intro q' hq'c hq' hI
      obtain ⟨j, hj, rfl⟩ :=
        IsGluingTower.exists_eq_c_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq hb hq'c
          ⟨hq ▸ hI.1, hI.2.trans_lt (hfe.2.trans_le (hb.c_le ⟨k, by omega⟩))⟩ hq'
      have hkj : k < j := by
        by_contra hjk
        exact (hI.2.trans_lt hfe.2).not_ge
          (hb.strictAnti_c.antitone (show (⟨j, by omega⟩ : Fin (n + 1)) ≤ ⟨k, by omega⟩ from
            Fin.mk_le_mk.2 (not_lt.1 hjk)))
      obtain rfl : j = k + 1 := by omega
      exact lt_irrefl _ hI.1
    refine ⟨univ, univ_mem, ?_⟩
    filter_upwards [eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet g hf hisol
        hb.dense hb.mem_brokenTrajectorySpace hc
        ⟨hb.le_entrance _, hfe.2.le.trans (hb.c_le ⟨k, by omega⟩)⟩ hfe.1 hnone,
      self_mem_nhdsWithin] with u hstab hu
    -- The broken trajectory `u` ends at `q`.
    have hLq : ∀ {a : ℝ}, a ≤ f q → (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
        ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u a = q :=
      fun ha ↦ Flow.brokenTrajectoryLevelPoint_of_le_apply hf.continuous
        (fun _ ↦ strictAnti_negGradientFlow g hf) (Flow.mem_brokenTrajectorySpace.1 hu).2 ha
    have hLc : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
        ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (D.c (k + 1 + 1))) = D.c (k + 1 + 1) := by
      rw [← hq]
      exact hLq le_rfl
    -- The exit point lies on or below the level of `q`, and is `q` if it lies on that level.
    have ho_eq : f q ≤ f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2 →
        ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2 = q := fun hqo ↦
      hq ▸ eq_of_mem_unstableSet_of_le_negGradientFlow g hf
        (hb.exit_mem_unstableSet ⟨k + 1, by omega⟩) (hq ▸ hqo)
    rintro ⟨z₁, z₂⟩ hz - - hzo γ' hγ'
    -- The point `(D.B (k + 1)).read z` lies in the stable set of `q`, so `z` lies on the stable
    -- factor.
    have hzs : (D.B (k + 1)).read (z₁, z₂) ∈
        (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)) := by
      obtain ⟨t', ht'⟩ := (Flow.mem_orbit_iff _).1 hzo
      exact ht' ▸ (Flow.apply_mem_stableSet_iff _ t').2 (hstab hLc)
    obtain rfl : z₂ = 0 := hSB _ hz hzs
    refine ⟨0, _, le_rfl, hδ, mem_of_mem_nhds hV, fun hI ↦ ?_,
      fun _ _ _ ↦ ⟨hzs, hb.exit_mem_unstableSet ⟨k + 1, by omega⟩, hLc⟩, ?_⟩
    · rw [ho_eq hI.1, hLq le_rfl]
      exact Flow.mem_orbit_self _ _
    · rw [boxPieces_of_nonpos _ le_rfl]
      refine ⟨v₁, by rwa [r_updateBox_self], mem_univ _, Prod.ext ?_ ho₁⟩
      dsimp only at hγ' ⊢
      rw [hγ']

/-- **Near the broken chain, a chain along a broken trajectory continues through one more box.**
Let the critical points of `f` be isolated, let `P (0, s, v₀)` be the chain broken along the
trajectory of a gluing tower `ht` through `n + 1` boxes, whose points on the levels `lv` record a
broken trajectory `u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let
`D'` be the data `D` with the fields `ρ₀`, `r`, `T` of the tower. Let `k + 1 ≤ n`, let `D.Φ` read
the flow in the boxes (`BoxChainData.ReadsFlow`), let `D.c (k + 2)` be a nondegenerate critical
point, and let the points of the box `k + 1` of radius `r (k + 1)` whose reading lies in the
stable, resp. unstable, set of `D.c (k + 2)` lie on the stable, resp. unstable, factor. Write `b`
for the first point and the first `l` pieces of `P (0, s, v₀)`.

Then for every `δ > 0`, every `ε > 0`, every neighbourhood `N` of the entrance point and `V` of
the exit point of `P (0, s, v₀)` for box `k + 1`, there are `δ' > 0` and neighbourhoods `U j` of
the entrance points and `V' j` of the exit points of `P (0, s, v₀)` for its boxes `j ≤ k` such
that the following holds for every broken trajectory `u` from `p` to `q` near `u₀`. Let `c` be a
chain of `D'.paramChains Γ (Icc 0 a₀) (k + 1)` with box parameters `< δ'`, whose entrance and
exit points for each box `j` lie in `U j` and `V' j`, whose entrance point into box `0` is read in
`S₀`, and which runs along the orbits of `u` against `b` for `l = k + 1`. Then there are times
`t`, with `t 0 = 0`, `t j = 0` for `j > k` and `|t j| < ε` for all `j`, and a chain `c'` of
`D'.paramChains Γ (Icc 0 a₀) (k + 2)` whose first `k + 1` pieces are those of `c.flowMove φ t`
(`BoxChainData.Chains.flowMove`, `φ` the negative gradient flow), whose box parameter for box
`k + 1` is `< δ`, whose entrance and exit points for box `k + 1` lie in `N` and `V`, and which runs
along the orbits of `u` against `b` for `l = k + 2`. -/
theorem IsGluingTower.eventually_exists_snoc_runsAlongBrokenTrajectory
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hΦ : D.ReadsFlow) {k : ℕ} (hk : k + 1 ≤ n)
    (hnd : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (k + 1 + 1)))
    (hSB : ∀ y ∈ closedBall (0 : (D.B (k + 1)).stable) (r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (r (k + 1)),
      (D.B (k + 1)).read y ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)) → y.2 = 0)
    (hUB : ∀ y ∈ closedBall (0 : (D.B (k + 1)).stable) (r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (r (k + 1)),
      (D.B (k + 1)).read y ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1)) → y.1 = 0)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) {N : Set M}
    (hN : N ∈ 𝓝 ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1) {V : Set M}
    (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2) :
    ∃ δ' > (0 : ℝ), ∃ U V' : ℕ → Set M,
      (∀ j : Fin (k + 1), U j ∈ 𝓝 ((P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)).1) ∧
      (∀ j : Fin (k + 1), V' j ∈ 𝓝 ((P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)).2) ∧
      ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
          D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
        ∀ c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ
            (Icc 0 a₀) (k + 1),
          (∀ j, c.2.1 j < δ') → (∀ j : Fin (k + 1), (c.2.2 j).1 ∈ U j) →
          (∀ j : Fin (k + 1), (c.2.2 j).2 ∈ V' j) → (D.B 0).readStable (c.2.2 0).1 ∈ S₀ →
          D.RunsAlongBrokenTrajectory
            (((P (0, s, v₀)).1, fun j ↦ (P (0, s, v₀)).2.1 (Fin.castLE (by omega) j),
              fun j ↦ (P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)) : Chains M (k + 1))
            lv p q u c →
          ∃ (t : ℕ → ℝ) (c' : Chains M (k + 2)),
            t 0 = 0 ∧ (∀ j, k < j → t j = 0) ∧ (∀ j, |t j| < ε) ∧
            c' ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ
              (Icc 0 a₀) (k + 2) ∧
            c'.init = c.flowMove (negGradientFlow g hf) t ∧
            c'.2.1 (Fin.last (k + 1)) < δ ∧ (c'.2.2 (Fin.last (k + 1))).1 ∈ N ∧
            (c'.2.2 (Fin.last (k + 1))).2 ∈ V ∧
            D.RunsAlongBrokenTrajectory
              (((P (0, s, v₀)).1, fun j ↦ (P (0, s, v₀)).2.1 (Fin.castLE (by omega) j),
                fun j ↦ (P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)) : Chains M (k + 2))
              lv p q u c' := by
  obtain ⟨w₂, ρ₀₂, r₂, T₂, Γ₂, a₂, Y₂, _, S₂, G₂, P₂, X₂, _, A₂, m₂, μ₂, γ₂, h₂, T₀₂, ht₂, hfield,
    hw, ha, hbroken⟩ := ht.exists_stage hk
  cases ht₂ with
  | @succ w₁ ρ₀₁ r₁ T₁ Γ₁ _ a₁ Y₁ _ S₁ G₁ P₁ X₁ _ A₁ m₁ μ₁ γ₁ h₁ T₀₁ W _ _ _ z pr H ρ₂ r' T' δ₁'
      τ₁ a' T₁' ε' G' Γ' h₁' P' ν N₁ hprev hz hzx hs hρ₂ hρ₂r hr' ha' ha'a hε' hδ₁' hπ hπ0 hK hw'
      hbox hread hNP' hN₁ =>
    -- The fields of the stage before the step agree with those of the tower at the boxes `j ≤ k`,
    -- and the step gives them at box `k + 1`.
    have hfield₁ : ∀ j ≤ k, ρ₀₁ j = ρ₀ j ∧ r₁ j = r j ∧ T₁ j = T j ∧ Γ₁ j = Γ j := fun j hj ↦ by
      simpa only [Function.update_of_ne (show j ≠ k + 1 by omega)] using hfield j (by omega)
    obtain ⟨hρ₂e, hr'e, hT'e, hΓe⟩ := hfield (k + 1) le_rfl
    simp only [Function.update_self] at hρ₂e hr'e hT'e hΓe
    have hwk : (D.B k).q.symm ((D.B k).unstableEquivKer z) = w k := by
      simpa only [Function.update_self] using hw k k.lt_succ_self
    -- The broken chain leaves box `k` at `w k` and enters box `k + 1` at `φ (T (k + 1)) (w k)`.
    have hok : ((P (0, s, v₀)).2.2 ⟨k, by omega⟩).2 = w k := hb.exit_eq ⟨k, by omega⟩
    have hek : ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1 =
        negGradientFlow g hf (T (k + 1)) (w k) := by
      rw [← hok]
      exact hb.followsFlow.entrance_succ ⟨k, by omega⟩
    have ha₀ : 0 < a₀ := ht.isGluingChart.isParamChart.pos
    have hr : 0 < r (k + 1) := hr'e ▸ hρ₂.trans hρ₂r
    -- The piece of box `k + 1` along `u`.
    obtain ⟨Ne, hNe, hpiece⟩ := ht.exists_nhds_eventually_exists_mem_boxPieces_succ hb hisol hΦ hk
      hnd hSB hUB hr (lt_min hδ ha₀) hV
    -- Near `w k`, the last exit point of a value `P₁ (τ, y, v)` of the stage before the step
    -- has `v` close to `z`.
    have hzr : z ∈ closedBall (0 : (D.B k).unstable) (r₁ k) := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨Uv, hUv, hUvz⟩ :=
      hprev.isGluingChart.hasChainExitGraphs.exists_mem_nhds_norm_sub_lt_of_le_exp
        (hprev.mapsTo_addL le_rfl) hzr hε'
    rw [(D.B k).read_zero_left, hwk] at hUv
    -- Points near `w k`, moved along their orbits by small times, stay in `Uv` and are carried by
    -- the transition into `N ∩ Ne`.
    obtain ⟨I₁, hI₁, V₁, hV₁, hV₁N⟩ := Filter.mem_prod_iff.1
      ((negGradientFlow g hf).eventually_apply_mem_of_mem_nhds (inter_mem hUv
        (((negGradientFlow g hf).continuous_toFun (T (k + 1))).continuousAt.preimage_mem_nhds
          (hek ▸ inter_mem hN hNe : N ∩ Ne ∈ 𝓝 (negGradientFlow g hf (T (k + 1)) (w k))))))
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.1 hI₁
    have hw₁ : ∀ j < k, w₁ j = w j := fun j hj ↦ by
      simpa only [Function.update_of_ne (Nat.ne_of_lt hj)] using hw j (by omega)
    -- The chains of the stage before the step near its broken chain are moved onto its values.
    obtain ⟨δ₀, hδ₀, N₀, hN₀, V₀, hV₀, hmove⟩ :=
      exists_eq_negGradientFlow_of_mem_paramChains hΦ hprev (lt_min (lt_min hε₁ one_pos) hε)
    have : 0 < a₂ := ha'
    refine ⟨min δ₀ (min (min a₀ a₂) (Real.exp (-T₀₁)) / Real.exp 2), by positivity,
      fun j ↦ if j = 0 then univ else N₀ j, fun j ↦ if j = k then V₁ else V₀ j, fun j ↦ ?_,
      fun j ↦ ?_, ?_⟩
    · -- The neighbourhoods of the entrance points.
      dsimp only
      split_ifs with hj
      · exact univ_mem
      obtain ⟨_ | i, hji⟩ := j
      · exact absurd rfl hj
      have hi : i < k := by omega
      have h := hN₀ i hi
      rw [(hfield₁ (i + 1) (by omega)).2.2.1, hw₁ i hi] at h
      convert h using 2
      have he := hb.followsFlow.entrance_succ ⟨i, by omega⟩
      rw [hb.exit_eq ⟨i, by omega⟩] at he
      exact he
    · -- The neighbourhoods of the exit points.
      dsimp only
      split_ifs with hj
      · rw [show (Fin.castLE (by omega) j : Fin (n + 1)) = ⟨k, by omega⟩ from
          Fin.ext (by simpa using hj), hok]
        exact hV₁
      · have hi : (j : ℕ) < k := by omega
        have h := hV₀ j hi
        rw [hw₁ j hi] at h
        convert h using 2
        exact hb.exit_eq ⟨j, by omega⟩
    filter_upwards [hpiece,
      IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_succ_mem_orbit hb hisol
        ⟨k, by omega⟩]
    with u hpu horb
    intro c hc hcδ hcU hcV hc0 hcu
    -- `c` is a chain of the stage before the step.
    have hc₁ : c ∈ ({ D with ρ₀ := ρ₀₁, r := r₁, T := T₁ } : BoxChainData g hf).paramChains Γ₁
        (Icc 0 a₁) (k + 1) := by
      rw [paramChains_congr D fun j hj ↦ hfield₁ j (by omega)]
      exact pieceChains_mono _ (Icc_subset_Icc le_rfl (ha.trans ha'a)) _ hc
    obtain ⟨t, ht0, htk, htε, hτ', y, hy, v, hv, hPv⟩ := hmove c hc₁
      (fun j ↦ (hcδ j).trans_le (min_le_left _ _))
      (fun j hj ↦ by simpa only [Nat.pos_iff_ne_zero.1 hj, ite_false] using hcU j)
      (fun j hj ↦ by simpa only [Nat.ne_of_lt hj, ite_false] using hcV j) hc0
    have ht1 : ∀ j, |t j| < 1 := fun j ↦
      (htε j).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    -- The moved box parameters stay below `min (min a₀ a₂) (exp (-T₀₁))`.
    have hτsmall : ∀ j, (c.flowMove (negGradientFlow g hf) t).2.1 j ≤
        min (min a₀ a₂) (Real.exp (-T₀₁)) := fun j ↦ by
      rw [Chains.flowMove_snd_fst]
      exact (Real.mul_exp_sub_lt_of_lt_div_exp (param_mem_of_mem_pieceChains _ hc j).1
        ((hcδ j).trans_le (min_le_right _ _))
        (by linarith [(abs_lt.1 (ht1 j)).2, (abs_lt.1 (ht1 ((j : ℕ) + 1))).1])).le
    -- The exit vector `v` is close to `z`.
    have hexit : ((c.flowMove (negGradientFlow g hf) t).2.2 (Fin.last k)).2 ∈ Uv ∧
        negGradientFlow g hf (T (k + 1))
          ((c.flowMove (negGradientFlow g hf) t).2.2 (Fin.last k)).2 ∈ N ∩ Ne := by
      have hmem : (t (k + 1), (c.2.2 (Fin.last k)).2) ∈ I₁ ×ˢ V₁ := by
        refine mk_mem_prod (hball ?_)
          (by simpa only [Fin.val_last, ite_true] using hcV (Fin.last k))
        rw [mem_ball, Real.dist_eq, sub_zero]
        exact (htε _).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      rw [Chains.flowMove_snd_snd]
      exact hV₁N hmem
    have hvz : ‖v - z‖ < ε' := hUvz _ hτ' ((hτsmall _).trans (min_le_right _ _)) y hy v hv
      (by rw [hPv]; exact hexit.1)
    -- The entrance point of the moved chain into box `k + 1`, read on the disc of the step.
    obtain ⟨s', u', hs'Q, hentr, hu'box, hpr, hdisc⟩ := hs.exists_succDisc_eq
      hprev.isGluingChart.isParamChart hprev.isGluingChart.hasChainExitGraphs hρ₂r.le hread hτ'
      ⟨(hτ' _ (mem_univ _)).1, (hτsmall _).trans ((min_le_left _ _).trans (min_le_right _ _))⟩
      hy (mem_closedBall_iff_norm.2 hvz.le) hPv
    rw [hr'e, hρ₂e] at hu'box
    rw [hT'e, chainEnd_succ] at hentr
    have hsucc : ((⟨k, by omega⟩ : Fin n).succ : Fin (n + 1)) = ⟨k + 1, by omega⟩ := rfl
    have hcast : ((⟨k, by omega⟩ : Fin n).castSucc : Fin (n + 1)) = ⟨k, by omega⟩ := rfl
    rw [hsucc, hcast] at horb
    have hlast : (Fin.castLE (by omega) (Fin.last k) : Fin (n + 1)) = ⟨k, by omega⟩ := rfl
    -- The exit point of `c` from box `k` lies on the orbit of the point of `u` on the level of the
    -- exit point of the broken chain from box `k`, and so does the entrance point of `c'`.
    have hoI : f ((P (0, s, v₀)).2.2 ⟨k, by omega⟩).2 ∈ Icc (f q) (f p) :=
      ⟨hb.le_exit_castSucc ⟨k, by omega⟩,
        (hb.exit_castSucc_mem_Ioo ⟨k, by omega⟩).2.le.trans (hb.c_le ⟨k, by omega⟩)⟩
    have hco := hcu.exit_mem_orbit (Fin.last k) (by simpa only [hlast] using hoI)
    simp only [hlast] at hco
    have hzo : (D.B (k + 1)).read (Γ' ((Chains.flowMove (negGradientFlow g hf) t c).2.1
          (Fin.last k)) (m₁ ((Chains.flowMove (negGradientFlow g hf) t c).2.1, y)) s' u', u') ∈
        (negGradientFlow g hf).orbit ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u
          (f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1)) := by
      rw [← hentr, (Flow.orbit_eq_iff _).2 horb]
      rw [Chains.flowMove_snd_snd]
      exact Flow.mem_orbit_of_mem_orbit _ _ (Flow.mem_orbit_of_mem_orbit _ _ hco)
    obtain ⟨b, yb, hb0, hbδ, hybV, hybo, hbtop, hpc⟩ := hpu _
      ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hu'box.1).le,
        mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hu'box.2).trans
          (hρ₂e ▸ hr'e ▸ hρ₂r.le))⟩
      (mem_closedBall_zero_iff.1 hu'box.2) (hentr ▸ hexit.2.2) hzo _ rfl
    -- The moved chain is a chain of the tower through `k + 1` boxes.
    have hmoved : c.flowMove (negGradientFlow g hf) t ∈
        ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a₀)
          (k + 1) := by
      have h := hprev.isGluingChart.isParamChart.mem_paramChains
        ((c.flowMove (negGradientFlow g hf) t).2.1, y, v) ⟨hτ', hy, hv⟩
      rw [hPv, paramChains_congr D fun j hj ↦ hfield₁ j (by omega)] at h
      refine (mem_pieceChains_iff _).2 fun j ↦ ⟨⟨(hτ' j (mem_univ _)).1, ?_⟩,
        ((mem_pieceChains_iff _).1 h j).2⟩
      exact (hτsmall j).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hΓb : Γ (k + 1) (c.flowMove (negGradientFlow g hf) t).1
        (c.flowMove (negGradientFlow g hf) t).2.1 (c.flowMove (negGradientFlow g hf) t).2.2 b =
        Γ' ((Chains.flowMove (negGradientFlow g hf) t c).2.1 (Fin.last k))
          (m₁ ((Chains.flowMove (negGradientFlow g hf) t c).2.1, y)) s' := by
      rw [← hΓe, hdisc]
    refine ⟨t, ((c.flowMove (negGradientFlow g hf) t).1,
      Fin.snoc (c.flowMove (negGradientFlow g hf) t).2.1 b,
      Fin.snoc (c.flowMove (negGradientFlow g hf) t).2.2 ((D.B (k + 1)).read
        (Γ' ((Chains.flowMove (negGradientFlow g hf) t c).2.1 (Fin.last k))
          (m₁ ((Chains.flowMove (negGradientFlow g hf) t c).2.1, y)) s' u', u'), yb)), ht0, htk,
      fun j ↦ (htε j).trans_le (min_le_right _ _), ?_, Chains.init_snoc _ _ _ _ _, ?_, ?_, ?_, ?_⟩
    · refine (mem_pieceChains_snoc _).2 ⟨hmoved, ⟨hb0, (hbδ.trans_le (min_le_right _ _)).le⟩, ?_,
        by rw [chainEnd_succ]; exact hentr.symm⟩
      rw [hΓb]
      exact (boxPieces_congr D (by simp) (by simp) _ _ _).subset hpc
    · simpa only [Fin.snoc_last] using hbδ.trans_le (min_le_left _ _)
    · simpa only [Fin.snoc_last, ← hentr] using hexit.2.1
    · simpa only [Fin.snoc_last] using hybV
    · have hlast' : (Fin.castLE (by omega) (Fin.last (k + 1)) : Fin (n + 1)) = ⟨k + 1, by omega⟩ :=
        rfl
      refine RunsAlongBrokenTrajectory.of_init ?_ (fun _ ↦ ?_) (fun hI ↦ ?_) (fun he ho hT ↦ ?_)
      · rw [Chains.init_snoc, Chains.init_mk]
        exact hcu.flowMove t
      · simpa only [Fin.snoc_last, hlast'] using hzo
      · simpa only [Fin.snoc_last, hlast'] using hybo (by simpa only [hlast'] using hI)
      · simp only [Fin.snoc_last, hlast'] at he ho hT ⊢
        exact hbtop he ho hT

end BoxChainData

end SymplecticGeometry

end
