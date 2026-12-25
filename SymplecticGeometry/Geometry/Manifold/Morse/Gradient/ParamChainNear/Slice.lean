/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Chain
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMinimum

/-!
# The gluing through several boxes: the last exit on the slice at a minimum

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, and `u₀` the broken trajectory from `p` to `q` that it records. When the trajectories
end at a minimum, with no box there, the chains of the ends ask the unstable coordinate `v` of
the last exit point to lie on a slice `ι (v - v₀) ∈ H` through `v₀`, cut to a ball about `v₀`,
where `ι` is `NegGradientBoxChart.unstableEquivKer` and `H` is a complement of the direction of
the flow (`SymplecticGeometry.BoxChainData.brokenEndChains`).

This file proves that the chains near `u₀` of
`IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory`
(`ParamChainNear/Chain.lean`) can be taken with their last exit point on that slice. Such a
chain is moved along its orbits onto a partner whose last free coordinate lies on the slice
(`IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains_of_mem_unstableSet`,
`ParamChainMinimum.lean`). The times of the move are small, so the moved chain keeps small box
parameters and its entrance and exit points in the given neighbourhoods
(`BoxChainData.Chains.exists_forall_flowMove_mem`), as in the step of `ParamChainNear/Chain.lean`;
it still runs along `u` (`BoxChainData.RunsAlongBrokenTrajectory.flowMove`).

## Main results

* `IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory_and_readUnstable_mem`:
  near `u₀`, a chain through all boxes along the orbits of `u`, whose last exit point has its
  unstable coordinate on the slice `ι (v - v₀) ∈ H` within distance `ε` of `v₀`.

## References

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

/-- **Near the broken chain, a chain through all boxes along a broken trajectory, with its last
exit on the slice at a minimum.** Under the hypotheses of
`IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory`, let the last exit
vector `v₀` of the broken chain `P (0, s, v₀)` be nonzero with `‖v₀‖ < r n`, inside a ball of
radius `ρ` on which box `n` reads the unstable set of `D.c (n + 1)` in `ker P`, and let `H` be a
complement in `ker P` of the line spanned by the velocity at time `0` of
`ι (readUnstable (φ t ((D.B n).read (0, v₀))) - v₀)`, where `ι` is the identification
`unstableEquivKer` and `φ` the negative gradient flow. Let `ε > 0`.

Then for every `δ > 0`, all neighbourhoods `N j` of the entrance points of `P (0, s, v₀)` into the
boxes `0 < j ≤ n`, `V j` of its exit points from the boxes `j ≤ n`, and `N₀` of `y₀`, every
broken trajectory `u` from `p` to `q` near `u₀` has a chain `c` with all the properties listed in
`IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory`, its two conclusions
at the ends included, whose last exit point has, moreover, its unstable coordinate `v` in the set
`{v | ι (v - v₀) ∈ H}` and in the closed ball of radius `ε` about `v₀`. The conclusion at an end
`q = D.c (n + 1)` holds vacuously: as `v₀ ≠ 0`, the point `(D.B n).read (0, v₀)` is not
`D.c (n + 1)`. -/
theorem
    IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory_and_readUnstable_mem
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (he₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0)) (hΓ : Γ 0 = D.baseDisc)
    (hy₀ : y₀ ∈ S₀) (hS₀r : S₀ ⊆ closedBall 0 (D.r 0)) {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : p ≠ D.c 1 →
      deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦
        (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    (hS₀ : p ≠ D.c 1 → S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀)
    (hΦ : D.ReadsFlow) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hnd : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    (hSt : ∀ j ≤ n, (D.B j).StableSetOnFactor (r j))
    (hUn : ∀ j ≤ n, (D.B j).UnstableSetOnFactor (r j)) {ρ : ℝ}
    (hU : ∀ v ∈ closedBall (0 : E) ρ, (D.B n).q.symm v ∈
      Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) → (D.B n).P v = 0)
    (hv₀r : ‖v₀‖ < r n) (hv₀ρ : ‖((D.B n).unstableEquivKer v₀ : E)‖ < ρ) (hv₀ : v₀ ≠ 0)
    {H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))}
    (hH : IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
      ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, v₀))) - v₀)) 0) H)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) {N V : ℕ → Set M}
    (hN : ∀ j : Fin (n + 1), 0 < (j : ℕ) → N j ∈ 𝓝 ((P (0, s, v₀)).2.2 j).1)
    (hV : ∀ j : Fin (n + 1), V j ∈ 𝓝 ((P (0, s, v₀)).2.2 j).2)
    {N₀ : Set (D.B 0).stable} (hN₀ : N₀ ∈ 𝓝 y₀) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ c : Chains M (n + 1),
        c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a₀)
          (n + 1) ∧
        (∀ j, c.2.1 j < δ) ∧ (∀ j : Fin (n + 1), 0 < (j : ℕ) → (c.2.2 j).1 ∈ N j) ∧
        (∀ j : Fin (n + 1), (c.2.2 j).2 ∈ V j) ∧ (D.B 0).readStable (c.2.2 0).1 ∈ S₀ ∩ N₀ ∧
        D.RunsAlongBrokenTrajectory (P (0, s, v₀)) lv p q u c ∧
        (p = D.c 1 → c.2.1 0 = 0 ∧ (c.2.2 0).1 = (D.B 0).read (y₀, 0)) ∧
        (q = D.c (n + 1) → (D.B n).read (0, v₀) = D.c (n + 1) →
          c.2.1 (Fin.last n) = 0 ∧ (c.2.2 (Fin.last n)).2 = D.c (n + 1)) ∧
        (D.B n).readUnstable (c.2.2 (Fin.last n)).2 ∈
          {v | (D.B n).unstableEquivKer (v - v₀) ∈ H} ∩ closedBall v₀ ε := by
  set φ := negGradientFlow g hf
  have hz : (D.B n).addL (0, v₀) ∈ (D.B n).q.target :=
    ht.isGluingChart.mapsTo_addL ⟨mem_closedBall_self ((norm_nonneg v₀).trans hv₀r.le),
      mem_closedBall_zero_iff.2 hv₀r.le⟩
  -- Points near the last exit point of the broken chain, the point read from `(0, v₀)`, have
  -- their unstable coordinate within `ε` of `v₀`.
  have hWr : (D.B n).readUnstable ⁻¹' closedBall v₀ ε ∈
      𝓝 ((P (0, s, v₀)).2.2 (Fin.last n)).2 := by
    rw [hb.exit_last_eq]
    refine ((D.B n).continuousOn_readUnstable.continuousAt
      ((D.B n).q.open_source.mem_nhds ((D.B n).read_mem_source hz))).preimage_mem_nhds ?_
    rw [(D.B n).readUnstable_read hz]
    exact closedBall_mem_nhds v₀ hε
  -- Small times keep chains near the broken chain in `N`, `V` and, at the last exit, in that
  -- ball, with box parameters `< δ`.
  obtain ⟨ε₁, hε₁, -, NE, VE, hNE, hVE, hmove⟩ := Chains.exists_forall_flowMove_mem φ
    (fun j ↦ (P (0, s, v₀)).2.2 j) δ (N := N)
    (V := fun j ↦ V j ∩ if j = n then (D.B n).readUnstable ⁻¹' closedBall v₀ ε else univ) hN
    fun j ↦ inter_mem (hV j) (by
      split_ifs with hj
      · obtain rfl : j = Fin.last n := Fin.ext hj
        exact hWr
      · exact univ_mem)
  -- The partner on the slice, for times below `ε₁`.
  obtain ⟨δ₁, hδ₁, N₁, hN₁, V₁, hV₁, N', hN', hpart⟩ :=
    ht.exists_eq_negGradientFlow_of_mem_paramChains_of_mem_unstableSet hΦ hU hv₀r hv₀ρ hv₀
      hb.read_mem_unstableSet hH hε₁
  -- The neighbourhoods asked of the chain before the move.
  have hNc : ∀ j : Fin (n + 1), 0 < (j : ℕ) → N₁ j ∩ NE j ∈ 𝓝 ((P (0, s, v₀)).2.2 j).1 := by
    intro j hj
    refine inter_mem ?_ (hNE j hj)
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 hj)
    rw [hb.entrance_succ_eq, Fin.val_succ]
    exact hN₁ i i.isLt
  have hVc : ∀ j : Fin (n + 1),
      VE j ∩ (if (j : ℕ) < n then V₁ j else N') ∈ 𝓝 ((P (0, s, v₀)).2.2 j).2 := by
    intro j
    refine inter_mem (hVE j) ?_
    split_ifs with hj
    · have hjl : j ≠ Fin.last n := by rintro rfl; simp at hj
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hjl
      rw [hb.exit_eq, Fin.val_castSucc]
      exact hV₁ i i.isLt
    · obtain rfl : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      rw [hb.exit_last_eq]
      exact hN'
  filter_upwards [ht.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory hb hisol he₀
    hΓ hy₀ hS₀r hH₀ hS₀ hΦ hρ₀ hρ₀r hnd hSt hUn
    (lt_min hδ₁ (by positivity : 0 < δ / Real.exp 2)) (N := fun j ↦ N₁ j ∩ NE j)
    (V := fun j ↦ VE j ∩ if j < n then V₁ j else N') hNc hVc hN₀]
    with u ⟨c, hc, hcδ, hcN, hcV, hc0, hcu, hcs, _⟩
  have hcL : (c.2.2 (Fin.last n)).2 ∈ N' := by
    simpa only [Fin.val_last, lt_irrefl, ↓reduceIte] using (hcV (Fin.last n)).2
  obtain ⟨t, ht0, -, htε, hτa, y, hy, v, hv, hvH, hrd, hPc⟩ :=
    hpart c hc (fun j ↦ (hcδ j).trans_le (min_le_left _ _)) (fun j hj ↦ (hcN j hj).1)
      (fun j hj ↦ by simpa only [hj, ↓reduceIte] using (hcV j).2) hcL hc0.1
  obtain ⟨hmδ, hmN, hmV⟩ := hmove c t (fun j ↦ (param_mem_of_mem_pieceChains _ hc j).1)
    (fun j ↦ (hcδ j).trans_le (min_le_right _ _)) (fun j hj ↦ (hcN j hj).2)
    (fun j ↦ (hcV j).1) htε
  refine ⟨c.flowMove φ t, ?_, hmδ, hmN, fun j ↦ (hmV j).1, ?_, hcu.flowMove t, ?_, ?_, ?_⟩
  · rw [← hPc]
    exact ht.isGluingChart.isParamChart.mem_paramChains _ ⟨hτa, hy, hv⟩
  · rw [Chains.flowMove_snd_snd_zero_fst φ ht0]
    exact hc0
  · -- The time `t 0 = 0` keeps the entrance point into box `0`, and the box parameter `0`
    -- stays `0`.
    intro hp
    obtain ⟨hs0, hse⟩ := hcs hp
    refine ⟨?_, ?_⟩
    · simp only [Chains.flowMove_snd_fst, hs0, zero_mul]
    · rw [Chains.flowMove_snd_snd_zero_fst φ ht0]
      exact hse
  · -- The point read from `(0, v₀)` has unstable coordinate `v₀ ≠ 0`, so it is not the critical
    -- point `D.c (n + 1)`.
    intro _ hread
    refine absurd ?_ hv₀
    have h := (D.B n).readUnstable_read hz
    rwa [hread, (D.B n).readUnstable_self, eq_comm] at h
  · have hL := (hmV (Fin.last n)).2
    simp only [Fin.val_last, ↓reduceIte, mem_preimage] at hL
    rw [hrd] at hL ⊢
    exact ⟨hvH, hL⟩

end BoxChainData

end SymplecticGeometry

end
