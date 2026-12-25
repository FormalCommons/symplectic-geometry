/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Chain
import SymplecticGeometry.Analysis.SpecialFunctions.Exp
import SymplecticGeometry.Dynamics.Flow.Tube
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
parameters (`Real.mul_exp_sub_lt_of_lt_div_exp`) and its entrance and exit points in the given
neighbourhoods, as in the step of `ParamChainNear/Chain.lean`; it still runs along `u`
(`BoxChainData.RunsAlongBrokenTrajectory.flowMove`).

## Main results

* `IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory_of_mem_unstableSet`:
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
broken trajectory `u` from `p` to `q` near `u₀` has a chain `c` with the properties listed in
`IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory`, whose last exit
point has, moreover, its unstable coordinate `v` in the set `{v | ι (v - v₀) ∈ H}` and in the
closed ball of radius `ε` about `v₀`. -/
theorem IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory_of_mem_unstableSet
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
        (D.B n).readUnstable (c.2.2 (Fin.last n)).2 ∈
          {v | (D.B n).unstableEquivKer (v - v₀) ∈ H} ∩ closedBall v₀ ε := by
  set φ := negGradientFlow g hf
  -- The last exit point of the broken chain is the point read from `(0, v₀)`.
  have hx₁ : ((P (0, s, v₀)).2.2 (Fin.last n)).2 = (D.B n).read (0, v₀) :=
    hb.exit_last_eq
  have hz : (D.B n).addL (0, v₀) ∈ (D.B n).q.target :=
    ht.isGluingChart.mapsTo_addL ⟨mem_closedBall_self ((norm_nonneg v₀).trans hv₀r.le),
      mem_closedBall_zero_iff.2 hv₀r.le⟩
  -- Points near that exit point have their unstable coordinate within `ε` of `v₀`.
  have hWr : (D.B n).readUnstable ⁻¹' closedBall v₀ ε ∈
      𝓝 ((P (0, s, v₀)).2.2 (Fin.last n)).2 := by
    rw [hx₁]
    refine ((D.B n).continuousOn_readUnstable.continuousAt
      ((D.B n).q.open_source.mem_nhds ((D.B n).read_mem_source hz))).preimage_mem_nhds ?_
    rw [(D.B n).readUnstable_read hz]
    exact closedBall_mem_nhds v₀ hε
  -- Small times move points near the entrance and exit points of the broken chain into `N`,
  -- `V` and the ball about `v₀`.
  have key : ∀ (z : M) (W : Set M), W ∈ 𝓝 z →
      ∃ I ∈ 𝓝 (0 : ℝ), ∃ W' ∈ 𝓝 z, ∀ t ∈ I, ∀ y ∈ W', φ t y ∈ W := fun z W hW ↦ by
    obtain ⟨I, hI, W', hW', hIW⟩ := Filter.mem_prod_iff.1 (φ.eventually_apply_mem_of_mem_nhds hW)
    exact ⟨I, hI, W', hW', fun t ht y hy ↦ hIW (mk_mem_prod ht hy)⟩
  choose IE hIE WE hWE hE using fun (j : Fin (n + 1)) (hj : 0 < (j : ℕ)) ↦ key _ _ (hN j hj)
  choose IV hIV WV hWV hVW using fun j : Fin (n + 1) ↦ key _ _ (hV j)
  obtain ⟨IL, hIL, WL, hWL, hLW⟩ := key _ _ hWr
  obtain ⟨ε₁, hε₁, hε₁I⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (Filter.iInter_mem.2 fun j ↦ inter_mem (Filter.iInter_mem.2 (hIE j)) (hIV j)) hIL)
  -- The partner on the slice, for times below `min ε₁ 1`.
  obtain ⟨δ₁, hδ₁, N₁, hN₁, V₁, hV₁, N', hN', hpart⟩ :=
    ht.exists_eq_negGradientFlow_of_mem_paramChains_of_mem_unstableSet hΦ hU hv₀r hv₀ρ hv₀
      hb.read_mem_unstableSet hH (lt_min hε₁ one_pos)
  -- The neighbourhoods asked of the chain before the move.
  let Nc : ℕ → Set M := fun j ↦
    if hj : j < n + 1 then N₁ j ∩ ⋂ h0 : 0 < j, WE ⟨j, hj⟩ h0 else univ
  let Vc : ℕ → Set M := fun j ↦
    if hj : j < n + 1 then WV ⟨j, hj⟩ ∩ (if j < n then V₁ j else N' ∩ WL) else univ
  have hNc : ∀ j : Fin (n + 1), Nc j = N₁ j ∩ ⋂ h0 : 0 < (j : ℕ), WE j h0 := fun j ↦
    dite_eq_left j.isLt
  have hVc : ∀ j : Fin (n + 1), Vc j = WV j ∩ (if (j : ℕ) < n then V₁ j else N' ∩ WL) :=
    fun j ↦ dite_eq_left j.isLt
  have hNc_mem : ∀ j : Fin (n + 1), 0 < (j : ℕ) → Nc j ∈ 𝓝 ((P (0, s, v₀)).2.2 j).1 := by
    intro j hj
    rw [hNc]
    refine inter_mem ?_ (Filter.iInter_mem.2 (hWE j))
    obtain ⟨_ | i, hji⟩ := j
    · exact absurd hj (lt_irrefl 0)
    have hi : i < n := by omega
    have h := hN₁ i hi
    convert h using 2
    have he := hb.followsFlow.entrance_succ ⟨i, hi⟩
    rw [hb.exit_eq ⟨i, hi⟩] at he
    exact he
  have hVc_mem : ∀ j : Fin (n + 1), Vc j ∈ 𝓝 ((P (0, s, v₀)).2.2 j).2 := by
    intro j
    rw [hVc]
    refine inter_mem (hWV j) ?_
    split_ifs with hj
    · have h := hV₁ j hj
      convert h using 2
      exact hb.exit_eq ⟨j, hj⟩
    · have hjl : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hjl
      exact inter_mem (hx₁ ▸ hN') hWL
  filter_upwards [ht.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory hb hisol he₀
    hΓ hy₀ hS₀r hH₀ hS₀ hΦ hρ₀ hρ₀r hnd hSt hUn
    (lt_min hδ₁ (by positivity : 0 < δ / Real.exp 2)) hNc_mem hVc_mem hN₀]
    with u ⟨c, hc, hcδ, hcN, hcV, hc0, hcu⟩
  have hcN' : ∀ j : Fin (n + 1), (hj : 0 < (j : ℕ)) → (c.2.2 j).1 ∈ N₁ j ∩ WE j hj :=
    fun j hj ↦ by
      have h := hcN j hj
      rw [hNc] at h
      exact ⟨h.1, mem_iInter.1 h.2 hj⟩
  have hcV' : ∀ j : Fin (n + 1), (c.2.2 j).2 ∈ WV j ∩
      (if (j : ℕ) < n then V₁ j else N' ∩ WL) := fun j ↦ by
    simpa only [hVc] using hcV j
  have hcL : (c.2.2 (Fin.last n)).2 ∈ N' ∩ WL := by
    have h := (hcV' (Fin.last n)).2
    simpa only [Fin.val_last, lt_irrefl, ↓reduceIte] using h
  obtain ⟨t, ht0, -, htε, hτa, y, hy, v, hv, -, hslice, hPc⟩ :=
    hpart c hc (fun j ↦ (hcδ j).trans_le (min_le_left _ _)) (fun j hj ↦ (hcN' j hj).1)
      (fun j hj ↦ by simpa only [hj, ↓reduceIte] using (hcV' j).2) hcL.1 hc0.1
  have htI : ∀ i, t i ∈ ((⋂ j, (⋂ hj : 0 < ((j : Fin (n + 1)) : ℕ), IE j hj) ∩ IV j) ∩ IL) :=
    fun i ↦ hε₁I (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (htε i).trans_le (min_le_left _ _))
  have ht1 : ∀ i, |t i| < 1 := fun i ↦ (htε i).trans_le (min_le_right _ _)
  refine ⟨c.flowMove φ t, ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_, ?_, hcu.flowMove t, ?_, ?_⟩
  · rw [← hPc]
    exact ht.isGluingChart.isParamChart.mem_paramChains _ ⟨hτa, hy, hv⟩
  · rw [Chains.flowMove_snd_fst]
    exact Real.mul_exp_sub_lt_of_lt_div_exp (param_mem_of_mem_pieceChains _ hc j).1
      ((hcδ j).trans_le (min_le_right _ _))
      (by linarith [(abs_lt.1 (ht1 j)).2, (abs_lt.1 (ht1 ((j : ℕ) + 1))).1])
  · rw [Chains.flowMove_snd_snd]
    exact hE j hj (t j) (mem_iInter.1 (mem_iInter.1 (htI j).1 j).1 hj) _ (hcN' j hj).2
  · rw [Chains.flowMove_snd_snd]
    exact hVW j _ (mem_iInter.1 (htI _).1 j).2 _ (hcV' j).1
  · rw [Chains.flowMove_snd_snd]
    simpa only [Fin.val_zero, ht0, Flow.map_zero_apply] using hc0
  · exact hslice
  · rw [Chains.flowMove_snd_snd]
    exact hLW _ (htI _).2 _ hcL.2

end BoxChainData

end SymplecticGeometry

end
