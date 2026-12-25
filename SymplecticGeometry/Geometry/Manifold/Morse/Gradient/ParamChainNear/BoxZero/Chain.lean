/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainAlong
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BoxZero.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BoxZero.End
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BoxZero.Start

/-!
# The gluing through several boxes: the chain through box `0` near a broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, and `u₀` the broken trajectory from `p` to `q` that it records. This file proves that
every broken trajectory `u` from `p` to `q` near `u₀` gives a chain through box `0` of
`BoxChainData.paramChains` with a small box parameter, whose entrance point is read in the base
set `S₀` of the tower near `y₀`, whose exit point lies near that of `P (0, s, v₀)`, and which runs
along the orbits of `u` against the piece of box `0` of `P (0, s, v₀)`
(`SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory`). This is the base case of the
induction over the boxes of the tower.

The hypotheses on the base set are those that
`SymplecticGeometry.BoxChainData.exists_homeomorph_brokenEndChains` provides: when `u₀` starts
above box `0` (`p ≠ D.c 1`), `S₀` is a neighbourhood of `y₀` in a slice `y₀ + H₀` transverse to
the flow; when it starts at the critical point of box `0`, it is only asked that `y₀ ∈ S₀`.

The proof is a case split over the three cases proved in
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BoxZero.Basic`,
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BoxZero.End` and
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BoxZero.Start`:
* `p ≠ D.c 1`, and the chain passes through more than one box or `q ≠ D.c 1`:
  `IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_start_ne_c`;
* `p ≠ D.c 1` and `q = D.c 1`:
  `IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_end_eq_c`;
* `p = D.c 1`, where the box parameter is `0` and the entrance point is read from `(y₀, 0)`:
  `IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_start_eq_c`.

## Main results

* `IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory`: near `u₀`, a
  chain through box `0` along the orbits of `u`, wherever `u₀` starts and ends, with box
  parameter `0` and entrance point `(D.B 0).read (y₀, 0)` when `u₀` starts at `D.c 1`.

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

/-- **Near the broken chain, a chain through box `0` along a broken trajectory.** Let the critical
points of `f` be isolated, let `P (0, s, v₀)` be the chain broken along the trajectory of a gluing
tower `ht`, whose points on the levels `lv` record a broken trajectory `u₀` from `p` to `q`
(`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let `D'` be the data `D` with the fields
`ρ₀`, `r`, `T` of the tower. Assume:
* the entrance point `e` of `P (0, s, v₀)` into box `0` is `(D.B 0).read (y₀, 0)`, and the
  entrance disc of box `0` is `BoxChainData.baseDisc`;
* the base set `S₀` of the tower contains `y₀` and lies in the closed ball of radius `D.r 0`;
* if `p ≠ D.c 1`, the velocity of the stable coordinate along the orbit of `e` is nonzero at `e`,
  `H₀` is a complement of its line, and `S₀` is a neighbourhood of `y₀` in the slice `y₀ + H₀`;
* `D.Φ` reads the flow in the boxes (`BoxChainData.ReadsFlow`), `0 < D.ρ₀ 0 ≤ D.r 0`, `D.c 1` is
  a nondegenerate critical point, and the points of the box of radius `D.r 0` whose reading lies
  in the stable, resp. unstable, set of `D.c 1` lie on the stable, resp. unstable, factor.

Then for all `a, δ > 0`, every neighbourhood `V` of the exit point of `P (0, s, v₀)` from box `0`
and every neighbourhood `N` of `y₀`, every broken trajectory `u` from `p` to `q` near `u₀` has a
chain `c` through box `0` in `D'.paramChains Γ (Icc 0 a) 1` with box parameter `< δ`, whose
entrance point is read in `S₀ ∩ N`, whose exit point lies in `V`, and which runs along the orbits
of `u` against the piece of box `0` of `P (0, s, v₀)` (`BoxChainData.RunsAlongBrokenTrajectory`),
and which, if `p = D.c 1`, has box parameter `0` and entrance point `(D.B 0).read (y₀, 0)`. -/
theorem IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory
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
    (hnd : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c 1))
    (hSt : (D.B 0).StableSetOnFactor (D.r 0)) (hUn : (D.B 0).UnstableSetOnFactor (D.r 0))
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {V : Set M} (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 0).2)
    {N : Set (D.B 0).stable} (hN : N ∈ 𝓝 y₀) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ c : Chains M 1,
        c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a) 1 ∧
        c.2.1 0 < δ ∧ (D.B 0).readStable (c.2.2 0).1 ∈ S₀ ∩ N ∧ (c.2.2 0).2 ∈ V ∧
        D.RunsAlongBrokenTrajectory
          (((P (0, s, v₀)).1, fun _ ↦ (P (0, s, v₀)).2.1 0, fun _ ↦ (P (0, s, v₀)).2.2 0) :
            Chains M 1) lv p q u c ∧
        (p = D.c 1 → c.2.1 0 = 0 ∧ (c.2.2 0).1 = (D.B 0).read (y₀, 0)) := by
  rcases eq_or_ne p (D.c 1) with hp | hp
  · -- A start at the critical point of box `0`: the chain enters box `0` at `(D.B 0).read (y₀, 0)`
    -- with box parameter `0`.
    have hy₀r := mem_closedBall_zero_iff.1 (hS₀r hy₀)
    have hr : 0 < D.r 0 := hρ₀.trans_le hρ₀r
    filter_upwards
      [ht.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_start_eq_c hb hisol hp
        hΓ hy₀r hΦ hr hUn ha.le hV] with u ⟨c, hc, hc0, hce, hcV, _, hcu⟩
    refine ⟨c, hc, hc0 ▸ hδ, ?_, hcV, hcu, fun _ ↦ ⟨hc0, hce⟩⟩
    rw [hce, (D.B 0).readStable_read
      (ht.mapsTo_addL_zero ⟨mem_closedBall_zero_iff.2 hy₀r, mem_closedBall_self hr.le⟩)]
    exact ⟨hy₀, mem_of_mem_nhds hN⟩
  obtain ⟨hd, hH₀⟩ := hH₀ hp
  -- Away from the critical point of box `0`, the last conclusion holds vacuously.
  suffices h : ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
      D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ c : Chains M 1,
        c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a) 1 ∧
        c.2.1 0 < δ ∧ (D.B 0).readStable (c.2.2 0).1 ∈ S₀ ∩ N ∧ (c.2.2 0).2 ∈ V ∧
        D.RunsAlongBrokenTrajectory
          (((P (0, s, v₀)).1, fun _ ↦ (P (0, s, v₀)).2.1 0, fun _ ↦ (P (0, s, v₀)).2.2 0) :
            Chains M 1) lv p q u c by
    filter_upwards [h] with u ⟨c, hc, hcδ, hc0, hcV, hcu⟩
    exact ⟨c, hc, hcδ, hc0, hcV, hcu, fun h ↦ absurd h hp⟩
  by_cases hnq : 0 < n ∨ q ≠ D.c 1
  · exact ht.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_start_ne_c hb hisol
      hp he₀ hnq hΓ hd hH₀ (hS₀ hp) hS₀r hΦ hρ₀ hρ₀r hnd hSt hUn ha hδ hV hN
  · push Not at hnq
    exact ht.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_end_eq_c hb hisol hp
      hnq.2 he₀ hΓ hd hH₀ (hS₀ hp) hS₀r hρ₀ hρ₀r hSt ha hδ hV hN

end BoxChainData

end SymplecticGeometry

end
