/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainAlong
import SymplecticGeometry.Analysis.SpecialFunctions.Exp
import SymplecticGeometry.Dynamics.Flow.Tube
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BoxZero.Chain
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Step

/-!
# The gluing through several boxes: a chain through all boxes near a broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, and `u₀` the broken trajectory from `p` to `q` that it records. This file proves that
every broken trajectory `u` from `p` to `q` near `u₀` gives a chain through all `n + 1` boxes of
`BoxChainData.paramChains`, with small box parameters, with entrance and exit points in given
neighbourhoods of those of `P (0, s, v₀)`, whose entrance point into box `0` is read in the base
set `S₀` of the tower near a given point `y₀`, and which runs along the orbits of `u` against
`P (0, s, v₀)` (`SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory`).

The proof is an induction over the boxes. The base case is
`IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory`; the step,
`IsGluingTower.eventually_exists_snoc_runsAlongBrokenTrajectory`, moves the chain through the
first `k + 1` boxes along its orbits by small times and continues it through box `k + 1`. The
times are chosen so small that the moved points stay in the neighbourhoods asked for, and the
moved box parameters stay small (`Real.mul_exp_sub_lt_of_lt_div_exp`). The time by which box `0`
is moved is `0`, so a box parameter `0` and the entrance point into box `0` that the base case
gives when `p = D.c 1` stay as they are.

At an end `q = D.c (n + 1)` where `P (0, s, v₀)` leaves its last box at `D.c (n + 1)`, every chain
that runs along `u` leaves its last box at `D.c (n + 1)`; if it lies in
`BoxChainData.paramChains` with last box parameter in `[0, 1]`, that parameter is `0`, unless the
chain has a single box and `p = D.c 1` (`IsGluingTower.exit_last_eq_c_of_runsAlongBrokenTrajectory`,
`IsGluingTower.param_last_eq_zero_of_runsAlongBrokenTrajectory`).

## Main results

* `IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory_of_le`: near `u₀`, a
  chain through the first `k + 1` boxes along the orbits of `u`, for every `k ≤ n`.
* `IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory`: its case `k = n`,
  a chain through all boxes, with box parameter `0` at an end that sits at the critical point of
  its box.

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

/-- **Near the broken chain, a chain through the first `k + 1` boxes along a broken trajectory.**
Let the critical points of `f` be isolated, let `P (0, s, v₀)` be the chain broken along the
trajectory of a gluing tower `ht` through `n + 1` boxes, whose points on the levels `lv` record a
broken trajectory `u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let
`D'` be the data `D` with the fields `ρ₀`, `r`, `T` of the tower, and let `k ≤ n`. Assume the
hypotheses of the case of box `0`,
`IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory`, and, for every
box `j ≤ k`, that `D.c (j + 1)` is a nondegenerate critical point and that the points of the box
`j` of radius `r j` whose reading lies in the stable, resp. unstable, set of `D.c (j + 1)` lie on
the stable, resp. unstable, factor. Write `b` for the first point and the first `k + 1` pieces of
`P (0, s, v₀)`.

Then for every `δ > 0`, all neighbourhoods `N j` of the entrance points of `b` into the boxes
`0 < j ≤ k`, `V j` of its exit points from the boxes `j ≤ k`, and `N₀` of `y₀`, every broken
trajectory `u` from `p` to `q` near `u₀` has a chain `c` of `D'.paramChains Γ (Icc 0 a₀) (k + 1)`
with box parameters `< δ`, whose entrance point into each box `0 < j` lies in `N j`, whose exit
point from each box `j` lies in `V j`, whose entrance point into box `0` is read in `S₀ ∩ N₀`,
and which runs along the orbits of `u` against `b` (`BoxChainData.RunsAlongBrokenTrajectory`).
If `p = D.c 1`, its box parameter of box `0` is `0` and its entrance point into box `0` is
`(D.B 0).read (y₀, 0)`. -/
theorem IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory_of_le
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
    {k : ℕ} (hk : k ≤ n)
    (hnd : ∀ j ≤ k, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    (hSt : ∀ j ≤ k, (D.B j).StableSetOnFactor (r j))
    (hUn : ∀ j ≤ k, (D.B j).UnstableSetOnFactor (r j))
    {δ : ℝ} (hδ : 0 < δ) {N V : ℕ → Set M}
    (hN : ∀ j : Fin (k + 1), 0 < (j : ℕ) →
      N j ∈ 𝓝 ((P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)).1)
    (hV : ∀ j : Fin (k + 1), V j ∈ 𝓝 ((P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)).2)
    {N₀ : Set (D.B 0).stable} (hN₀ : N₀ ∈ 𝓝 y₀) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ c : Chains M (k + 1),
        c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a₀)
          (k + 1) ∧
        (∀ j, c.2.1 j < δ) ∧ (∀ j : Fin (k + 1), 0 < (j : ℕ) → (c.2.2 j).1 ∈ N j) ∧
        (∀ j : Fin (k + 1), (c.2.2 j).2 ∈ V j) ∧ (D.B 0).readStable (c.2.2 0).1 ∈ S₀ ∩ N₀ ∧
        D.RunsAlongBrokenTrajectory
          (((P (0, s, v₀)).1, fun j ↦ (P (0, s, v₀)).2.1 (Fin.castLE (by omega) j),
            fun j ↦ (P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)) : Chains M (k + 1))
          lv p q u c ∧
        (p = D.c 1 → c.2.1 0 = 0 ∧ (c.2.2 0).1 = (D.B 0).read (y₀, 0)) := by
  induction k generalizing δ N V with
  | zero =>
    have ha₀ : 0 < a₀ := ht.isGluingChart.isParamChart.pos
    filter_upwards [ht.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory hb hisol he₀
      hΓ hy₀ hS₀r hH₀ hS₀ hΦ hρ₀ hρ₀r (hnd 0 le_rfl)
      (by simpa only [ht.r_zero] using hSt 0 le_rfl)
      (by simpa only [ht.r_zero] using hUn 0 le_rfl) ha₀ hδ (hV 0) hN₀]
      with u ⟨c, hc, hcδ, hc0, hcV, hcu, hcs⟩
    refine ⟨c, hc, fun j ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_, hc0, ?_, hcs⟩
    · rwa [Fin.fin_one_eq_zero j]
    · exact absurd hj (by rw [Fin.fin_one_eq_zero j]; exact lt_irrefl 0)
    · rwa [Fin.fin_one_eq_zero j]
    · convert hcu using 3 <;> funext j <;> rw [Fin.fin_one_eq_zero j] <;> rfl
  | succ k ih =>
    set φ := negGradientFlow g hf
    -- Small times move points near the entrance and exit points of the first `k + 1` pieces of
    -- the broken chain into `N` and `V`.
    have key : ∀ (z : M) (W : Set M), W ∈ 𝓝 z →
        ∃ I ∈ 𝓝 (0 : ℝ), ∃ W' ∈ 𝓝 z, ∀ t ∈ I, ∀ y ∈ W', φ t y ∈ W := fun z W hW ↦ by
      obtain ⟨I, hI, W', hW', hIW⟩ := Filter.mem_prod_iff.1 (φ.eventually_apply_mem_of_mem_nhds hW)
      exact ⟨I, hI, W', hW', fun t ht y hy ↦ hIW (mk_mem_prod ht hy)⟩
    choose IE hIE WE hWE hE using fun (j : Fin (k + 1)) (hj : 0 < (j : ℕ)) ↦
      key _ _ (hN j.castSucc hj)
    choose IV hIV WV hWV hVW using fun j : Fin (k + 1) ↦ key _ _ (hV j.castSucc)
    obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.1
      (Filter.iInter_mem.2 fun j ↦ inter_mem (Filter.iInter_mem.2 (hIE j)) (hIV j))
    -- The step through box `k + 1`.
    obtain ⟨δ', hδ', U, V', hU, hV', hstep⟩ :=
      ht.eventually_exists_snoc_runsAlongBrokenTrajectory hb hisol hΦ hk (hnd (k + 1) le_rfl)
        (hSt (k + 1) le_rfl) (hUn (k + 1) le_rfl) hδ (lt_min hε one_pos)
        (hN (Fin.last (k + 1)) (Nat.succ_pos k)) (hV (Fin.last (k + 1)))
    -- The neighbourhoods asked of the chain through the first `k + 1` boxes.
    let N₁ : ℕ → Set M := fun j ↦
      if hj : j < k + 1 then U j ∩ ⋂ h0 : 0 < j, WE ⟨j, hj⟩ h0 else univ
    let V₁ : ℕ → Set M := fun j ↦ if hj : j < k + 1 then V' j ∩ WV ⟨j, hj⟩ else univ
    have hN₁ : ∀ j : Fin (k + 1), N₁ j = U j ∩ ⋂ h0 : 0 < (j : ℕ), WE j h0 := fun j ↦
      dite_eq_left j.isLt
    have hV₁ : ∀ j : Fin (k + 1), V₁ j = V' j ∩ WV j := fun j ↦ dite_eq_left j.isLt
    filter_upwards [ih (by omega) (fun j hj ↦ hnd j (by omega)) (fun j hj ↦ hSt j (by omega))
      (fun j hj ↦ hUn j (by omega)) (lt_min hδ' (by positivity : 0 < δ / Real.exp 2))
      (N := N₁) (V := V₁)
      (fun j hj ↦ (hN₁ j).symm ▸ inter_mem (hU j hj) (Filter.iInter_mem.2 (hWE j)))
      (fun j ↦ (hV₁ j).symm ▸ inter_mem (hV' j) (hWV j)), hstep]
      with u ⟨c, hc, hcδ, hcN, hcV, hc0, hcu, hcs⟩ hu
    have hcN' : ∀ j : Fin (k + 1), (hj : 0 < (j : ℕ)) → (c.2.2 j).1 ∈ U j ∩ WE j hj :=
      fun j hj ↦ by
        have h := hcN j hj
        rw [hN₁] at h
        exact ⟨h.1, mem_iInter.1 h.2 hj⟩
    have hcV' : ∀ j : Fin (k + 1), (c.2.2 j).2 ∈ V' j ∩ WV j := fun j ↦ by
      simpa only [hV₁] using hcV j
    obtain ⟨t, c', ht0, -, htε, hc', hinit, hδl, hNl, hVl, hc'u⟩ :=
      hu c hc (fun j ↦ (hcδ j).trans_le (min_le_left _ _)) (fun j hj ↦ (hcN' j hj).1)
        (fun j ↦ (hcV' j).1) hc0.1 hcu
    have htI : ∀ i (j : Fin (k + 1)), t i ∈ (⋂ hj : 0 < (j : ℕ), IE j hj) ∩ IV j :=
      fun i j ↦ mem_iInter.1 (hεI (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs]
        exact (htε i).trans_le (min_le_left _ _))) j
    have ht1 : ∀ i, |t i| < 1 := fun i ↦ (htε i).trans_le (min_le_right _ _)
    -- The first `k + 1` pieces of `c'` are those of `c` moved by the times `t`.
    have hc'τ : ∀ j : Fin (k + 1), c'.2.1 j.castSucc = c.2.1 j * Real.exp (t j - t (j + 1)) :=
      fun j ↦ by
        simpa only [Chains.init_snd_fst, Fin.init_def, Chains.flowMove_snd_fst] using
          congrArg (fun c ↦ c.2.1 j) hinit
    have hc'e : ∀ j : Fin (k + 1),
        c'.2.2 j.castSucc = (φ (t j) (c.2.2 j).1, φ (t (j + 1)) (c.2.2 j).2) := fun j ↦ by
      simpa only [Chains.init_snd_snd, Fin.init_def, Chains.flowMove_snd_snd] using
        congrArg (fun c ↦ c.2.2 j) hinit
    refine ⟨c', hc', fun j ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_, ?_, hc'u, fun hp ↦ ?_⟩
    · induction j using Fin.lastCases with
      | last => exact hδl
      | cast j =>
        rw [hc'τ j]
        exact Real.mul_exp_sub_lt_of_lt_div_exp (param_mem_of_mem_pieceChains _ hc j).1
          ((hcδ j).trans_le (min_le_right _ _))
          (by linarith [(abs_lt.1 (ht1 j)).2, (abs_lt.1 (ht1 ((j : ℕ) + 1))).1])
    · induction j using Fin.lastCases with
      | last => exact hNl
      | cast j =>
        rw [Fin.val_castSucc] at hj
        rw [hc'e j]
        exact hE j hj (t j) (mem_iInter.1 (htI _ j).1 hj) _ (hcN' j hj).2
    · induction j using Fin.lastCases with
      | last => exact hVl
      | cast j =>
        rw [hc'e j]
        exact hVW j _ (htI _ j).2 _ (hcV' j).2
    · rw [← Fin.castSucc_zero, hc'e 0]
      simpa only [Fin.val_zero, ht0, Flow.map_zero_apply] using hc0
    · -- The time `t 0 = 0` keeps the entrance point into box `0`, and the box parameter `0`
      -- stays `0`.
      obtain ⟨hs0, hse⟩ := hcs hp
      refine ⟨?_, ?_⟩
      · rw [← Fin.castSucc_zero, hc'τ 0, hs0, zero_mul]
      · rw [← Fin.castSucc_zero, hc'e 0]
        simpa only [Fin.val_zero, ht0, Flow.map_zero_apply] using hse

/-- **A chain along a broken trajectory that ends at the critical point of the last box leaves
that box at it.** Let `P (0, s, v₀)` be the chain broken along the trajectory of a gluing tower
`ht` through `n + 1` boxes, whose points on the levels `lv` record a broken trajectory from `p` to
`q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let `q = D.c (n + 1)` be the critical
point of the last box, at which `P (0, s, v₀)` leaves it: `(D.B n).read (0, v₀) = D.c (n + 1)`.
Then every chain `c` that runs along the orbits of a broken trajectory `u` from `p` to `q` against
`P (0, s, v₀)` (`BoxChainData.RunsAlongBrokenTrajectory`) leaves its last box at `D.c (n + 1)`:
the point of `u` on the level of `q` is `q`, whose orbit is `{q}`. -/
theorem IsGluingTower.exit_last_eq_c_of_runsAlongBrokenTrajectory
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q) (hq : q = D.c (n + 1))
    (hv₀ : (D.B n).read (0, v₀) = D.c (n + 1)) {u : lv ⁻¹' Ioo (f q) (f p) → M}
    (hu : u ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv p q) {c : Chains M (n + 1)}
    (hcu : D.RunsAlongBrokenTrajectory (P (0, s, v₀)) lv p q u c) :
    (c.2.2 (Fin.last n)).2 = D.c (n + 1) := by
  have ho : ((P (0, s, v₀)).2.2 (Fin.last n)).2 = q := hb.exit_last_eq.trans (hv₀.trans hq.symm)
  have h := hcu.exit_mem_orbit (Fin.last n) (by rw [ho]; exact ⟨le_rfl, hq ▸ hb.c_last_le⟩)
  rw [ho, Flow.brokenTrajectoryLevelPoint_of_le_apply hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) (Flow.mem_brokenTrajectorySpace.1 hu).2 le_rfl] at h
  obtain ⟨t, htc⟩ := (Flow.mem_orbit_iff _).1 h
  rw [← htc, hq, negGradientFlow_eq_self g hf (hb.c_mem_criticalPoints n le_rfl)]

/-- **A chain along a broken trajectory that ends at the critical point of the last box is broken
in that box.** Let `P (0, s, v₀)`, `p` and `q = D.c (n + 1)` be as in
`IsGluingTower.exit_last_eq_c_of_runsAlongBrokenTrajectory`, with
`(D.B n).read (0, v₀) = D.c (n + 1)`, let `D.Φ` read the flow in the boxes
(`BoxChainData.ReadsFlow`), and let the chain have more than one box or `p ≠ D.c 1`. Let `D'` be
the data `D` with the fields `ρ₀`, `r`, `T` of the tower. Then every chain `c` of
`D'.paramChains Γ I (n + 1)` whose last box parameter lies in `[0, 1]` and which runs along the
orbits of a broken trajectory `u` from `p` to `q` against `P (0, s, v₀)`
(`BoxChainData.RunsAlongBrokenTrajectory`) has last box parameter `0`.

For a positive parameter, the exit point `D.c (n + 1)` would lie on the orbit of the entrance
point, which would then be `D.c (n + 1)`; but it lies on the orbit of the point of `u` on a level
strictly above `f q`. -/
theorem IsGluingTower.param_last_eq_zero_of_runsAlongBrokenTrajectory
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q) (hΦ : D.ReadsFlow) (hq : q = D.c (n + 1))
    (hv₀ : (D.B n).read (0, v₀) = D.c (n + 1)) (hnp : 0 < n ∨ p ≠ D.c 1)
    {u : lv ⁻¹' Ioo (f q) (f p) → M}
    (hu : u ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv p q) {I : Set ℝ}
    {c : Chains M (n + 1)}
    (hc : c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ I (n + 1))
    (hτ : c.2.1 (Fin.last n) ∈ Icc 0 1)
    (hcu : D.RunsAlongBrokenTrajectory (P (0, s, v₀)) lv p q u c) :
    c.2.1 (Fin.last n) = 0 := by
  have hcrit := negGradientFlow_eq_self g hf (hb.c_mem_criticalPoints n le_rfl)
  -- The entrance point of `P (0, s, v₀)` into its last box lies strictly between the levels of
  -- `q` and `p`.
  have he : f ((P (0, s, v₀)).2.2 (Fin.last n)).1 ∈ Ioo (f q) (f p) := by
    rw [hq]
    rcases n with _ | n
    · exact hb.entrance_zero_mem_Ioo (hnp.resolve_left (lt_irrefl 0))
    · have h := hb.entrance_succ_mem_Ioo (Fin.last n)
      have hc := hb.c_le (Fin.last n).castSucc
      simp only [Fin.succ_last, Fin.val_last, Fin.val_castSucc] at h hc
      exact ⟨h.1, h.2.trans_le hc⟩
  refine hτ.1.antisymm' (not_lt.1 fun hpos ↦ ?_)
  -- For a positive parameter, the last piece runs along an orbit, so it enters at `D.c (n + 1)`.
  have hpiece := ((mem_pieceChains_iff _).1 hc (Fin.last n)).2.1
  rw [boxPieces_of_pos _ hpos] at hpiece
  have hflow := snd_eq_negGradientFlow_fst_of_mem_segmentPieces _ (hΦ.of_le ht.r_le)
    (neg_nonneg.2 (Real.log_nonpos hτ.1 hτ.2)) hpiece
  rw [ht.exit_last_eq_c_of_runsAlongBrokenTrajectory hb hq hv₀ hu hcu] at hflow
  have hent : (c.2.2 (Fin.last n)).1 = D.c (n + 1) := by
    rw [← (negGradientFlow g hf).map_neg_apply_map (-Real.log (c.2.1 (Fin.last n)))
      (c.2.2 (Fin.last n)).1, ← hflow, hcrit]
  -- But it lies on the orbit of the point of `u` on the level of the entrance point of
  -- `P (0, s, v₀)`, which is then `D.c (n + 1)`, on the level of `q`.
  have h := hcu.entrance_mem_orbit (Fin.last n) (Ioo_subset_Icc_self he)
  rw [hent] at h
  obtain ⟨t, htc⟩ := (Flow.mem_orbit_iff _).1 h
  have hL := congrArg (negGradientFlow g hf (-t)) htc
  rw [Flow.map_neg_apply_map, hcrit] at hL
  have hlev := apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hu (Ioo_subset_Icc_self he)
  rw [hL] at hlev
  exact he.1.ne (by rw [hq]; exact hlev)

/-- **Near the broken chain, a chain through all boxes along a broken trajectory.** Let the
critical points of `f` be isolated, let `P (0, s, v₀)` be the chain broken along the trajectory
of a gluing tower `ht` through `n + 1` boxes, whose points on the levels `lv` record a broken
trajectory `u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let `D'`
be the data `D` with the fields `ρ₀`, `r`, `T` of the tower. Assume the hypotheses of the case of
box `0`, `IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory`, and,
for every box `j ≤ n`, that `D.c (j + 1)` is a nondegenerate critical point and that the points
of the box `j` of radius `r j` whose reading lies in the stable, resp. unstable, set of
`D.c (j + 1)` lie on the stable, resp. unstable, factor.

Then for every `δ > 0`, all neighbourhoods `N j` of the entrance points of `P (0, s, v₀)` into the
boxes `0 < j ≤ n`, `V j` of its exit points from the boxes `j ≤ n`, and `N₀` of `y₀`, every
broken trajectory `u` from `p` to `q` near `u₀` has a chain `c` of
`D'.paramChains Γ (Icc 0 a₀) (n + 1)` with box parameters `< δ`, whose entrance point into each
box `0 < j` lies in `N j`, whose exit point from each box `j` lies in `V j`, whose entrance point
into box `0` is read in `S₀ ∩ N₀`, and which runs along the orbits of `u` against `P (0, s, v₀)`
(`BoxChainData.RunsAlongBrokenTrajectory`). Moreover, at the ends:
* if `p = D.c 1`, the box parameter of box `0` is `0` and the entrance point into box `0` is
  `(D.B 0).read (y₀, 0)`;
* if `q = D.c (n + 1)` and `P (0, s, v₀)` leaves its last box at it,
  `(D.B n).read (0, v₀) = D.c (n + 1)`, the box parameter of the last box is `0` and the exit
  point from it is `D.c (n + 1)`. -/
theorem IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory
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
    (hUn : ∀ j ≤ n, (D.B j).UnstableSetOnFactor (r j))
    {δ : ℝ} (hδ : 0 < δ) {N V : ℕ → Set M}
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
          c.2.1 (Fin.last n) = 0 ∧ (c.2.2 (Fin.last n)).2 = D.c (n + 1)) := by
  -- Box parameters `< min δ 1` lie in `[0, 1]`, where the last one vanishes at such an end.
  filter_upwards [ht.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory_of_le hb hisol
    he₀ hΓ hy₀ hS₀r hH₀ hS₀ hΦ hρ₀ hρ₀r le_rfl hnd hSt hUn (lt_min hδ one_pos) hN hV hN₀,
    self_mem_nhdsWithin] with u ⟨c, hc, hcδ, hcN, hcV, hc0, hcu, hcs⟩ hu
  -- `Fin.castLE le_rfl` is the identity, so the chain `b` of the general case is `P (0, s, v₀)`.
  have hcu : D.RunsAlongBrokenTrajectory (P (0, s, v₀)) lv p q u c := hcu
  refine ⟨c, hc, fun j ↦ (hcδ j).trans_le (min_le_left _ _), hcN, hcV, hc0, hcu, hcs,
    fun hq hv₀ ↦ ⟨?_, ht.exit_last_eq_c_of_runsAlongBrokenTrajectory hb hq hv₀ hu hcu⟩⟩
  by_cases hnp : 0 < n ∨ p ≠ D.c 1
  · exact ht.param_last_eq_zero_of_runsAlongBrokenTrajectory hb hΦ hq hv₀ hnp hu hc
      ⟨(param_mem_of_mem_pieceChains _ hc _).1, ((hcδ _).trans_le (min_le_right _ _)).le⟩ hcu
  · -- A single box from `D.c 1`: the box parameter vanishes by the start.
    push Not at hnp
    obtain rfl : n = 0 := Nat.le_zero.1 hnp.1
    exact (hcs hnp.2).1

end BoxChainData

end SymplecticGeometry

end
