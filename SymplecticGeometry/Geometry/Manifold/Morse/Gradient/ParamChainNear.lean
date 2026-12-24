/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Topology.Closure

/-!
# The gluing through several boxes: broken trajectories near the broken chain, on levels

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, and `u₀` the broken trajectory from `p` to `q` that its points on dense levels record
(`SymplecticGeometry.BoxChainData.chainLevelPoints`). This file describes how the broken
trajectories `u` near `u₀`, in the space of broken trajectories from `p` to `q`, pass the boxes,
read off on the levels of the entrance and exit points of `P (0, s, v₀)`:

* when the critical points of `f` are isolated, the point of `u` on the level of a point `z` of
  the orbits of the broken chain, or of a critical point of its boxes, tends to `z` as `u` tends
  to `u₀`; in particular this holds for the entrance and exit points of the boxes and for the
  first and last points of the chain;
* in box `j`, `u₀` passes through no critical point other than `D.c (j + 1)` between the levels
  of the entrance and exit points;
* in box `j`, when the critical points of `f` are isolated, the factor `e^{-T}` of the transit
  time `T` of `u` from the level of the entrance point to that of the exit point tends to `0`;
  when `f` has finitely many critical points and `f (D.c (j + 1))` lies strictly between these
  levels, near `u₀` the transit time is `∞` exactly when `u` passes through `D.c (j + 1)`, and
  then `u` runs into `D.c (j + 1)` from the level of the entrance point and out of it to the level
  of the exit point;
* from the exit point of box `j` to the entrance point of box `j + 1`, when the critical points of
  `f` are isolated, near `u₀` the transit time of `u` is finite, and its real value tends to the
  time `τ` that the flow takes from the exit point of the broken chain to its next entrance point.

When the transit time between two levels is finite, the flow carries the point of `u` on the
first level in that time to its point on the second, for every `u`
(`SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime`).

These are the facts on `u₀` of `Morse/Gradient/ParamChainLevelPoints.lean`, carried to nearby
broken trajectories by the continuity of the points on levels and of transit times, and by the
fact that nearby broken trajectories break only at critical points of `u₀`
(`Morse/Gradient/BrokenTrajectory/Level.lean`). No hypothesis is made on the critical points of
`f` through which `u₀` does not pass.

## Main results

* `BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`: the points
  of nearby broken trajectories on the level of a point `z` of the broken chain tend to `z`.
* `BoxChainData.IsGluingTower.tendsto_exp_neg_brokenTrajectoryTransitTime_entrance_exit`: in a box,
  `e^{-T}` tends to `0`.
* `BoxChainData.IsGluingTower.eq_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq`: in a box,
  `u₀` passes through no other critical point.
* `BoxChainData.IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff`:
  near `u₀`, the transit time through a box is `∞` exactly when the broken trajectory passes
  through the critical point of the box.
* `BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_mem_stableSet`,
  `BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_exit_mem_unstableSet`: near
  `u₀`, a broken trajectory through the critical point of a box runs into it from the level of the
  entrance point and out of it to the level of the exit point.
* `BoxChainData.IsGluingTower.eventually_brokenTrajectoryTransitTime_exit_entrance_ne_top`,
  `BoxChainData.IsGluingTower.tendsto_toReal_brokenTrajectoryTransitTime_exit_entrance`: between
  two boxes, the transit time is eventually finite and its real value tends to `τ`.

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

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf) {n : ℕ}

open Filter Metric Topology

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {ι : Type*} {lv : ι → ℝ}
  (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀) {y₀ : (D.B 0).stable} {s : Y}
  {v₀ : (D.B n).unstable} (hs : s ∈ S) (hv₀r : v₀ ∈ closedBall 0 (r n)) {t : ℝ}
  (hfst : (P (0, s, v₀)).1 = negGradientFlow g hf t ((D.B 0).read (y₀, 0)))
  (hent₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0))
  (hexit : ∀ j : Fin n, ((P (0, s, v₀)).2.2 j.castSucc).2 = w j)
  (hlast : ((P (0, s, v₀)).2.2 (Fin.last n)).2 = (D.B n).read (0, v₀))
  (hy₀ : (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).stableSet (D.c 1))
  (hx : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)))
  (hx' : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1))))
  (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
  (hv₀ : (D.B n).read (0, v₀) ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
  (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {p q : M}
  (hp : p = D.c 1 ∨ (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet p)
  (hq : q = D.c (n + 1) ∨ (D.B n).read (0, v₀) ∈ (negGradientFlow g hf).stableSet q)
  (hdense : Ioo (f q) (f p) ⊆ closure (range lv))
  (hlv : ∀ i : lv ⁻¹' Ioo (f q) (f p), ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
  (hu : D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p) ∈
    (negGradientFlow g hf).brokenTrajectorySpace f lv p q)
  (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
include ht hs hv₀r hfst hent₀ hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu hisol

/-- **Near the broken chain, broken trajectories pass near its points.** Under the hypotheses of
`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let the critical
points of `f` be isolated, and let `u₀` be the broken trajectory from `p` to `q` recorded by
`P (0, s, v₀)`. For every point `z` with `f z ∈ [f q, f p]` on the orbit of
`(D.B 0).read (y₀, 0)`, on the orbit of one of the points `x j`, `j < n`, or on the orbit of
`(D.B n).read (0, v₀)`, and for every critical point `z = D.c (j + 1)`, `j ≤ n`, with
`f z ∈ [f q, f p]`, the point on the level `f z` of a broken trajectory `u` from `p` to `q` tends to
`z` as `u` tends to `u₀`. This applies to the entrance and exit points of the boxes, and to the
first and last points of the chain. -/
theorem IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints {z : M}
    (hz : z ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, z ∈ (negGradientFlow g hf).orbit (x j)) ∨
      z ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨ ∃ j ≤ n, D.c (j + 1) = z)
    (hfz : f z ∈ Icc (f q) (f p)) :
    Tendsto (fun u ↦ (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
        ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f z))
      (𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (𝓝 z) := by
  have h := continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol hdense (f z)
    _ hu
  rwa [ContinuousWithinAt, IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs
    hv₀r hfst hent₀ hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu hz hfz] at h

/-- **Near the broken chain, the factor `e^{-T}` of the transit time through a box tends to `0`.**
Under the hypotheses of
`BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`, let `e` and `o`
be the entrance and exit points of `P (0, s, v₀)` for its box `j ≤ n`, with `f e ≤ f p`,
`f q ≤ f o` and `f o < f e`. Then `EReal.exp (-T u)`, where `T u` is the transit time of a broken
trajectory `u` from `p` to `q` from the level of `e` to the level of `o`, tends to `0` as `u` tends
to the broken trajectory recorded by `P (0, s, v₀)`. -/
theorem IsGluingTower.tendsto_exp_neg_brokenTrajectoryTransitTime_entrance_exit
    (j : Fin (n + 1)) (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p)
    (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2)
    (hoe : f ((P (0, s, v₀)).2.2 j).2 < f ((P (0, s, v₀)).2.2 j).1) :
    Tendsto (fun u ↦ EReal.exp (-((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
        ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1)
        (f ((P (0, s, v₀)).2.2 j).2) : EReal)))
      (𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (𝓝 0) := by
  have h := continuousOn_exp_neg_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense
    ⟨ho.trans hoe.le, he⟩ hoe _ hu
  rwa [ContinuousWithinAt,
    IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_entrance_exit_eq_top D ht hs hv₀r
      hfst hent₀ hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu j he ho,
    EReal.coe_ennreal_top, EReal.neg_top, EReal.exp_bot] at h

omit hisol in
/-- **In a box, the broken chain passes through no critical point other than that of the box.**
Under the hypotheses of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`,
let `e` and `o` be the entrance and exit points of `P (0, s, v₀)` for its box `j ≤ n`, with
`f e ≤ f p` and `f q ≤ f o`. If the broken trajectory recorded by `P (0, s, v₀)` passes through a
critical point `q'` of `f` with `f q' ∈ [f o, f e]`, then `q'` is the critical point
`D.c (j + 1)` of the box. Critical points of `f` through which it does not pass may have their
values in `[f o, f e]`. -/
theorem IsGluingTower.eq_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq (j : Fin (n + 1))
    (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2) {q' : M}
    (hq'c : q' ∈ criticalPoints 𝓘(ℝ, E) f)
    (hq' : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p))
      (f q') = q')
    (hfq' : f q' ∈ Icc (f ((P (0, s, v₀)).2.2 j).2) (f ((P (0, s, v₀)).2.2 j).1)) :
    q' = D.c (j + 1) := by
  set φ := negGradientFlow g hf
  have hq₀ : ((0 : Fin (n + 1) → ℝ), s, v₀) ∈
      (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ (S ×ˢ closedBall 0 (r n)) :=
    ⟨fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩, hs, hv₀r⟩
  -- Piece `j` of the chain at parameter `0` enters on the stable set of `D.c (j + 1)` and leaves
  -- on its unstable set.
  obtain ⟨hes, hos⟩ := (ht.isGluingChart.isParamChart.eq_zero_iff 0 hq₀.1 s hs v₀ hv₀r j).1 rfl
  have hce := Flow.le_of_mem_stableSet_of_antitone hes hf.continuous.continuousAt
    (antitone_negGradientFlow g hf _)
  have hoc := Flow.le_of_mem_unstableSet_of_antitone hos hf.continuous.continuousAt
    (antitone_negGradientFlow g hf _)
  have hcj := hcrit j (by omega)
  have hfix : ∀ t, φ t q' = q' := (forall_negGradientFlow_eq_self_iff g hf).2 hq'c
  have hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y) :=
    fun _ ↦ strictAnti_negGradientFlow g hf
  have hrec := (Flow.mem_brokenTrajectorySpace.1 hu).2
  have hdense' := subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
  -- The entrance and exit points lie on the orbits of the broken chain, so the broken trajectory
  -- passes through them.
  have hT := BoxChainData.followsFlow_of_mem_pieceChains
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf)
    (ht.isGluingChart.isParamChart.mem_paramChains _ hq₀)
  have hxorb : ∀ j' : Fin n, ((P (0, s, v₀)).2.2 j'.castSucc).2 ∈ φ.orbit (x j') := fun j' ↦ by
    obtain ⟨t', ht'⟩ := ht.exists_eq_negGradientFlow j'.isLt
    rw [hexit j', ht']
    exact Flow.isInvariant_orbit _ _ t' (Flow.mem_orbit_self _ _)
  have heorb : φ.brokenTrajectoryLevelPoint f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f ((P (0, s, v₀)).2.2 j).1) =
        ((P (0, s, v₀)).2.2 j).1 := by
    refine IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst hent₀
      hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu ?_ ⟨ho.trans (hoc.trans hce), he⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact Or.inl (hent₀ ▸ Flow.mem_orbit_self _ _)
    · refine Or.inr (Or.inl ⟨j', j'.isLt, ?_⟩)
      rw [hT.entrance_succ j']
      exact Flow.isInvariant_orbit _ _ _ (hxorb j')
  have hoorb : φ.brokenTrajectoryLevelPoint f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f ((P (0, s, v₀)).2.2 j).2) =
        ((P (0, s, v₀)).2.2 j).2 := by
    refine IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst hent₀
      hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu ?_ ⟨ho, (hoc.trans hce).trans he⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · exact Or.inr (Or.inl ⟨j', j'.isLt, hxorb j'⟩)
    · exact Or.inr (Or.inr (Or.inl (hlast ▸ Flow.mem_orbit_self _ _)))
  rcases lt_trichotomy (f q') (f (D.c (j + 1))) with hlt | heq | hgt
  · -- Below `D.c (j + 1)`, the exit point runs from `D.c (j + 1)` past the level of `q'`.
    rcases brokenTrajectoryLevelPoint_negGradientFlow_mem_criticalPoints_or g hf hdense hu
        (b := f ((P (0, s, v₀)).2.2 j).2) with ho' | ⟨q₁, -, q₂, -, hne, hm⟩
    · rw [hoorb] at ho'
      have := Flow.eq_of_mem_unstableSet ((forall_negGradientFlow_eq_self_iff g hf).2 ho') hos
      exact absurd (hfq'.1.trans_lt hlt) (by rw [this]; exact lt_irrefl _)
    · have hm' := hm.1
      rw [hoorb] at hm'
      obtain rfl : q₁ = D.c (j + 1) :=
        by_contra fun h ↦ disjoint_left.1 (Flow.disjoint_unstableSet h) hm'.1 hos
      have hlt' := Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet hstrict
        hf.continuous.continuousAt hf.continuous.continuousAt hne hm'
      exact absurd ⟨hlt'.1.trans_le hfq'.1, hlt⟩
        (Flow.apply_notMem_Ioo_of_brokenTrajectoryLevelPoint_eq hf.continuous hstrict hdense' hrec
          hfix hq' hne hm.1)
  · rw [← hq', heq]
    exact IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst hent₀
      hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu
      (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))) ⟨ho.trans hoc, hce.trans he⟩
  · -- Above `D.c (j + 1)`, the entrance point runs into `D.c (j + 1)` from above the level of
    -- `q'`.
    rcases brokenTrajectoryLevelPoint_negGradientFlow_mem_criticalPoints_or g hf hdense hu
        (b := f ((P (0, s, v₀)).2.2 j).1) with he' | ⟨q₁, -, q₂, -, hne, hm⟩
    · rw [heorb] at he'
      have := Flow.eq_of_mem_stableSet ((forall_negGradientFlow_eq_self_iff g hf).2 he') hes
      exact absurd (hgt.trans_le hfq'.2) (by rw [this]; exact lt_irrefl _)
    · have hm' := hm.1
      rw [heorb] at hm'
      obtain rfl : q₂ = D.c (j + 1) :=
        by_contra fun h ↦ disjoint_left.1 (Flow.disjoint_stableSet h) hm'.2 hes
      have hlt' := Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet hstrict
        hf.continuous.continuousAt hf.continuous.continuousAt hne hm'
      exact absurd ⟨hgt, hfq'.2.trans_lt hlt'.2⟩
        (Flow.apply_notMem_Ioo_of_brokenTrajectoryLevelPoint_eq hf.continuous hstrict hdense' hrec
          hfix hq' hne hm.1)

omit hisol in
/-- **Near the broken chain, a broken trajectory rests in a box exactly when it passes through its
critical point.** Under the hypotheses of
`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `f` have finitely
many critical points, and let `e` and `o` be the entrance and exit points of `P (0, s, v₀)` for
its box `j ≤ n`, with `f e ≤ f p`, `f q ≤ f o` and `f (D.c (j + 1))` strictly between `f o` and
`f e`. Then for every broken trajectory `u` from `p` to `q` near the one recorded by
`P (0, s, v₀)`, the transit time of `u` from the level of `e` to the level of `o` is `∞` exactly
when the point of `u` on the level of `D.c (j + 1)` is `D.c (j + 1)`. -/
theorem IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff
    (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite) (j : Fin (n + 1))
    (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2)
    (hc : f (D.c (j + 1)) ∈ Ioo (f ((P (0, s, v₀)).2.2 j).2) (f ((P (0, s, v₀)).2.2 j).1)) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1)
          (f ((P (0, s, v₀)).2.2 j).2) = ⊤ ↔
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (D.c (j + 1))) = D.c (j + 1)) :=
  eventually_brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff_of_finite g hf hfin hdense hu
    (IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst hent₀ hexit
      hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu
      (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))) ⟨ho.trans hc.1.le, hc.2.le.trans he⟩)
    (hcrit j (by omega)) ⟨ho.trans (hc.1.trans hc.2).le, he⟩
    ⟨ho, (hc.1.trans hc.2).le.trans he⟩ hc fun _ hq'c hq' hfq' ↦ congrArg f
      (IsGluingTower.eq_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst hent₀
        hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu j he ho hq'c hq' hfq')

omit hisol in
/-- **Near the broken chain, a broken trajectory through the critical point of a box runs into it
from the level of the entrance point.** Under the hypotheses of
`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `f` have finitely
many critical points, and let `e` and `o` be the entrance and exit points of `P (0, s, v₀)` for
its box `j ≤ n`, with `f e ≤ f p`, `f q ≤ f o` and `f (D.c (j + 1)) < f e`. Then for every broken
trajectory `u` from `p` to `q` near the one recorded by `P (0, s, v₀)` that passes through
`D.c (j + 1)`, the point of `u` on the level of `e` lies in the stable set of `D.c (j + 1)`. -/
theorem IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_mem_stableSet
    (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite) (j : Fin (n + 1))
    (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2)
    (hce : f (D.c (j + 1)) < f ((P (0, s, v₀)).2.2 j).1) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (D.c (j + 1))) = D.c (j + 1) →
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1) ∈
          (negGradientFlow g hf).stableSet (D.c (j + 1)) := by
  obtain ⟨-, hos⟩ := (ht.isGluingChart.isParamChart.eq_zero_iff 0
    (fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩) s hs v₀ hv₀r j).1 rfl
  have hoc := Flow.le_of_mem_unstableSet_of_antitone hos hf.continuous.continuousAt
    (antitone_negGradientFlow g hf _)
  refine eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet g hf hfin hdense hu
    (hcrit j (by omega)) ⟨ho.trans (hoc.trans hce.le), he⟩ hce fun q' hq'c hq' hfq' ↦ ?_
  have := IsGluingTower.eq_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst
    hent₀ hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu j he ho hq'c hq'
    ⟨hoc.trans hfq'.1.le, hfq'.2⟩
  rw [this] at hfq'
  exact lt_irrefl _ hfq'.1

omit hisol in
/-- **Near the broken chain, a broken trajectory through the critical point of a box runs out of it
to the level of the exit point.** Under the hypotheses of
`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `f` have finitely
many critical points, and let `e` and `o` be the entrance and exit points of `P (0, s, v₀)` for
its box `j ≤ n`, with `f e ≤ f p`, `f q ≤ f o` and `f o < f (D.c (j + 1))`. Then for every broken
trajectory `u` from `p` to `q` near the one recorded by `P (0, s, v₀)` that passes through
`D.c (j + 1)`, the point of `u` on the level of `o` lies in the unstable set of `D.c (j + 1)`. -/
theorem IsGluingTower.eventually_brokenTrajectoryLevelPoint_exit_mem_unstableSet
    (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite) (j : Fin (n + 1))
    (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2)
    (hoc : f ((P (0, s, v₀)).2.2 j).2 < f (D.c (j + 1))) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (D.c (j + 1))) = D.c (j + 1) →
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).2) ∈
          (negGradientFlow g hf).unstableSet (D.c (j + 1)) := by
  obtain ⟨hes, -⟩ := (ht.isGluingChart.isParamChart.eq_zero_iff 0
    (fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩) s hs v₀ hv₀r j).1 rfl
  have hce := Flow.le_of_mem_stableSet_of_antitone hes hf.continuous.continuousAt
    (antitone_negGradientFlow g hf _)
  refine eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet g hf hfin hdense hu
    (hcrit j (by omega)) ⟨ho, (hoc.le.trans hce).trans he⟩ hoc fun q' hq'c hq' hfq' ↦ ?_
  have := IsGluingTower.eq_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst
    hent₀ hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu j he ho hq'c hq'
    ⟨hfq'.1, hfq'.2.le.trans hce⟩
  rw [this] at hfq'
  exact lt_irrefl _ hfq'.2

/-- **Near the broken chain, the transit time from one box to the next is finite.** Under the
hypotheses of `BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`,
let `o` be the exit point of `P (0, s, v₀)` from its box `j < n`, with `f o ≤ f p`, let the flow
carry `o` in a time `τ` to the entrance point `e` of `P (0, s, v₀)` into box `j + 1`, and let
`f q ≤ f e < f o`. Then for every broken trajectory `u` from `p` to `q` near the one recorded by
`P (0, s, v₀)`, the transit time of `u` from the level of `o` to the level of `e` is finite. The
flow then carries the point of `u` on the level of `o` in that time to its point on the level of
`e`, by `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime`. -/
theorem IsGluingTower.eventually_brokenTrajectoryTransitTime_exit_entrance_ne_top (j : Fin n)
    {τ : ℝ} (hτe : negGradientFlow g hf τ ((P (0, s, v₀)).2.2 j.castSucc).2 =
      ((P (0, s, v₀)).2.2 j.succ).1)
    (ho : f ((P (0, s, v₀)).2.2 j.castSucc).2 ≤ f p) (he : f q ≤ f ((P (0, s, v₀)).2.2 j.succ).1)
    (heo : f ((P (0, s, v₀)).2.2 j.succ).1 < f ((P (0, s, v₀)).2.2 j.castSucc).2) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j.castSucc).2)
          (f ((P (0, s, v₀)).2.2 j.succ).1) ≠ ⊤ := by
  -- The flow lowers `f`, so it takes the time `τ ≥ 0` from `o` down to `e`.
  have hτ : 0 ≤ τ := not_lt.1 fun hneg ↦ heo.not_ge (by
    have h : f (negGradientFlow g hf 0 ((P (0, s, v₀)).2.2 j.castSucc).2) ≤
        f (negGradientFlow g hf τ ((P (0, s, v₀)).2.2 j.castSucc).2) :=
      antitone_negGradientFlow g hf _ hneg.le
    rwa [hτe, Flow.map_zero_apply] at h)
  have ha : f ((P (0, s, v₀)).2.2 j.castSucc).2 ∈ Icc (f q) (f p) := ⟨he.trans heo.le, ho⟩
  have h := continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense ha heo _ hu
  rw [ContinuousWithinAt,
    IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_exit_entrance_eq_ofReal D ht hs hv₀r
      hfst hent₀ hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu j hτ hτe ha] at h
  exact h.eventually_ne ENNReal.ofReal_ne_top

/-- **Near the broken chain, the transit time from one box to the next tends to that of the
chain.** Under the hypotheses of
`BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`, let `o` be the
exit point of `P (0, s, v₀)` from its box `j < n`, with `f o ≤ f p`, let the flow carry `o` in
the time `τ` to the entrance point `e` of `P (0, s, v₀)` into box `j + 1`, and let
`f q ≤ f e < f o`. Then the real value of the transit time of a broken trajectory `u` from `p` to
`q` from the level of `o` to the level of `e` tends to `τ` as `u` tends to the broken trajectory
recorded by `P (0, s, v₀)`. -/
theorem IsGluingTower.tendsto_toReal_brokenTrajectoryTransitTime_exit_entrance (j : Fin n)
    {τ : ℝ} (hτe : negGradientFlow g hf τ ((P (0, s, v₀)).2.2 j.castSucc).2 =
      ((P (0, s, v₀)).2.2 j.succ).1)
    (ho : f ((P (0, s, v₀)).2.2 j.castSucc).2 ≤ f p) (he : f q ≤ f ((P (0, s, v₀)).2.2 j.succ).1)
    (heo : f ((P (0, s, v₀)).2.2 j.succ).1 < f ((P (0, s, v₀)).2.2 j.castSucc).2) :
    Tendsto (fun u ↦ ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
        ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j.castSucc).2)
        (f ((P (0, s, v₀)).2.2 j.succ).1)).toReal)
      (𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (𝓝 τ) := by
  -- The flow lowers `f`, so it takes the time `τ ≥ 0` from `o` down to `e`.
  have hτ : 0 ≤ τ := not_lt.1 fun hneg ↦ heo.not_ge (by
    have h : f (negGradientFlow g hf 0 ((P (0, s, v₀)).2.2 j.castSucc).2) ≤
        f (negGradientFlow g hf τ ((P (0, s, v₀)).2.2 j.castSucc).2) :=
      antitone_negGradientFlow g hf _ hneg.le
    rwa [hτe, Flow.map_zero_apply] at h)
  have ha : f ((P (0, s, v₀)).2.2 j.castSucc).2 ∈ Icc (f q) (f p) := ⟨he.trans heo.le, ho⟩
  have h := continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense ha heo _ hu
  rw [ContinuousWithinAt,
    IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_exit_entrance_eq_ofReal D ht hs hv₀r
      hfst hent₀ hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu j hτ hτe ha] at h
  have hlim := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  rw [ENNReal.toReal_ofReal hτ] at hlim
  exact hlim

end BoxChainData

end SymplecticGeometry

end
