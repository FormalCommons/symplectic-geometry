/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic
import TauCeti.Dynamics.Flow.Lyapunov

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
* in box `j`, when the critical points of `f` are isolated, the factor `e^{-T}` of the transit
  time `T` of `u` from the level of the entrance point to that of the exit point tends to `0`;
  when moreover `f (D.c (j + 1))` lies strictly between these levels, near `u₀` the transit time
  is `∞` exactly when `u` passes through `D.c (j + 1)`, and then `u` runs into `D.c (j + 1)` from
  the level of the entrance point and out of it to the level of the exit point;
* along an orbit of the broken chain, when the critical points of `f` are isolated, near `u₀` the
  transit time of `u` between the levels of two points `z` and `φ τ z` of the orbit is finite, so
  the points of `u` on these levels lie on one orbit, and they do so too when `φ τ z` lies above
  `z`, provided both levels lie in `[f q, f p]`;
* from the exit point of box `j` to the entrance point of box `j + 1`, when the critical points of
  `f` are isolated, near `u₀` the transit time of `u` is finite, and its real value tends to the
  time `τ` that the flow takes from the exit point of the broken chain to its next entrance point.

When the transit time between two levels is finite, the flow carries the point of `u` on the
first level in that time to its point on the second, for every `u`
(`SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime`).

These are the facts on `u₀` of `Morse/Gradient/ParamChainLevelPoints.lean`, carried to nearby
broken trajectories by the continuity of the points on levels and of transit times, and by the
fact that nearby broken trajectories break only at critical points of `u₀`
(`Morse/Gradient/BrokenTrajectory/Level.lean`); in a box, the only such critical point between
the levels of the entrance and exit points is that of the box
(`BoxChainData.IsGluingTower.eq_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq`, in
`Morse/Gradient/ParamChainLevelPoints.lean`).
No hypothesis is made on where the values of the critical points of `f` through which `u₀` does
not pass lie relative to the levels of the boxes.

## Main results

* `BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`: the points
  of nearby broken trajectories on the level of a point `z` of the broken chain tend to `z`.
* `BoxChainData.IsGluingTower.tendsto_exp_neg_brokenTrajectoryTransitTime_entrance_exit`: in a box,
  `e^{-T}` tends to `0`.
* `BoxChainData.IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff`:
  near `u₀`, the transit time through a box is `∞` exactly when the broken trajectory passes
  through the critical point of the box.
* `BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_mem_stableSet`,
  `BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_exit_mem_unstableSet`: near
  `u₀`, a broken trajectory through the critical point of a box runs into it from the level of the
  entrance point and out of it to the level of the exit point.
* `BoxChainData.IsGluingTower.eventually_brokenTrajectoryTransitTime_ne_top`,
  `BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit`: for a point
  `z` of the orbits of the broken chain and a time `τ` with `f (φ τ z) < f z`, near `u₀` the transit
  time of `u` from the level of `z` to that of `φ τ z` is finite, and the points of `u` on these
  two levels lie on one orbit.
* `BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit_of_mem_Icc`:
  the same conclusion on the orbits, for any time `τ` with `f z` and `f (φ τ z)` in `[f q, f p]`;
  `BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_succ_mem_orbit`: in
  particular, near `u₀`, the exit of one box and the entrance into the next lie on one orbit of `u`.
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
  {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
  (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
include hb hisol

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
  have h := continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol hb.dense (f z)
    _ hb.mem_brokenTrajectorySpace
  rwa [ContinuousWithinAt,
    IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb hz hfz] at h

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
  have h := continuousOn_exp_neg_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hb.dense
    ⟨ho.trans hoe.le, he⟩ hoe _ hb.mem_brokenTrajectorySpace
  rwa [ContinuousWithinAt,
    IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_entrance_exit_eq_top hb j he ho,
    EReal.coe_ennreal_top, EReal.neg_top, EReal.exp_bot] at h

/-- **Near the broken chain, a broken trajectory rests in a box exactly when it passes through its
critical point.** Under the hypotheses of
`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let the critical points
of `f` be isolated, and let `e` and `o` be the entrance and exit points of `P (0, s, v₀)` for
its box `j ≤ n`, with `f e ≤ f p`, `f q ≤ f o` and `f (D.c (j + 1))` strictly between `f o` and
`f e`. Then for every broken trajectory `u` from `p` to `q` near the one recorded by
`P (0, s, v₀)`, the transit time of `u` from the level of `e` to the level of `o` is `∞` exactly
when the point of `u` on the level of `D.c (j + 1)` is `D.c (j + 1)`. -/
theorem IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff
    (j : Fin (n + 1))
    (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2)
    (hc : f (D.c (j + 1)) ∈ Ioo (f ((P (0, s, v₀)).2.2 j).2) (f ((P (0, s, v₀)).2.2 j).1)) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1)
          (f ((P (0, s, v₀)).2.2 j).2) = ⊤ ↔
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (D.c (j + 1))) = D.c (j + 1)) :=
  eventually_brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff g hf hisol hb.dense
    hb.mem_brokenTrajectorySpace
    (IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb
      (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))) ⟨ho.trans hc.1.le, hc.2.le.trans he⟩)
    (hb.c_mem_criticalPoints j (by omega)) ⟨ho.trans (hc.1.trans hc.2).le, he⟩
    ⟨ho, (hc.1.trans hc.2).le.trans he⟩ hc fun _ hq'c hq' hfq' ↦ congrArg f
      (IsGluingTower.eq_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq hb j he ho hq'c hq'
        hfq')

/-- **Near the broken chain, a broken trajectory through the critical point of a box runs into it
from the level of the entrance point.** Under the hypotheses of
`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let the critical points
of `f` be isolated, and let `e` be the entrance point of `P (0, s, v₀)` into its box `j ≤ n`, with
`f e ≤ f p` and `f (D.c (j + 1)) < f e`. Then for every broken trajectory `u` from `p` to `q` near
the one recorded by `P (0, s, v₀)` that passes through `D.c (j + 1)`, the point of `u` on the level
of `e` lies in the stable set of `D.c (j + 1)`. -/
theorem IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_mem_stableSet
    (j : Fin (n + 1)) (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p)
    (hce : f (D.c (j + 1)) < f ((P (0, s, v₀)).2.2 j).1) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (D.c (j + 1))) = D.c (j + 1) →
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1) ∈
          (negGradientFlow g hf).stableSet (D.c (j + 1)) := by
  refine eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet g hf hisol hb.dense
    hb.mem_brokenTrajectorySpace
    (hb.c_mem_criticalPoints j (by omega)) ⟨hb.le_entrance j, he⟩ hce
    fun q' hq'c hq' hfq' ↦ ?_
  -- A critical point that the record passes through, above `D.c (j + 1)` and not above the
  -- entrance point, lies below `p`; so it is the critical point of an earlier box, whose level
  -- lies above the entrance point.
  have hq'p : f q' < f p := by
    by_cases hj : j ≠ 0 ∨ p ≠ D.c 1
    · exact hfq'.2.trans_lt (hb.entrance_lt j hj)
    · obtain ⟨rfl, rfl⟩ : j = 0 ∧ p = D.c 1 := by tauto
      exact absurd (hfq'.1.trans_le (hfq'.2.trans he)) (lt_irrefl _)
  obtain ⟨k, hk, rfl⟩ :=
    IsGluingTower.exists_eq_c_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq hb hq'c
      ⟨(hb.le_c j).trans_lt hfq'.1, hq'p⟩ hq'
  have hkj : (⟨k, by omega⟩ : Fin (n + 1)) < j := hb.strictAnti_c.lt_iff_gt.1 hfq'.1
  exact (hb.entrance_lt_c_of_lt (Fin.lt_def.1 hkj)).not_ge hfq'.2

/-- **Near the broken chain, a broken trajectory through the critical point of a box runs out of it
to the level of the exit point.** Under the hypotheses of
`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let the critical points
of `f` be isolated, and let `o` be the exit point of `P (0, s, v₀)` from its box `j ≤ n`, with
`f q ≤ f o` and `f o < f (D.c (j + 1))`. Then for every broken trajectory `u` from `p` to `q` near
the one recorded by `P (0, s, v₀)` that passes through `D.c (j + 1)`, the point of `u` on the level
of `o` lies in the unstable set of `D.c (j + 1)`. -/
theorem IsGluingTower.eventually_brokenTrajectoryLevelPoint_exit_mem_unstableSet
    (j : Fin (n + 1)) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2)
    (hoc : f ((P (0, s, v₀)).2.2 j).2 < f (D.c (j + 1))) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (D.c (j + 1))) = D.c (j + 1) →
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).2) ∈
          (negGradientFlow g hf).unstableSet (D.c (j + 1)) := by
  refine eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet g hf hisol hb.dense
    hb.mem_brokenTrajectorySpace
    (hb.c_mem_criticalPoints j (by omega)) ⟨ho, hoc.le.trans (hb.c_le j)⟩ hoc
    fun q' hq'c hq' hfq' ↦ ?_
  -- A critical point that the record passes through, below `D.c (j + 1)` and not below the
  -- exit point, lies above `q`; so it is the critical point of a later box, whose level lies
  -- below the exit point.
  have hqq' : f q < f q' := by
    by_cases hj : (j : ℕ) < n ∨ q ≠ D.c (n + 1)
    · exact (hb.exit_mem_Ioo j hj).1.trans_le hfq'.1
    · obtain ⟨hjn, hq⟩ := not_or.1 hj
      obtain rfl := not_ne_iff.1 hq
      obtain rfl : j = Fin.last n :=
        Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      exact absurd (hfq'.2.trans_le (ho.trans hfq'.1)) (lt_irrefl _)
  obtain ⟨k, hk, rfl⟩ :=
    IsGluingTower.exists_eq_c_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq hb hq'c
      ⟨hqq', hfq'.2.trans_le (hb.c_le j)⟩ hq'
  have hjk : j < (⟨k, by omega⟩ : Fin (n + 1)) := hb.strictAnti_c.lt_iff_gt.1 hfq'.2
  exact (hb.c_lt_exit_of_lt (Fin.lt_def.1 hjk) hk).not_ge hfq'.1

/-- **Near the broken chain, the transit time along its orbits is finite.** Under the hypotheses
of `BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`, let `z` be a
point of the orbits of the broken chain, or a critical point of its boxes, with
`f z ∈ [f q, f p]`, and let `τ` be a time with `f (φ τ z) < f z`, where `φ` is the negative
gradient flow. Then for every broken trajectory `u` from `p` to `q` near the one recorded by
`P (0, s, v₀)`, the transit time of `u` from the level of `z` to the level of `φ τ z` is
finite. -/
theorem IsGluingTower.eventually_brokenTrajectoryTransitTime_ne_top {z : M}
    (hz : z ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, z ∈ (negGradientFlow g hf).orbit (x j)) ∨
      z ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨ ∃ j ≤ n, D.c (j + 1) = z)
    (hfz : f z ∈ Icc (f q) (f p)) {τ : ℝ} (hlt : f (negGradientFlow g hf τ z) < f z) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f z) (f (negGradientFlow g hf τ z)) ≠
        ⊤ := by
  have h := continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hb.dense hfz hlt
    _ hb.mem_brokenTrajectorySpace
  rw [ContinuousWithinAt,
    IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_eq_ofReal hb hz hfz hlt] at h
  exact h.eventually_ne ENNReal.ofReal_ne_top

/-- **Near the broken chain, points on one of its orbits stay on one orbit.** Under the
hypotheses of `BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`,
let `z` be a point of the orbits of the broken chain, or a critical point of its boxes, with
`f z ∈ [f q, f p]`, and let `τ` be a time with `f (φ τ z) < f z`, where `φ` is the negative
gradient flow. Then for every broken trajectory `u` from `p` to `q` near the one recorded by
`P (0, s, v₀)`, the point of `u` on the level of `φ τ z` lies on the orbit of its point on the
level of `z`. -/
theorem IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit {z : M}
    (hz : z ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, z ∈ (negGradientFlow g hf).orbit (x j)) ∨
      z ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨ ∃ j ≤ n, D.c (j + 1) = z)
    (hfz : f z ∈ Icc (f q) (f p)) {τ : ℝ} (hlt : f (negGradientFlow g hf τ z) < f z) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (negGradientFlow g hf τ z)) ∈
        (negGradientFlow g hf).orbit ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f z)) := by
  filter_upwards [IsGluingTower.eventually_brokenTrajectoryTransitTime_ne_top hb hisol hz hfz hlt,
    self_mem_nhdsWithin] with u hT hu
  rw [brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime g hf hb.dense hu hfz hlt.le
    hT]
  exact (Flow.mem_orbit_iff _).2 ⟨_, rfl⟩

/-- **Near the broken chain, two points of one of its orbits stay on one orbit.** Under the
hypotheses of `BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`,
let `z` be a point of the orbits of the broken chain, or a critical point of its boxes, and let
`τ` be a time, with `f z` and `f (φ τ z)` in `[f q, f p]`, where `φ` is the negative gradient
flow. Then for every broken trajectory `u` from `p` to `q` near the one recorded by
`P (0, s, v₀)`, the point of `u` on the level of `φ τ z` lies on the orbit of its point on the
level of `z`. Unlike
`BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit`,
the level of `φ τ z` may lie above that of `z`. -/
theorem IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit_of_mem_Icc {z : M}
    (hz : z ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, z ∈ (negGradientFlow g hf).orbit (x j)) ∨
      z ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨ ∃ j ≤ n, D.c (j + 1) = z)
    (hfz : f z ∈ Icc (f q) (f p)) {τ : ℝ} (hfτ : f (negGradientFlow g hf τ z) ∈ Icc (f q) (f p)) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (negGradientFlow g hf τ z)) ∈
        (negGradientFlow g hf).orbit ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f z)) := by
  rcases lt_trichotomy (f (negGradientFlow g hf τ z)) (f z) with hlt | heq | hgt
  · exact IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit hb hisol hz hfz hlt
  · rw [heq]
    exact Eventually.of_forall fun _ ↦ Flow.mem_orbit_self _ _
  · -- Flow back from `φ τ z`, which lies on the same orbit of the broken chain as `z`.
    have hz' : negGradientFlow g hf τ z ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
        (∃ j < n, negGradientFlow g hf τ z ∈ (negGradientFlow g hf).orbit (x j)) ∨
        negGradientFlow g hf τ z ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨
        ∃ j ≤ n, D.c (j + 1) = negGradientFlow g hf τ z := by
      rcases hz with hz | ⟨j, hj, hz⟩ | hz | ⟨j, hj, rfl⟩
      · exact Or.inl (Flow.mem_orbit_of_mem_orbit _ _ hz)
      · exact Or.inr (Or.inl ⟨j, hj, Flow.mem_orbit_of_mem_orbit _ _ hz⟩)
      · exact Or.inr (Or.inr (Or.inl (Flow.mem_orbit_of_mem_orbit _ _ hz)))
      · rw [(forall_negGradientFlow_eq_self_iff g hf).2 (hb.c_mem_criticalPoints j hj) τ] at hgt
        exact absurd hgt (lt_irrefl _)
    have h := IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit hb hisol hz' hfτ
      (τ := -τ) (by rwa [Flow.map_neg_apply_map])
    rw [Flow.map_neg_apply_map] at h
    filter_upwards [h] with u hu
    exact (Flow.mem_orbit_symm _).1 hu

/-- **Near the broken chain, the exit of one box and the entrance into the next stay on one
orbit.** Under the hypotheses of
`BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`, for each box
`j < n`, every broken trajectory `u` from `p` to `q` near the one recorded by `P (0, s, v₀)` has
its point on the level of the entrance point of `P (0, s, v₀)` into box `j + 1` on the orbit of
its point on the level of the exit point of `P (0, s, v₀)` from box `j`. -/
theorem IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_succ_mem_orbit (j : Fin n) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j.succ).1) ∈
        (negGradientFlow g hf).orbit ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j.castSucc).2)) := by
  have hτ := hb.followsFlow.entrance_succ j
  have heI : f ((P (0, s, v₀)).2.2 j.succ).1 ∈ Icc (f q) (f p) :=
    ⟨hb.le_entrance j.succ, (hb.entrance_succ_mem_Ioo j).2.le.trans (hb.c_le j.castSucc)⟩
  rw [hτ] at heI ⊢
  exact IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit_of_mem_Icc hb hisol
    (Or.inr (Or.inl ⟨j, j.isLt, hb.exit_castSucc_mem_orbit j⟩))
    ⟨hb.le_exit_castSucc j, (hb.exit_castSucc_mem_Ioo j).2.le.trans (hb.c_le j.castSucc)⟩ heI

/-- **Near the broken chain, the transit time from one box to the next is finite.** Under the
hypotheses of `BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`,
let `o` be the exit point of `P (0, s, v₀)` from its box `j < n`, with `f o ≤ f p`, let the flow
carry `o` in a time `τ` to the entrance point `e` of `P (0, s, v₀)` into box `j + 1`, and let
`f e < f o`. Then for every broken trajectory `u` from `p` to `q` near the one recorded by
`P (0, s, v₀)`, the transit time of `u` from the level of `o` to the level of `e` is finite. The
flow then carries the point of `u` on the level of `o` in that time to its point on the level of
`e`, by `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime`. -/
theorem IsGluingTower.eventually_brokenTrajectoryTransitTime_exit_entrance_ne_top (j : Fin n)
    {τ : ℝ} (hτe : negGradientFlow g hf τ ((P (0, s, v₀)).2.2 j.castSucc).2 =
      ((P (0, s, v₀)).2.2 j.succ).1)
    (ho : f ((P (0, s, v₀)).2.2 j.castSucc).2 ≤ f p)
    (heo : f ((P (0, s, v₀)).2.2 j.succ).1 < f ((P (0, s, v₀)).2.2 j.castSucc).2) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j.castSucc).2)
          (f ((P (0, s, v₀)).2.2 j.succ).1) ≠ ⊤ := by
  rw [← hτe] at heo ⊢
  exact IsGluingTower.eventually_brokenTrajectoryTransitTime_ne_top hb hisol
    (Or.inr (Or.inl ⟨j, j.isLt, hb.exit_castSucc_mem_orbit j⟩)) ⟨hb.le_exit_castSucc j, ho⟩ heo

/-- **Near the broken chain, the transit time from one box to the next tends to that of the
chain.** Under the hypotheses of
`BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`, let `o` be the
exit point of `P (0, s, v₀)` from its box `j < n`, with `f o ≤ f p`, let the flow carry `o` in
the time `τ` to the entrance point `e` of `P (0, s, v₀)` into box `j + 1`, and let
`f e < f o`. Then the real value of the transit time of a broken trajectory `u` from `p` to
`q` from the level of `o` to the level of `e` tends to `τ` as `u` tends to the broken trajectory
recorded by `P (0, s, v₀)`. -/
theorem IsGluingTower.tendsto_toReal_brokenTrajectoryTransitTime_exit_entrance (j : Fin n)
    {τ : ℝ} (hτe : negGradientFlow g hf τ ((P (0, s, v₀)).2.2 j.castSucc).2 =
      ((P (0, s, v₀)).2.2 j.succ).1)
    (ho : f ((P (0, s, v₀)).2.2 j.castSucc).2 ≤ f p)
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
  have ha : f ((P (0, s, v₀)).2.2 j.castSucc).2 ∈ Icc (f q) (f p) := ⟨hb.le_exit_castSucc j, ho⟩
  rw [← hτe] at heo ⊢
  have h := continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hb.dense ha heo
    _ hb.mem_brokenTrajectorySpace
  rw [ContinuousWithinAt, IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_eq_ofReal hb
    (Or.inr (Or.inl ⟨j, j.isLt, hb.exit_castSucc_mem_orbit j⟩)) ha heo] at h
  have hlim := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  rw [ENNReal.toReal_ofReal hτ] at hlim
  exact hlim

end BoxChainData

end SymplecticGeometry

end
