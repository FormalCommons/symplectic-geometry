/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Transit
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Dynamics.Flow.SuperlevelExit
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Topology.Closure

/-!
# The gluing through several boxes: the broken trajectory recorded by the broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), and `P (0, s, v₀)` the chain broken along that
trajectory. Its points on levels `lv` dense between the levels of two points `p` and `q`
(`SymplecticGeometry.BoxChainData.chainLevelPoints`) record, when they lie in the space of broken
trajectories from `p` to `q`, a broken trajectory. This file shows that the point of that broken
trajectory on the level of each point of the orbits of the broken chain, and of each critical
point `D.c (j + 1)` of its boxes, is that point, as long as the level lies between `f q` and
`f p`.

The general fact behind it is `Flow.brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit`: a record
of a broken trajectory that agrees with a chain of orbits on the recorded levels passes through
every point of these orbits and through the rest points between them. Here the record agrees with
the orbits of the broken chain by
`SymplecticGeometry.BoxChainData.IsGluingTower.chainLevelPoints_eq_of_mem_orbit`, since no
recorded level is a critical value.

From this follow the transit times of the recorded broken trajectory
(`Flow.brokenTrajectoryTransitTime`) between the levels of the entrance and exit points of the
broken chain: through a box it is `∞`, since the broken trajectory rests at the critical point of
the box on a level in between (`Flow.brokenTrajectoryTransitTime_eq_top_iff`), and from the
exit point of one box to the entrance point of the next it is the time that the flow takes from
one to the other (`Flow.exitTime_preimage_Ici_apply_flow`).

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`:
  the point on the level of `z` of the broken trajectory recorded by the broken chain is `z`, for
  every point `z` of the orbits of the broken chain or critical point of its boxes with
  `f z ∈ [f q, f p]`.
* `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_entrance_eq`,
  `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq`: in particular
  its points on the levels of the entrance and exit points of the boxes are these points.
* `BoxChainData.IsGluingTower.eq_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq`: in a box,
  between the levels of the entrance and exit points, it passes through no critical point other
  than that of the box.
* `BoxChainData.IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_entrance_exit_eq_top`:
  its transit time from the level of the entrance point of a box to that of the exit point is `∞`.
* `BoxChainData.IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_exit_entrance_eq_ofReal`:
  its transit time from the level of the exit point of box `j` to that of the entrance point of
  box `j + 1` is the time `τ ≥ 0` in which the flow carries the one to the other.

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

/-- **The broken chain records a broken trajectory through its orbits.** Let `P` be the chart
through `n + 1` boxes of the induction along the points `x j` (`BoxChainData.IsGluingTower`), and
`P (0, s, v₀)` the chain broken along the trajectory, under the hypotheses of
`BoxChainData.IsGluingTower.chainLevelPoints_eq_of_mem_orbit`, with the points `D.c (j + 1)`
critical. Let `p` be `D.c 1` or a point that `(D.B 0).read (y₀, 0)` comes from, `q` be
`D.c (n + 1)` or a point that `(D.B n).read (0, v₀)` runs into, the levels `lv` be dense between
`f q` and `f p`, none of them a critical value of `f` there, and let the points of
`P (0, s, v₀)` on these levels lie in the space of broken trajectories from `p` to `q`. Then the
point of the broken trajectory that they record on the level of `z` is `z`, for every `z` with
`f z ∈ [f q, f p]` on the orbit of `(D.B 0).read (y₀, 0)`, on the orbit of one of the points
`x j`, `j < n`, or on the orbit of `(D.B n).read (0, v₀)`, and for every critical point
`z = D.c (j + 1)`, `j ≤ n`, with `f z ∈ [f q, f p]`. -/
theorem IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq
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
      (negGradientFlow g hf).brokenTrajectorySpace f lv p q) {z : M}
    (hz : z ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, z ∈ (negGradientFlow g hf).orbit (x j)) ∨
      z ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨ ∃ j ≤ n, D.c (j + 1) = z)
    (hfz : f z ∈ Icc (f q) (f p)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f z) = z := by
  refine Flow.brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hu).2
    (value_lt_of_mem_brokenTrajectorySpace_negGradientFlow g hf hu)
    (q := fun l : Fin (n + 1) ↦ D.c (l + 1)) (x := fun j : Fin n ↦ x j)
    (fun j ↦ by simpa using hcc j j.isLt) (by simpa using hy₀)
    (fun j ↦ by simpa using And.intro (hx j j.isLt) (Flow.mem_stableSet.2 (hx' j j.isLt)))
    (by simpa using hv₀) (by simpa using hp) (by simpa using hq) (fun i y hy hfy ↦ ?_) ?_ hfz
  · refine IsGluingTower.chainLevelPoints_eq_of_mem_orbit D ht hs hv₀r hfst hent₀ hexit hlast hy₀ hx
      hx' hcc hv₀ (fun j hj e ↦ hlv i _ (hcrit j hj) e.symm) ?_ hfy
    rcases hy with hy | ⟨j, hy⟩ | hy
    exacts [Or.inl hy, Or.inr (Or.inl ⟨j, j.isLt, hy⟩), Or.inr (Or.inr hy)]
  · rcases hz with hz | ⟨j, hj, hz⟩ | hz | ⟨j, hj, rfl⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl ⟨⟨j, hj⟩, hz⟩)
    · exact Or.inr (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨j, by omega⟩, rfl⟩))

/-- **The broken chain records a broken trajectory through its entrance points.** Under the
hypotheses of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `e`
be the entrance point of `P (0, s, v₀)` into its box `j ≤ n`, with `f e ∈ [f q, f p]`. Then the
point on the level of `e` of the broken trajectory recorded by `P (0, s, v₀)` is `e`. -/
theorem IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_entrance_eq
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
      (negGradientFlow g hf).brokenTrajectorySpace f lv p q) (j : Fin (n + 1))
    (he : f ((P (0, s, v₀)).2.2 j).1 ∈ Icc (f q) (f p)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f ((P (0, s, v₀)).2.2 j).1) =
        ((P (0, s, v₀)).2.2 j).1 := by
  refine IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst hent₀
    hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu ?_ he
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact Or.inl (hent₀ ▸ Flow.mem_orbit_self _ _)
  -- The chain follows the flow from the exit point of box `j'` to the entrance point of the next.
  refine Or.inr (Or.inl ⟨j', j'.isLt, ?_⟩)
  have hq₀ : ((0 : Fin (n + 1) → ℝ), s, v₀) ∈
      (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ (S ×ˢ closedBall 0 (r n)) :=
    ⟨fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩, hs, hv₀r⟩
  rw [(BoxChainData.followsFlow_of_mem_pieceChains
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf)
    (ht.isGluingChart.isParamChart.mem_paramChains _ hq₀)).entrance_succ j', hexit j']
  exact Flow.isInvariant_orbit _ _ _ (ht.mem_orbit j'.isLt)

/-- **The broken chain records a broken trajectory through its exit points.** Under the
hypotheses of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `o`
be the exit point of `P (0, s, v₀)` from its box `j ≤ n`, with `f o ∈ [f q, f p]`. Then the point
on the level of `o` of the broken trajectory recorded by `P (0, s, v₀)` is `o`. -/
theorem IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq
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
      (negGradientFlow g hf).brokenTrajectorySpace f lv p q) (j : Fin (n + 1))
    (ho : f ((P (0, s, v₀)).2.2 j).2 ∈ Icc (f q) (f p)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f ((P (0, s, v₀)).2.2 j).2) =
        ((P (0, s, v₀)).2.2 j).2 := by
  refine IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst hent₀
    hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu ?_ ho
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · exact Or.inr (Or.inl ⟨j', j'.isLt, hexit j' ▸ ht.mem_orbit j'.isLt⟩)
  · exact Or.inr (Or.inr (Or.inl (hlast ▸ Flow.mem_orbit_self _ _)))

/-- **The broken chain records a broken trajectory that rests in each box.** Under the hypotheses
of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `e` and `o`
be the entrance and exit points of `P (0, s, v₀)` for its box `j ≤ n`, with `f e ≤ f p` and
`f q ≤ f o` (the other two bounds follow, since `f o ≤ f e`). Then the transit time of the
broken trajectory recorded by `P (0, s, v₀)` from the level of `e` to the level of `o` is `∞`: on
the level of `D.c (j + 1)`, which lies between them, that broken trajectory is at the critical
point `D.c (j + 1)`. This includes the case `f e = f o`. -/
theorem IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_entrance_exit_eq_top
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
      (negGradientFlow g hf).brokenTrajectorySpace f lv p q) (j : Fin (n + 1))
    (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f ((P (0, s, v₀)).2.2 j).1)
      (f ((P (0, s, v₀)).2.2 j).2) = ⊤ := by
  set φ := negGradientFlow g hf
  -- Piece `j` of the chain at parameter `0` enters on the stable set of `D.c (j + 1)` and leaves
  -- on its unstable set.
  obtain ⟨hes, hos⟩ := (ht.isGluingChart.isParamChart.eq_zero_iff 0
    (fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩) s hs v₀ hv₀r j).1 rfl
  have hce := Flow.le_of_mem_stableSet_of_antitone hes hf.continuous.continuousAt
    (antitone_negGradientFlow g hf _)
  have hoc := Flow.le_of_mem_unstableSet_of_antitone hos hf.continuous.continuousAt
    (antitone_negGradientFlow g hf _)
  refine (Flow.brokenTrajectoryTransitTime_eq_top_iff hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hu).2 ⟨ho.trans (hoc.trans hce), he⟩
    (hoc.trans hce)).2 ⟨f (D.c (j + 1)), ⟨hoc, hce⟩, ?_⟩
  rw [IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst hent₀ hexit
    hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
    ⟨ho.trans hoc, hce.trans he⟩]
  exact (forall_negGradientFlow_eq_self_iff g hf).2 (hcrit j (by omega))

/-- **In a box, the broken chain passes through no critical point other than that of the box.**
Under the hypotheses of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`,
let `e` and `o` be the entrance and exit points of `P (0, s, v₀)` for its box `j ≤ n`, with
`f e ≤ f p` and `f q ≤ f o`. If the broken trajectory recorded by `P (0, s, v₀)` passes through a
critical point `q'` of `f` with `f q' ∈ [f o, f e]`, then `q'` is the critical point
`D.c (j + 1)` of the box. Critical points of `f` through which it does not pass may have their
values in `[f o, f e]`. -/
theorem IsGluingTower.eq_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq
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
      (negGradientFlow g hf).brokenTrajectorySpace f lv p q) (j : Fin (n + 1))
    (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2) {q' : M}
    (hq'c : q' ∈ criticalPoints 𝓘(ℝ, E) f)
    (hq' : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p))
      (f q') = q')
    (hfq' : f q' ∈ Icc (f ((P (0, s, v₀)).2.2 j).2) (f ((P (0, s, v₀)).2.2 j).1)) :
    q' = D.c (j + 1) := by
  set φ := negGradientFlow g hf
  -- Piece `j` of the chain at parameter `0` enters on the stable set of `D.c (j + 1)` and leaves
  -- on its unstable set.
  obtain ⟨hes, hos⟩ := (ht.isGluingChart.isParamChart.eq_zero_iff 0
    (fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩) s hs v₀ hv₀r j).1 rfl
  have hce := Flow.le_of_mem_stableSet_of_antitone hes hf.continuous.continuousAt
    (antitone_negGradientFlow g hf _)
  have hoc := Flow.le_of_mem_unstableSet_of_antitone hos hf.continuous.continuousAt
    (antitone_negGradientFlow g hf _)
  have hfix : ∀ t, φ t q' = q' := (forall_negGradientFlow_eq_self_iff g hf).2 hq'c
  have hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y) :=
    fun _ ↦ strictAnti_negGradientFlow g hf
  have hrec := (Flow.mem_brokenTrajectorySpace.1 hu).2
  have hdense' := subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
  have heorb := IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_entrance_eq D ht hs hv₀r
    hfst hent₀ hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu j
    ⟨ho.trans (hoc.trans hce), he⟩
  have hoorb := IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq D ht hs hv₀r
    hfst hent₀ hexit hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu j
    ⟨ho, (hoc.trans hce).trans he⟩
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

/-- **The broken chain records the time from one box to the next.** Under the hypotheses of
`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `o` be the exit
point of `P (0, s, v₀)` from its box `j < n`, with `f o` in `[f q, f p]`, and let the flow carry
`o` in the time `τ ≥ 0` to the entrance point `e` of `P (0, s, v₀)` into box `j + 1`. Then the
transit time of the broken trajectory recorded by `P (0, s, v₀)` from the level of `o` to the
level of `e` is `τ`. Since `P (0, s, v₀)` follows the flow
(`BoxChainData.FollowsFlow.entrance_succ`), `τ` can be the time `T (j + 1)` of the data, when that
time is `≥ 0`. -/
theorem IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_exit_entrance_eq_ofReal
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
      (negGradientFlow g hf).brokenTrajectorySpace f lv p q) (j : Fin n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτe : negGradientFlow g hf τ ((P (0, s, v₀)).2.2 j.castSucc).2 =
      ((P (0, s, v₀)).2.2 j.succ).1)
    (ho : f ((P (0, s, v₀)).2.2 j.castSucc).2 ∈ Icc (f q) (f p)) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f ((P (0, s, v₀)).2.2 j.castSucc).2)
      (f ((P (0, s, v₀)).2.2 j.succ).1) = ENNReal.ofReal τ := by
  set φ := negGradientFlow g hf
  -- The exit point from box `j` lies on the orbit of `x j`, which the flow moves.
  have hox : ((P (0, s, v₀)).2.2 j.castSucc).2 ∈ φ.orbit (x j) := hexit j ▸ ht.mem_orbit j.isLt
  obtain ⟨t', ht'⟩ := ht.exists_eq_negGradientFlow j.isLt
  have hmove : StrictAnti fun t ↦ f (φ t ((P (0, s, v₀)).2.2 j.castSucc).2) := by
    refine strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf (hcc j j.isLt) ?_
    rw [hexit j, ht']
    exact Flow.isInvariant_unstableSet_inter_stableSet φ _ _ t'
      ⟨hx j j.isLt, Flow.mem_stableSet.2 (hx' j j.isLt)⟩
  rw [← hτe, Flow.brokenTrajectoryTransitTime_def,
    IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq D ht hs hv₀r hfst hent₀ hexit
      hlast hy₀ hx hx' hcc hv₀ hcrit hp hq hdense hlv hu (Or.inr (Or.inl ⟨j, j.isLt, hox⟩)) ho]
  exact Flow.exitTime_preimage_Ici_apply_flow hmove hτ

end BoxChainData

end SymplecticGeometry

end
