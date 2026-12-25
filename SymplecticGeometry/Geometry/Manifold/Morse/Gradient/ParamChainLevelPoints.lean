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
`f p`. The hypotheses on the broken chain are bundled in the predicate
`SymplecticGeometry.BoxChainData.IsGluingTower.IsBrokenChain`, whose API places the entrance and
exit points of the broken chain on the orbits of the broken trajectory. Its extension
`SymplecticGeometry.BoxChainData.IsGluingTower.IsBrokenChainRecord` adds the hypotheses on the
levels and on the recorded broken trajectory.

The general fact behind it is `Flow.brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit`: a record
of a broken trajectory that agrees with a chain of orbits on the recorded levels passes through
every point of these orbits and through the rest points between them. Here the record agrees with
the orbits of the broken chain by
`SymplecticGeometry.BoxChainData.chainLevelPoints_eq_of_mem_orbit`, since no recorded level is a
critical value.

From this follow the transit times of the recorded broken trajectory
(`Flow.brokenTrajectoryTransitTime`) between the levels of the entrance and exit points of the
broken chain: through a box it is `∞`, since the broken trajectory rests at the critical point of
the box on a level in between (`Flow.brokenTrajectoryTransitTime_eq_top_iff`), and from a point
`z` of the orbits of the broken chain to a point `φ τ z` below it on the same orbit, such as from
the exit point of one box to the entrance point of the next, it is the time `τ` that the flow
takes from one to the other (`Flow.exitTime_preimage_Ici_apply_flow`).

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.IsBrokenChain`: `P (0, s, v₀)` is the chain
  broken along the trajectory.
* `SymplecticGeometry.BoxChainData.IsGluingTower.IsBrokenChainRecord`: moreover, its points on
  the levels `lv` record a broken trajectory from `p` to `q`.
* `BoxChainData.IsGluingTower.IsBrokenChain.entrance_zero_mem_orbit`,
  `BoxChainData.IsGluingTower.IsBrokenChain.entrance_succ_mem_orbit`,
  `BoxChainData.IsGluingTower.IsBrokenChain.exit_castSucc_mem_orbit`,
  `BoxChainData.IsGluingTower.IsBrokenChain.exit_last_mem_orbit`: the entrance and exit
  points of the broken chain lie on the orbits of `(D.B 0).read (y₀, 0)`, of the points `x j` and
  of `(D.B n).read (0, v₀)`.
* `BoxChainData.IsGluingTower.IsBrokenChain.entrance_mem_stableSet`,
  `BoxChainData.IsGluingTower.IsBrokenChain.exit_mem_unstableSet`,
  `BoxChainData.IsGluingTower.IsBrokenChain.c_le_entrance`,
  `BoxChainData.IsGluingTower.IsBrokenChain.exit_le_c`: the broken chain enters each box on the
  stable set of its critical point and leaves it on the unstable set, so the level of that
  critical point lies between those of the exit and entrance points.
* `BoxChainData.IsGluingTower.IsBrokenChain.c_le_read`: the level of `(D.B 0).read (y₀, 0)` is
  at least that of the critical point `D.c 1` into which it runs.
* `BoxChainData.IsGluingTower.IsBrokenChainRecord.le_read`,
  `BoxChainData.IsGluingTower.IsBrokenChainRecord.le_entrance`,
  `BoxChainData.IsGluingTower.IsBrokenChainRecord.le_exit_castSucc`: the levels of
  `(D.B 0).read (y₀, 0)`, of the entrance points and of the exit points from the boxes `j < n` are
  at least `f q`.
* `BoxChainData.IsGluingTower.IsBrokenChainRecord.exit_mem_Ioo`: the level of the exit point from
  box `j` lies strictly between `f q` and that of the critical point of box `j`, unless `j` is the
  last box and `q` is its critical point.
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
* `BoxChainData.IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_eq_ofReal`: its transit
  time from the level of a point `z` of the orbits of the broken chain to that of `φ τ z` is `τ`,
  when `f (φ τ z) < f z`.
* `BoxChainData.IsGluingTower.exists_eq_c_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq`:
  strictly between `f q` and `f p`, it rests only at the critical points of the boxes.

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

variable {D} in
/-- **The chain of a tower broken along its trajectory.** Let `P` be the chart through `n + 1`
boxes of the induction along the points `x j` (`BoxChainData.IsGluingTower`).
`ht.IsBrokenChain y₀ s v₀` says that `P (0, s, v₀)`, for a parameter `s ∈ S` and an exit vector
`v₀` of box `n` with `‖v₀‖ ≤ r n`, is the chain broken along that trajectory, as
`BoxChainData.exists_isParamChart_of_brokenChain` gives it for a stable vector `y₀` of box `0`:
* the first point of `P (0, s, v₀)` lies on the orbit of `(D.B 0).read (y₀, 0)`, its exit point
  from box `j < n` is the exit point `w j` of the induction, and its last exit point is
  `(D.B n).read (0, v₀)`;
* `(D.B 0).read (y₀, 0)` tends to `D.c 1` in forward time, `x j` runs from `D.c (j + 1)` to
  `D.c (j + 2) ≠ D.c (j + 1)` for `j < n`, and `(D.B n).read (0, v₀)` comes from `D.c (n + 1)` in
  backward time. -/
structure IsGluingTower.IsBrokenChain
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀) (y₀ : (D.B 0).stable) (s : Y)
    (v₀ : (D.B n).unstable) : Prop where
  /-- The parameter lies in the parameter set of the chart. -/
  s_mem : s ∈ S
  /-- The exit vector of the last box lies in the closed ball of radius `r n`. -/
  v₀_mem_closedBall : v₀ ∈ closedBall 0 (r n)
  /-- The first point of the chain lies on the orbit of `(D.B 0).read (y₀, 0)`. -/
  exists_fst_eq : ∃ t : ℝ, (P (0, s, v₀)).1 = negGradientFlow g hf t ((D.B 0).read (y₀, 0))
  /-- The exit point from box `j < n` is the exit point `w j` of the induction. -/
  exit_eq : ∀ j : Fin n, ((P (0, s, v₀)).2.2 j.castSucc).2 = w j
  /-- The exit point from the last box is `(D.B n).read (0, v₀)`. -/
  exit_last_eq : ((P (0, s, v₀)).2.2 (Fin.last n)).2 = (D.B n).read (0, v₀)
  /-- The point `(D.B 0).read (y₀, 0)` tends to `D.c 1` in forward time. -/
  read_mem_stableSet : (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).stableSet (D.c 1)
  /-- The point `x j` comes from `D.c (j + 1)` in backward time. -/
  x_mem_unstableSet : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1))
  /-- The point `x j` tends to `D.c (j + 2)` in forward time. -/
  tendsto_x : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1)))
  /-- The orbit of `x j` joins two distinct points. -/
  c_ne : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1)
  /-- The point `(D.B n).read (0, v₀)` comes from `D.c (n + 1)` in backward time. -/
  read_mem_unstableSet : (D.B n).read (0, v₀) ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1))

variable {D} in
/-- **The chain of a tower broken along its trajectory, with the broken trajectory it records.**
`ht.IsBrokenChainRecord y₀ s v₀ lv p q` says that `P (0, s, v₀)` is the chain of the tower `ht`
broken along its trajectory (`BoxChainData.IsGluingTower.IsBrokenChain`), and that its points on
the levels `lv` record a broken trajectory from `p` to `q`:
* the points `D.c (j + 1)`, `j ≤ n`, are critical points of `f`;
* `p` is `D.c 1` or a point that `(D.B 0).read (y₀, 0)` comes from, and `q` is `D.c (n + 1)` or a
  point that `(D.B n).read (0, v₀)` runs into;
* the levels `lv` are dense between `f q` and `f p`, none of them in that interval is a critical
  value of `f`, and the points of `P (0, s, v₀)` on these levels lie in the space of broken
  trajectories from `p` to `q`. -/
structure IsGluingTower.IsBrokenChainRecord
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀) (y₀ : (D.B 0).stable) (s : Y)
    (v₀ : (D.B n).unstable) (lv : ι → ℝ) (p q : M) : Prop
    extends ht.IsBrokenChain y₀ s v₀ where
  /-- The points `D.c (j + 1)`, `j ≤ n`, are critical points of `f`. -/
  c_mem_criticalPoints : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f
  /-- The point `p` is `D.c 1` or a point that `(D.B 0).read (y₀, 0)` comes from. -/
  p_eq_or : p = D.c 1 ∨ (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet p
  /-- The point `q` is `D.c (n + 1)` or a point that `(D.B n).read (0, v₀)` runs into. -/
  q_eq_or : q = D.c (n + 1) ∨ (D.B n).read (0, v₀) ∈ (negGradientFlow g hf).stableSet q
  /-- The levels are dense between `f q` and `f p`. -/
  dense : Ioo (f q) (f p) ⊆ closure (range lv)
  /-- No level strictly between `f q` and `f p` is a critical value of `f`. -/
  lv_ne : ∀ i : lv ⁻¹' Ioo (f q) (f p), ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i
  /-- The points of the chain on the levels record a broken trajectory from `p` to `q`. -/
  mem_brokenTrajectorySpace : D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p) ∈
    (negGradientFlow g hf).brokenTrajectorySpace f lv p q

namespace IsGluingTower.IsBrokenChain

variable {D} {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable}
  {s : Y} {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀)
include hb

/-- The parameter `(0, s, v₀)` of the broken chain lies in the domain of the chart `P`. -/
theorem zero_mem_domain : ((0 : Fin (n + 1) → ℝ), s, v₀) ∈ (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ
    (S ×ˢ closedBall (0 : (D.B n).unstable)
      (({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).r n)) :=
  ⟨fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩, hb.s_mem, hb.v₀_mem_closedBall⟩

/-- The broken chain follows the flow, for the data with the fields of the tower. -/
theorem followsFlow :
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).FollowsFlow (P (0, s, v₀)) :=
  BoxChainData.followsFlow_of_mem_pieceChains _
    (ht.isGluingChart.isParamChart.mem_paramChains _ hb.zero_mem_domain)

/-- The point `x j`, `j < n`, comes from `D.c (j + 1)` in backward time and tends to
`D.c (j + 2)` in forward time. -/
theorem x_mem_unstableSet_inter_stableSet {j : ℕ} (hj : j < n) :
    x j ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
      (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)) :=
  ⟨hb.x_mem_unstableSet j hj, Flow.mem_stableSet.2 (hb.tendsto_x j hj)⟩

/-- The first point of the broken chain lies on the orbit of `(D.B 0).read (y₀, 0)`. -/
theorem fst_mem_orbit :
    (P (0, s, v₀)).1 ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) :=
  let ⟨t, hfst⟩ := hb.exists_fst_eq
  (Flow.mem_orbit_iff _).2 ⟨t, hfst.symm⟩

/-- The entrance point of the broken chain into box `0` lies on the orbit of
`(D.B 0).read (y₀, 0)`. -/
theorem entrance_zero_mem_orbit :
    ((P (0, s, v₀)).2.2 0).1 ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) :=
  (hb.followsFlow.entrance_zero_mem_iff (Flow.isInvariant_orbit _ _)).2 hb.fst_mem_orbit

/-- The entrance point of the broken chain into box `j + 1`, `j < n`, lies on the orbit of
`x j`. -/
theorem entrance_succ_mem_orbit (j : Fin n) :
    ((P (0, s, v₀)).2.2 j.succ).1 ∈ (negGradientFlow g hf).orbit (x j) := by
  -- The chain follows the flow from the exit point of box `j`, which is `w j`.
  rw [hb.followsFlow.entrance_succ j, hb.exit_eq j]
  exact Flow.isInvariant_orbit _ _ _ (ht.mem_orbit j.isLt)

/-- The exit point of the broken chain from box `j < n` lies on the orbit of `x j`. -/
theorem exit_castSucc_mem_orbit (j : Fin n) :
    ((P (0, s, v₀)).2.2 j.castSucc).2 ∈ (negGradientFlow g hf).orbit (x j) :=
  hb.exit_eq j ▸ ht.mem_orbit j.isLt

/-- The exit point of the broken chain from its last box `n` lies on the orbit of
`(D.B n).read (0, v₀)`. -/
theorem exit_last_mem_orbit :
    ((P (0, s, v₀)).2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) :=
  hb.exit_last_eq ▸ Flow.mem_orbit_self _ _

/-- The broken chain enters each box `j ≤ n` on the stable set of its critical point
`D.c (j + 1)`. -/
theorem entrance_mem_stableSet (j : Fin (n + 1)) :
    ((P (0, s, v₀)).2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) :=
  ((ht.isGluingChart.isParamChart.eq_zero_iff 0
    (fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩) s hb.s_mem v₀
      hb.v₀_mem_closedBall j).1 rfl).1

/-- The broken chain leaves each box `j ≤ n` on the unstable set of its critical point
`D.c (j + 1)`. -/
theorem exit_mem_unstableSet (j : Fin (n + 1)) :
    ((P (0, s, v₀)).2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) :=
  ((ht.isGluingChart.isParamChart.eq_zero_iff 0
    (fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩) s hb.s_mem v₀
      hb.v₀_mem_closedBall j).1 rfl).2

/-- The broken chain leaves each box `j ≤ n` at the point that the chart of the box reads as
`(0, v₁)`, for some `v₁` in the closed ball of radius `r j` of the unstable factor. -/
theorem exists_exit_eq_read (j : Fin (n + 1)) :
    ∃ v₁ ∈ closedBall (0 : (D.B j).unstable) (r j),
      ((P (0, s, v₀)).2.2 j).2 = (D.B j).read (0, v₁) := by
  obtain ⟨v₁, hv₁, hP⟩ := BoxChainData.exists_apply_eq_of_mem_paramChains _
    (ht.isGluingChart.isParamChart.mem_paramChains _ hb.zero_mem_domain) (j := j)
    (by rw [ht.isGluingChart.isParamChart.snd_fst _ hb.zero_mem_domain]; exact le_rfl)
  exact ⟨v₁, hv₁, congrArg Prod.snd hP⟩

/-- The level of the critical point `D.c (j + 1)` of box `j ≤ n` is at most that of the entrance
point of the broken chain into that box. -/
theorem c_le_entrance (j : Fin (n + 1)) : f (D.c (j + 1)) ≤ f ((P (0, s, v₀)).2.2 j).1 :=
  Flow.le_of_mem_stableSet_of_antitone (hb.entrance_mem_stableSet j)
    hf.continuous.continuousAt (antitone_negGradientFlow g hf _)

/-- The level of the exit point of the broken chain from box `j ≤ n` is at most that of the
critical point `D.c (j + 1)` of that box. -/
theorem exit_le_c (j : Fin (n + 1)) : f ((P (0, s, v₀)).2.2 j).2 ≤ f (D.c (j + 1)) :=
  Flow.le_of_mem_unstableSet_of_antitone (hb.exit_mem_unstableSet j)
    hf.continuous.continuousAt (antitone_negGradientFlow g hf _)

/-- The orbit of `x j`, `j < n`, lies strictly between the levels of `D.c (j + 2)` and
`D.c (j + 1)`. -/
theorem mem_Ioo_of_mem_orbit_x {j : ℕ} (hj : j < n) {z : M}
    (hz : z ∈ (negGradientFlow g hf).orbit (x j)) :
    f z ∈ Ioo (f (D.c (j + 1 + 1))) (f (D.c (j + 1))) := by
  obtain ⟨t, rfl⟩ := hz
  exact mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf (hb.c_ne j hj)
    (Flow.isInvariant_unstableSet_inter_stableSet _ _ _ t (hb.x_mem_unstableSet_inter_stableSet hj))

/-- The levels of the critical points `D.c (l + 1)`, `l ≤ n`, of the boxes of the broken chain
strictly decrease with `l`. -/
theorem strictAnti_c : StrictAnti fun l : Fin (n + 1) ↦ f (D.c (l + 1)) :=
  Flow.strictAnti_apply_of_chain_of_strictAnti hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) (x := fun l : Fin (n + 1) ↦ D.c (l + 1))
    (z := fun j : Fin n ↦ x j) (fun j ↦ by simpa using hb.c_ne j j.isLt)
    (fun j ↦ by simpa using hb.x_mem_unstableSet_inter_stableSet j.isLt)

/-- The level of the exit point of the broken chain from box `j < n` lies strictly between the
levels of `D.c (j + 2)` and `D.c (j + 1)`. -/
theorem exit_castSucc_mem_Ioo (j : Fin n) :
    f ((P (0, s, v₀)).2.2 j.castSucc).2 ∈ Ioo (f (D.c (j + 1 + 1))) (f (D.c (j + 1))) :=
  hb.mem_Ioo_of_mem_orbit_x j.isLt (hb.exit_castSucc_mem_orbit j)

/-- The level of the entrance point of the broken chain into box `j + 1`, `j < n`, lies strictly
between the levels of `D.c (j + 2)` and `D.c (j + 1)`. -/
theorem entrance_succ_mem_Ioo (j : Fin n) :
    f ((P (0, s, v₀)).2.2 j.succ).1 ∈ Ioo (f (D.c (j + 1 + 1))) (f (D.c (j + 1))) :=
  hb.mem_Ioo_of_mem_orbit_x j.isLt (hb.entrance_succ_mem_orbit j)

/-- The level of the entrance point of the broken chain into box `j ≤ n` lies strictly below the
levels of the critical points `D.c (k + 1)` of the earlier boxes `k < j`. -/
theorem entrance_lt_c_of_lt {j : Fin (n + 1)} {k : ℕ} (hkj : k < j) :
    f ((P (0, s, v₀)).2.2 j).1 < f (D.c (k + 1)) := by
  obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j'.succ = j :=
    ⟨⟨j - 1, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
  rw [Fin.val_succ] at hkj
  exact (hb.entrance_succ_mem_Ioo j').2.trans_le
    (hb.strictAnti_c.antitone (a := ⟨k, by omega⟩) (b := ⟨j', by omega⟩)
      (Fin.mk_le_mk.2 (by omega)))

/-- The level of `(D.B 0).read (y₀, 0)` is at least that of the critical point `D.c 1` into which
it runs. -/
theorem c_le_read : f (D.c 1) ≤ f ((D.B 0).read (y₀, 0)) :=
  Flow.le_of_mem_stableSet_of_antitone hb.read_mem_stableSet hf.continuous.continuousAt
    (antitone_negGradientFlow g hf _)

end IsGluingTower.IsBrokenChain

namespace IsGluingTower.IsBrokenChainRecord

variable {D} {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable}
  {s : Y} {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
include hb

/-- The level of the critical point `D.c 1` of the first box is at most that of `p`. -/
theorem c_one_le : f (D.c 1) ≤ f p := by
  rcases hb.p_eq_or with rfl | hp
  · exact le_rfl
  · exact hb.c_le_read.trans (Flow.le_of_mem_unstableSet_of_antitone hp
      hf.continuous.continuousAt (antitone_negGradientFlow g hf _))

/-- The level of `q` is at most that of the critical point `D.c (n + 1)` of the last box. -/
theorem le_c_last : f q ≤ f (D.c (n + 1)) := by
  rcases hb.q_eq_or with rfl | hq
  · exact le_rfl
  · exact (Flow.le_of_mem_stableSet_of_antitone hq hf.continuous.continuousAt
      (antitone_negGradientFlow g hf _)).trans
      (Flow.le_of_mem_unstableSet_of_antitone hb.read_mem_unstableSet
        hf.continuous.continuousAt (antitone_negGradientFlow g hf _))

/-- If `p ≠ D.c 1`, the level of the entrance point of the broken chain into box `0` lies strictly
between the levels of `D.c 1` and `p`. -/
theorem entrance_zero_mem_Ioo (hp : p ≠ D.c 1) :
    f ((P (0, s, v₀)).2.2 0).1 ∈ Ioo (f (D.c 1)) (f p) := by
  obtain ⟨t, ht⟩ := hb.entrance_zero_mem_orbit
  rw [← ht]
  exact mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hp
    (Flow.isInvariant_unstableSet_inter_stableSet _ _ _ t
      ⟨hb.p_eq_or.resolve_left hp, hb.read_mem_stableSet⟩)

/-- The level of the entrance point of the broken chain into box `j ≤ n` lies strictly below that
of `p`, unless `j = 0` and `p = D.c 1`. -/
theorem entrance_lt (j : Fin (n + 1)) (hj : j ≠ 0 ∨ p ≠ D.c 1) :
    f ((P (0, s, v₀)).2.2 j).1 < f p := by
  rcases eq_or_ne j 0 with rfl | hj0
  · exact (hb.entrance_zero_mem_Ioo (hj.resolve_left (not_not.2 rfl))).2
  · exact (hb.entrance_lt_c_of_lt (k := 0) (Fin.pos_iff_ne_zero.2 hj0)).trans_le
      hb.c_one_le

/-- If `q ≠ D.c (n + 1)`, the level of the exit point of the broken chain from its last box lies
strictly between the levels of `q` and `D.c (n + 1)`. -/
theorem exit_last_mem_Ioo (hq : q ≠ D.c (n + 1)) :
    f ((P (0, s, v₀)).2.2 (Fin.last n)).2 ∈ Ioo (f q) (f (D.c (n + 1))) := by
  rw [hb.exit_last_eq]
  exact mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf (Ne.symm hq)
    ⟨hb.read_mem_unstableSet, hb.q_eq_or.resolve_left hq⟩

/-- The level of `q` is at most that of the critical point `D.c (j + 1)` of each box `j ≤ n`. -/
theorem le_c (j : Fin (n + 1)) : f q ≤ f (D.c (j + 1)) :=
  hb.le_c_last.trans (hb.strictAnti_c.antitone (Fin.le_last j))

/-- The level of the critical point `D.c (j + 1)` of each box `j ≤ n` is at most that of `p`. -/
theorem c_le (j : Fin (n + 1)) : f (D.c (j + 1)) ≤ f p :=
  (hb.strictAnti_c.antitone (Fin.zero_le j)).trans hb.c_one_le

/-- The level of the critical point `D.c (n + 1)` of the last box is at most that of `p`. -/
theorem c_last_le : f (D.c (n + 1)) ≤ f p := by
  simpa using hb.c_le (Fin.last n)

/-- The level of `q` is at most that of the point `(D.B 0).read (y₀, 0)` where the given orbit
enters box `0`. -/
theorem le_read : f q ≤ f ((D.B 0).read (y₀, 0)) :=
  (hb.le_c 0).trans hb.c_le_read

/-- The level of `q` is at most that of the entrance point of the broken chain into each box
`j ≤ n`. -/
theorem le_entrance (j : Fin (n + 1)) : f q ≤ f ((P (0, s, v₀)).2.2 j).1 :=
  (hb.le_c j).trans (hb.c_le_entrance j)

/-- The level of `q` is at most that of the exit point of the broken chain from each box `j < n`.
This fails in general for the exit point from the last box `n`, which lies below `f q` when
`q = D.c (n + 1)`. -/
theorem le_exit_castSucc (j : Fin n) : f q ≤ f ((P (0, s, v₀)).2.2 j.castSucc).2 :=
  (hb.le_c j.succ).trans (hb.exit_castSucc_mem_Ioo j).1.le

/-- If the broken chain passes through more than one box, or if `q ≠ D.c 1`, the level of its exit
point from box `0` lies strictly between those of `q` and `D.c 1`. -/
theorem exit_zero_mem_Ioo (hnq : 0 < n ∨ q ≠ D.c 1) :
    f ((P (0, s, v₀)).2.2 0).2 ∈ Ioo (f q) (f (D.c 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := hb.exit_last_mem_Ioo (hnq.resolve_left (lt_irrefl 0))
    rw [Fin.last_zero] at h
    exact h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h := hb.exit_castSucc_mem_Ioo 0
    rw [Fin.castSucc_zero] at h
    have h₂ := h.2
    rw [Fin.val_zero, zero_add] at h₂
    exact ⟨(hb.le_c ⟨1, by omega⟩).trans_lt h.1, h₂⟩

/-- Unless `j` is the last box and `q` is its critical point `D.c (n + 1)`, the level of the exit
point of the broken chain from box `j` lies strictly between those of `q` and `D.c (j + 1)`. -/
theorem exit_mem_Ioo (j : Fin (n + 1)) (hnq : (j : ℕ) < n ∨ q ≠ D.c (n + 1)) :
    f ((P (0, s, v₀)).2.2 j).2 ∈ Ioo (f q) (f (D.c (j + 1))) := by
  rcases lt_or_ge (j : ℕ) n with hj | hj
  · have h := hb.exit_castSucc_mem_Ioo ⟨j, hj⟩
    exact ⟨(hb.le_c ⟨j + 1, by omega⟩).trans_lt h.1, h.2⟩
  · obtain rfl : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    exact hb.exit_last_mem_Ioo (hnq.resolve_left (by simp))

/-- The levels of the critical points of the boxes after box `0` lie strictly below the level of
the exit point of the broken chain from box `0`. -/
theorem c_lt_exit_zero {j : ℕ} (hj : j ≤ n) (hj0 : 0 < j) :
    f (D.c (j + 1)) < f ((P (0, s, v₀)).2.2 0).2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (hb.exit_castSucc_mem_Ioo 0).1
  rw [Fin.castSucc_zero] at h
  exact (hb.strictAnti_c.antitone (a := ⟨1, by omega⟩) (b := ⟨j, by omega⟩)
    (Fin.mk_le_mk.2 hj0)).trans_lt h

/-- The exit point of the broken chain from box `0` lies on the orbit of `(D.B 0).read (0, v₀)`
if the chain passes through box `0` alone, and on the orbit of `x 0` otherwise. -/
theorem exit_zero_mem_orbit :
    ((P (0, s, v₀)).2.2 0).2 ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨
      ∃ j < n, ((P (0, s, v₀)).2.2 0).2 ∈ (negGradientFlow g hf).orbit (x j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := hb.exit_last_mem_orbit
    rw [Fin.last_zero] at h
    exact Or.inl h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := hb.exit_castSucc_mem_orbit 0
    rw [Fin.castSucc_zero] at h
    exact Or.inr ⟨0, by omega, h⟩

end IsGluingTower.IsBrokenChainRecord

variable {D}

/-- **The broken chain records a broken trajectory through its orbits.** Let `P` be the chart
through `n + 1` boxes of the induction along the points `x j` (`BoxChainData.IsGluingTower`), and
let `P (0, s, v₀)` be the chain broken along that trajectory, whose points on the levels `lv`
record a broken trajectory from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`).
Then the point of that broken trajectory on the level of `z` is `z`, for every `z` with
`f z ∈ [f q, f p]` on the orbit of `(D.B 0).read (y₀, 0)`, on the orbit of one of the points
`x j`, `j < n`, or on the orbit of `(D.B n).read (0, v₀)`, and for every critical point
`z = D.c (j + 1)`, `j ≤ n`, with `f z ∈ [f q, f p]`. -/
theorem IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q) {z : M}
    (hz : z ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, z ∈ (negGradientFlow g hf).orbit (x j)) ∨
      z ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨ ∃ j ≤ n, D.c (j + 1) = z)
    (hfz : f z ∈ Icc (f q) (f p)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f z) = z := by
  refine Flow.brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hb.dense)
    (Flow.mem_brokenTrajectorySpace.1 hb.mem_brokenTrajectorySpace).2
    (value_lt_of_mem_brokenTrajectorySpace_negGradientFlow g hf hb.mem_brokenTrajectorySpace)
    (q := fun l : Fin (n + 1) ↦ D.c (l + 1)) (x := fun j : Fin n ↦ x j)
    (fun j ↦ by simpa using hb.c_ne j j.isLt) (by simpa using hb.read_mem_stableSet)
    (fun j ↦ by
      simpa using hb.x_mem_unstableSet_inter_stableSet j.isLt)
    (by simpa using hb.read_mem_unstableSet) (by simpa using hb.p_eq_or)
    (by simpa using hb.q_eq_or) (fun i y hy hfy ↦ ?_) ?_ hfz
  · refine D.chainLevelPoints_eq_of_mem_orbit hb.fst_mem_orbit hb.entrance_zero_mem_orbit
      hb.entrance_succ_mem_orbit hb.exit_castSucc_mem_orbit hb.exit_last_mem_orbit
      hb.read_mem_stableSet
      (fun _ ↦ hb.x_mem_unstableSet_inter_stableSet)
      hb.read_mem_unstableSet hb.c_ne
      (fun j hj e ↦ hb.lv_ne i _ (hb.c_mem_criticalPoints j hj) e.symm) ?_ hfy
    rcases hy with hy | ⟨j, hy⟩ | hy
    exacts [Or.inl hy, Or.inr (Or.inl ⟨j, j.isLt, hy⟩), Or.inr (Or.inr hy)]
  · rcases hz with hz | ⟨j, hj, hz⟩ | hz | ⟨j, hj, rfl⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl ⟨⟨j, hj⟩, hz⟩)
    · exact Or.inr (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨j, by omega⟩, rfl⟩))

/-- **The broken chain records a broken trajectory through its entrance points.** Under the
hypotheses of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `e`
be the entrance point of `P (0, s, v₀)` into its box `j ≤ n`, with `f e ≤ f p` (the bound
`f q ≤ f e` holds by `BoxChainData.IsGluingTower.IsBrokenChainRecord.le_entrance`). Then the point
on the level of `e` of the broken trajectory recorded by `P (0, s, v₀)` is `e`. -/
theorem IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_entrance_eq
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (j : Fin (n + 1)) (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f ((P (0, s, v₀)).2.2 j).1) =
        ((P (0, s, v₀)).2.2 j).1 := by
  refine IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb ?_
    ⟨hb.le_entrance j, he⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact Or.inl hb.entrance_zero_mem_orbit
  · exact Or.inr (Or.inl ⟨j', j'.isLt, hb.entrance_succ_mem_orbit j'⟩)

/-- **The broken chain records a broken trajectory through its exit points.** Under the
hypotheses of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `o`
be the exit point of `P (0, s, v₀)` from its box `j ≤ n`, with `f o ∈ [f q, f p]`. Then the point
on the level of `o` of the broken trajectory recorded by `P (0, s, v₀)` is `o`. -/
theorem IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (j : Fin (n + 1)) (ho : f ((P (0, s, v₀)).2.2 j).2 ∈ Icc (f q) (f p)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f ((P (0, s, v₀)).2.2 j).2) =
        ((P (0, s, v₀)).2.2 j).2 := by
  refine IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb ?_ ho
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · exact Or.inr (Or.inl ⟨j', j'.isLt, hb.exit_castSucc_mem_orbit j'⟩)
  · exact Or.inr (Or.inr (Or.inl hb.exit_last_mem_orbit))

/-- **The broken chain records a broken trajectory that rests in each box.** Under the hypotheses
of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `e` and `o`
be the entrance and exit points of `P (0, s, v₀)` for its box `j ≤ n`, with `f e ≤ f p` and
`f q ≤ f o` (the other two bounds follow, since `f o ≤ f e`). Then the transit time of the
broken trajectory recorded by `P (0, s, v₀)` from the level of `e` to the level of `o` is `∞`: on
the level of `D.c (j + 1)`, which lies between them, that broken trajectory is at the critical
point `D.c (j + 1)`. This includes the case `f e = f o`. -/
theorem IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_entrance_exit_eq_top
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (j : Fin (n + 1)) (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p)
    (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f ((P (0, s, v₀)).2.2 j).1)
      (f ((P (0, s, v₀)).2.2 j).2) = ⊤ := by
  have hce := hb.c_le_entrance j
  have hoc := hb.exit_le_c j
  refine (Flow.brokenTrajectoryTransitTime_eq_top_iff hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hb.dense)
    (Flow.mem_brokenTrajectorySpace.1 hb.mem_brokenTrajectorySpace).2
    ⟨ho.trans (hoc.trans hce), he⟩ (hoc.trans hce)).2 ⟨f (D.c (j + 1)), ⟨hoc, hce⟩, ?_⟩
  rw [IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb
    (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))) ⟨ho.trans hoc, hce.trans he⟩]
  exact (forall_negGradientFlow_eq_self_iff g hf).2 (hb.c_mem_criticalPoints j (by omega))

/-- **In a box, the broken chain passes through no critical point other than that of the box.**
Under the hypotheses of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`,
let `e` and `o` be the entrance and exit points of `P (0, s, v₀)` for its box `j ≤ n`, with
`f e ≤ f p` and `f q ≤ f o`. If the broken trajectory recorded by `P (0, s, v₀)` passes through a
critical point `q'` of `f` with `f q' ∈ [f o, f e]`, then `q'` is the critical point
`D.c (j + 1)` of the box. Critical points of `f` through which it does not pass may have their
values in `[f o, f e]`. -/
theorem IsGluingTower.eq_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (j : Fin (n + 1)) (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p)
    (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2) {q' : M} (hq'c : q' ∈ criticalPoints 𝓘(ℝ, E) f)
    (hq' : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p))
      (f q') = q')
    (hfq' : f q' ∈ Icc (f ((P (0, s, v₀)).2.2 j).2) (f ((P (0, s, v₀)).2.2 j).1)) :
    q' = D.c (j + 1) := by
  set φ := negGradientFlow g hf
  have hu := hb.mem_brokenTrajectorySpace
  have hdense := hb.dense
  have hes := hb.entrance_mem_stableSet j
  have hos := hb.exit_mem_unstableSet j
  have hce := hb.c_le_entrance j
  have hoc := hb.exit_le_c j
  have hfix : ∀ t, φ t q' = q' := (forall_negGradientFlow_eq_self_iff g hf).2 hq'c
  have hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y) :=
    fun _ ↦ strictAnti_negGradientFlow g hf
  have hrec := (Flow.mem_brokenTrajectorySpace.1 hu).2
  have hdense' := subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
  have heorb := IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_entrance_eq hb j he
  have hoorb := IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq hb j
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
    exact IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb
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

/-- **The broken chain records the time along its orbits.** Under the hypotheses of
`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `z` be a point of
the orbits of the broken chain, or a critical point of its boxes, with `f z ∈ [f q, f p]`, and let
`τ` be a time with `f (φ τ z) < f z`, where `φ` is the negative gradient flow. Then the transit
time of the broken trajectory recorded by `P (0, s, v₀)` from the level of `z` to the level of
`φ τ z` is `τ`. -/
theorem IsGluingTower.brokenTrajectoryTransitTime_chainLevelPoints_eq_ofReal
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q) {z : M}
    (hz : z ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, z ∈ (negGradientFlow g hf).orbit (x j)) ∨
      z ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨ ∃ j ≤ n, D.c (j + 1) = z)
    (hfz : f z ∈ Icc (f q) (f p)) {τ : ℝ} (hlt : f (negGradientFlow g hf τ z) < f z) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f z) (f (negGradientFlow g hf τ z)) =
      ENNReal.ofReal τ := by
  rw [Flow.brokenTrajectoryTransitTime_def,
    IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb hz hfz]
  -- The flow moves `z`, so it lowers `f` strictly along the orbit of `z`.
  exact Flow.exitTime_preimage_Ici_apply_flow
    (strictAnti_negGradientFlow g hf ⟨τ, fun he ↦ hlt.ne (by rw [he])⟩) τ

/-- **The broken chain records a broken trajectory that rests only at the critical points of its
boxes.** Under the hypotheses of
`BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `z` be a critical
point of `f` with `f q < f z < f p` at which the broken trajectory recorded by `P (0, s, v₀)`
rests, that is, whose point on the level of `z` is `z`. Then `z` is the critical point
`D.c (j + 1)` of a box `j ≤ n`. -/
theorem IsGluingTower.exists_eq_c_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q) {z : M}
    (hzc : z ∈ criticalPoints 𝓘(ℝ, E) f) (hfz : f z ∈ Ioo (f q) (f p))
    (hz : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f z) = z) :
    ∃ j ≤ n, z = D.c (j + 1) := by
  set φ := negGradientFlow g hf
  have hfix : ∀ t, φ t z = z := (forall_negGradientFlow_eq_self_iff g hf).2 hzc
  -- A point of the orbits of the broken chain on the level of `z` is `z`.
  have hm : ∀ {y : M}, (y ∈ φ.orbit ((D.B 0).read (y₀, 0)) ∨ (∃ j < n, y ∈ φ.orbit (x j)) ∨
      y ∈ φ.orbit ((D.B n).read (0, v₀)) ∨ ∃ j ≤ n, D.c (j + 1) = y) → f y = f z → z = y :=
    fun {y} hy hfy ↦ by
      rw [← hz, ← hfy]
      exact IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb hy
        (hfy ▸ Ioo_subset_Icc_self hfz)
  have hcont : ∀ y, Continuous fun t ↦ f (φ t y) :=
    fun y ↦ hf.continuous.comp (φ.continuous_eval_const y)
  by_cases htop : f (D.c 1) < f z
  · -- Above the first box, the record runs along the orbit of `(D.B 0).read (y₀, 0)`, out of
    -- `p`, which holds no rest point.
    have hp : (D.B 0).read (y₀, 0) ∈ φ.unstableSet p :=
      hb.p_eq_or.resolve_left fun h ↦ (h ▸ hfz.2).not_gt htop
    obtain ⟨t, ht⟩ := Flow.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet (hcont _)
      hf.continuous.continuousAt hf.continuous.continuousAt ⟨hp, hb.read_mem_stableSet⟩
      ⟨htop, hfz.2⟩
    have hzp : z = p := Flow.eq_of_mem_unstableSet hfix
      (hm (Or.inl ((Flow.mem_orbit_iff _).2 ⟨t, rfl⟩)) ht ▸ Flow.isInvariant_unstableSet φ p t hp)
    exact absurd (hzp ▸ hfz.2) (lt_irrefl _)
  by_cases hbot : f z < f (D.c (n + 1))
  · -- Below the last box, the record runs along the orbit of `(D.B n).read (0, v₀)`, into `q`.
    have hq : (D.B n).read (0, v₀) ∈ φ.stableSet q :=
      hb.q_eq_or.resolve_left fun h ↦ (h ▸ hfz.1).not_gt hbot
    obtain ⟨t, ht⟩ := Flow.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet (hcont _)
      hf.continuous.continuousAt hf.continuous.continuousAt ⟨hb.read_mem_unstableSet, hq⟩
      ⟨hfz.1, hbot⟩
    have hzq : z = q := Flow.eq_of_mem_stableSet hfix
      (hm (Or.inr (Or.inr (Or.inl ((Flow.mem_orbit_iff _).2 ⟨t, rfl⟩)))) ht ▸
        Flow.isInvariant_stableSet φ q t hq)
    exact absurd (hzq ▸ hfz.1) (lt_irrefl _)
  -- Between the boxes, the level of `z` holds a critical point of a box or a point of the orbit
  -- of some `x j`, which comes out of `D.c (j + 1)`.
  obtain ⟨m', hm', hfm'⟩ := Flow.exists_value_eq_of_chain hf.continuous
    (x := fun l : Fin (n + 1) ↦ D.c (l + 1)) (z := fun j : Fin n ↦ x j)
    (fun j ↦ by simpa using hb.x_mem_unstableSet_inter_stableSet j.isLt)
    (a := f z) (by simpa using ⟨not_lt.1 hbot, not_lt.1 htop⟩)
  rcases hm' with ⟨l, rfl⟩ | ⟨j, t, rfl⟩
  · exact ⟨l, by omega, hm (Or.inr (Or.inr (Or.inr ⟨l, by omega, rfl⟩))) hfm'⟩
  · refine ⟨j, by omega, Flow.eq_of_mem_unstableSet hfix ?_⟩
    rw [hm (Or.inr (Or.inl ⟨j, j.isLt, (Flow.mem_orbit_iff _).2 ⟨t, rfl⟩⟩)) hfm']
    exact Flow.isInvariant_unstableSet φ _ t (hb.x_mem_unstableSet_inter_stableSet j.isLt).1

end BoxChainData

end SymplecticGeometry

end
