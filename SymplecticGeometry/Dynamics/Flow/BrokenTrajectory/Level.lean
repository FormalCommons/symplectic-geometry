/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Basic
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Trapping
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Dynamics.Flow.OrbitType
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Order.OrderClosed
import SymplecticGeometry.Order.Fin.Basic

/-!
# Level points of records of broken trajectories

Let `φ` be a flow of `ℝ` on a Hausdorff space `M` and `f : M → ℝ` a continuous function that
decreases strictly along the orbit of each point that `φ` moves. A broken trajectory from `p` to
`r`, a chain of rest points `p = x 0, …, x k = r` joined by the orbits of points `z j`, meets each
level `b` between `f r` and `f p` in exactly one point (`Flow.exists_value_eq_of_chain`,
`Flow.eq_of_value_eq_of_chain`).

A family `w` that records broken trajectories from `p` to `r` on levels `c : ι → ℝ` dense in
`Ioo (f r) (f p)` (`Flow.brokenTrajectoryRecords`) may record several of them, but they all have
the same point on each level: every orbit of one of them meets a recorded level, so lies on the
other, and then so does each rest point of its chain, a limit of that orbit. This file defines
the point `Flow.brokenTrajectoryLevelPoint φ f p r c w b` on the level `b` of a broken trajectory
recorded by `w`, set to `p` above `f p` and to `r` below `f r`, and proves the facts about it that
need no continuity.

On a compact Hausdorff space whose rest points are isolated, this point **depends continuously on
the record and the level together** (`Flow.continuousOn_brokenTrajectoryLevelPoint`). Let records
`w n` converge to `w`, and levels `a n` to `a`.

* If the point of `w` on the level `a` is a point `m` that `φ` moves, take a recorded level
  `c i` slightly above `a` at which `w` is close to `m`. For large `n` the point of `w n` on
  `c i` is close to `m`, and the point of `w n` on `a n` is reached from it by losing little
  height, so it stays close to `m` (`Flow.exists_mem_nhds_forall_apply_mem_of_sub_le`); in
  particular `w n` does not break between the two levels, since there is no rest point near `m`.
* If it is a rest point `q`, the same comparison from a level slightly above `a` handles the
  points of `w n` at or above the level of `q`, by the trapping of orbits near an isolated rest
  point (`Flow.exists_mem_nhds_forall_apply_mem_of_le`); a break of `w n` between the two levels
  near `q` is at `q` itself. The points below the level of `q` are handled backwards in time from
  a level slightly below `a` (`Flow.exists_mem_nhds_forall_apply_neg_mem_of_le`).

This adapts the definitions `IsLevelPoint` and
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint` of Tau Ceti's
`TauCeti/Geometry/Manifold/Morse/Stable/LevelPath.lean`, and the lemmas
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_eq`,
`TauCeti.IsAdaptedPseudoGradient.exists_morseLevelPoint_eq`,
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_apply_flow`,
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_eq_of_morseLevelPoint_eq`,
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_mem_of_mem_morseTrajectoryRecords`,
`TauCeti.IsAdaptedPseudoGradient.apply_morseLevelPoint`,
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_apply_level`,
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_of_apply_le` and
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_of_le_apply`, from the flow of an adapted
pseudo-gradient of a Morse function to any flow with a continuous strict Lyapunov function, with
rest points in place of critical points, and with the explicit disjunction in place of Tau Ceti's
predicate `OnChain`. Tau Ceti proves that the point on a level is unique through the continuity of
the level points; here it follows from the density of the levels alone, by the argument above.
Unlike Tau Ceti's `exists_morseLevelPoint_eq`, `morseLevelPoint_apply_flow` and
`morseLevelPoint_eq_of_morseLevelPoint_eq`, the corresponding lemmas here do not assume that the
level lies between the levels of the ends: outside them the point is an end, a rest point.

The continuity adapts the proofs of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.continuousOn_morseLevelPoint` and
`TauCeti.IsAdaptedPseudoGradient.continuous_morseLevelPoint`, with the private steps of that file
(the two ways along a chain, the records near a point of a broken trajectory, and the limits at a
point of an orbit and at a critical point), from the flow of an adapted pseudo-gradient of a Morse
function to any flow with a continuous strict Lyapunov function on a compact Hausdorff space with
isolated rest points. Where Tau Ceti uses a neighbourhood of a regular point free of critical
points, and Morse charts near a critical point, here the set of rest points is closed and the
estimates of `SymplecticGeometry/Dynamics/Flow/StrictLyapunov/Trapping.lean` hold for any such
flow.

When the rest points are moreover finitely many, the continuity controls the records near a record
`w₀`. For each rest point `q` that `w₀` misses, the point on the level of `q` stays away from
`q` near `w₀`, so near `w₀` a record passes only through rest points of `w₀`
(`Flow.eventually_brokenTrajectoryLevelPoint_eq_imp`). Two consecutive rest points of such a
record `w` are then rest points of `w₀`, so a set of levels that meets the interval between any
two rest points of `w₀` meets each component of `w`, and the points of `w` on these levels fix
`w` (`Flow.eventually_eq_of_forall_brokenTrajectoryLevelPoint_eq`). This last step follows the
proofs of Tau Ceti's private lemma `eq_of_morseLevelPoint_eq`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Face/Chart.lean`) and of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eq_of_morseLevelPoint_eq_corner`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Face/TwiceBroken.lean`) at Tau Ceti's commit
`ee9a02b7a0`, which treat records near a trajectory broken once and twice, for an adapted
pseudo-gradient; here the number of breaks is arbitrary and the components of `w` are found from
those of `w₀`. Tau Ceti has since replaced both lemmas by
`TauCeti.IsAdaptedPseudoGradient.eq_of_forall_morseLevelPoint_eq` and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isOpen_injOn_morseLevelPoint`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Face/Breaks.lean`), for any number of breaks.
These still ask for an adapted pseudo-gradient of a Morse function, and the second also for the
Morse–Smale condition; the statements here ask for neither.

## Main declarations

In the namespace `Flow`:

* `brokenTrajectoryLevelPoint φ f p r c w b`: the point on the level `b` of the broken trajectory
  from `p` to `r` recorded by `w`.
* `brokenTrajectoryLevelPoint_eq`: it is the point on that level of any broken trajectory recorded
  by `w`.
* `brokenTrajectoryLevelPoint_of_apply_le`, `brokenTrajectoryLevelPoint_of_le_apply`: it is `p`
  above `f p` and `r` below `f r`.
* `apply_brokenTrajectoryLevelPoint`, `brokenTrajectoryLevelPoint_apply_level`: it lies on the
  level `b`, and on a recorded level `c i` it is `w i`.
* `exists_brokenTrajectoryLevelPoint_eq`,
  `brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet`: it is a rest point of the chain or
  a point of one of its orbits, on the orbit between the rest points whose levels surround `b`.
* `brokenTrajectoryLevelPoint_mem_of_mem_trajectoryRecords`: for an unbroken record, it lies on a
  trajectory from `p` to `r`.
* `brokenTrajectoryLevelPoint_apply_flow`, `brokenTrajectoryLevelPoint_eq_of_eq`: a broken
  trajectory contains the orbit of each of its points that `φ` moves, so two records with the same
  point on a level, lying on a trajectory from `q₁` to `q₂`, agree on every level between `f q₂`
  and `f q₁`.
* `brokenTrajectoryLevelPoint_eq_of_forall_apply_flow`,
  `brokenTrajectoryLevelPoint_eq_of_mem_stableSet`,
  `brokenTrajectoryLevelPoint_eq_of_mem_unstableSet`,
  `brokenTrajectoryLevelPoint_eq_of_forall_apply_flow_of_mem_stableSet`,
  `brokenTrajectoryLevelPoint_eq_of_forall_apply_flow_of_mem_unstableSet`,
  `brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit`: a broken trajectory passes through each
  point `y` that `φ` moves, between the levels of the ends, at whose orbit's points on the recorded
  levels the record is; through each point whose stable or unstable set contains a point that it
  passes through, so through the ends of such an orbit between the levels of the ends; and so
  through every point of a chain of orbits that the record agrees with on the recorded
  levels, and through the rest points between them.
* `brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet_of_mem`: the points of a broken
  trajectory on the levels between `f q₂` and `f q₁` lie on a trajectory from `q₁` to `q₂` as soon
  as one of them does.
* `brokenTrajectoryLevelPoint_mem_iff_mem_trajectoryRecords`,
  `injOn_brokenTrajectoryLevelPoint_trajectoryRecords`: on a level strictly between `f r` and
  `f p`, the point of a broken trajectory lies on a trajectory from `p` to `r` exactly when the
  broken trajectory is unbroken, and it determines an unbroken trajectory.
* `apply_notMem_Ioo_of_brokenTrajectoryLevelPoint_eq`,
  `brokenTrajectoryLevelPoint_mem_stableSet_of_eq`,
  `brokenTrajectoryLevelPoint_mem_unstableSet_of_eq`: a broken trajectory through a rest point
  `q` meets no trajectory that crosses the level of `q`; so if no rest point through which it
  passes has its value between `f q` and a level, its point on that level lies in the stable set
  of `q` when the level is above `f q`, and in the unstable set of `q` when it is below.
* `mem_Icc_of_apply_brokenTrajectoryLevelPoint_ne`,
  `exists_apply_flow_eq_brokenTrajectoryLevelPoint`,
  `exists_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet`: a point that `φ` moves
  lies on a level between `f r` and `f p`, on one of the orbits of the broken trajectory, and on
  a trajectory between two of its rest points.
* `continuousOn_brokenTrajectoryLevelPoint`: for isolated rest points on a compact Hausdorff
  space, it is continuous in the record and the level together.
* `continuousOn_brokenTrajectoryLevelPoint_level`: on a fixed level, it is continuous in the
  record.
* `continuous_brokenTrajectoryLevelPoint`: for a fixed record, it is continuous in the level.
* `eventually_forall_brokenTrajectoryLevelPoint_mem`: for such a flow, records near a record `w₀`
  have their points on a compact set of levels in any open set that contains those of `w₀`.
* `eventually_brokenTrajectoryLevelPoint_eq_imp`,
  `eventually_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet`,
  `eventually_eq_of_forall_brokenTrajectoryLevelPoint_eq`: for finitely many rest points on a
  compact Hausdorff space, records near a record `w₀` pass only through rest points of `w₀`, cross
  the levels where `w₀` is moved on trajectories between rest points of `w₀`, and are fixed by
  their points on one level between any two rest points of `w₀`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Filter Set Topology

namespace Flow

variable {M : Type*} [TopologicalSpace M] [T2Space M] {φ : Flow ℝ M} {f : M → ℝ} {ι : Type*}

/-! ### Two broken trajectories with the same record -/

section TwoChains

variable {p r : M} {c : ι → ℝ} {w : ι → M} {k k' : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
  {x' : Fin (k' + 1) → M} {z' : Fin k' → M}

/-- **The orbits of a broken trajectory lie on every other broken trajectory with the same
record**, for a record on levels dense between the levels of its ends: each orbit meets a recorded
level. -/
private theorem mem_chain_apply_flow (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hx0 : x 0 = p) (hxk : x (Fin.last k) = r)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i)
    (hw' : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z' j) = w i) (j : Fin k) (t : ℝ) :
    (∃ l, x' l = φ t (z j)) ∨ ∃ j' t', φ t' (z' j') = φ t (z j) := by
  -- A recorded level between the values of `f` at times `1` and `0` on the orbit of `z j`.
  have hends := value_apply_flow_mem_Ioo_ends_of_chain hf hstrict hxne hz hx0 hxk j
  have hj := value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j
  obtain ⟨i, hi⟩ := TauCeti.exists_mem_Ioo_of_Ioo_subset_closure_range
    (strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict (hxne j) (hz j) zero_lt_one)
    fun b hb ↦ hdense ⟨(hends 1).1.trans hb.1, hb.2.trans (hends 0).2⟩
  obtain ⟨s, hs⟩ :=
    exists_apply_eq_of_mem_Ioo hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hz hw
    ⟨(hj 1).1.trans hi.1, hi.2.trans (hj 0).2⟩
  obtain ⟨-, j', s', hs'⟩ := hw' i
  refine Or.inr ⟨j', t - s + s', ?_⟩
  rw [map_add, hs', ← hs, ← map_add, sub_add_cancel]

/-- **The points of a broken trajectory lie on every other broken trajectory with the same
record**, for a record on levels dense between the levels of its ends. A rest point `x (j + 1)` of
the first chain is the limit of the orbit of `z j`, which is an orbit of the second chain. -/
theorem mem_chain_of_mem_chain (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hx0 : x 0 = p) (hxk : x (Fin.last k) = r)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) (hx'0 : x' 0 = p)
    (hx'c : ∀ j t, φ t (x' j) = x' j)
    (hz' : ∀ j : Fin k', z' j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ))
    (hw' : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z' j) = w i) {m : M}
    (hm : (∃ l, x l = m) ∨ ∃ j t, φ t (z j) = m) :
    (∃ l, x' l = m) ∨ ∃ j t, φ t (z' j) = m := by
  rcases hm with ⟨l, rfl⟩ | ⟨j, t, rfl⟩
  · induction l using Fin.cases with
    | zero => exact Or.inl ⟨0, hx'0.trans hx0.symm⟩
    | succ j =>
      have hzj := mem_chain_apply_flow (x' := x') hf hstrict hdense hx0 hxk hxne hz hw hw' j 0
      rw [map_zero_apply] at hzj
      rcases hzj with ⟨l', hl'⟩ | ⟨j', s, hs⟩
      · -- `z j` is not a rest point, since it joins two distinct rest points.
        have hfix : ∀ t, φ t (z j) = z j := fun t ↦ hl' ▸ hx'c l' t
        exact absurd (eq_of_mem_unstableSet_inter_stableSet_of_forall_eq hfix (hz j)) (hxne j)
      · have h' : z j ∈ φ.stableSet (x' j'.succ) :=
          hs ▸ (apply_mem_stableSet_iff φ s).2 (hz' j').2
        exact Or.inl ⟨j'.succ, eq_of_mem_stableSet_of_mem_stableSet h' (hz j).2⟩
  · exact mem_chain_apply_flow hf hstrict hdense hx0 hxk hxne hz hw hw' j t

end TwoChains

/-! ### The level points -/

section LevelPoint

variable {p r : M} {c : ι → ℝ}

variable (φ f) in
/-- `m` is the point on the level `a` of a broken trajectory from `p` to `r` recorded by `w`. -/
private def IsLevelPoint (p r : M) (c : ι → ℝ) (w : ι → M) (a : ℝ) (m : M) : Prop :=
  ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M), x 0 = p ∧ x (Fin.last k) = r ∧
    (∀ j t, φ t (x j) = x j) ∧ (∀ j : Fin k, x j.castSucc ≠ x j.succ) ∧
    (∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) ∧
    (∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) ∧
    ((∃ l, x l = m) ∨ ∃ j t, φ t (z j) = m) ∧ f m = a

variable {w : ι → M} {a : ℝ} {m : M}
  (hf : Continuous f) (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
include hf hstrict

omit [T2Space M] in
private theorem IsLevelPoint.mem_Icc (h : IsLevelPoint φ f p r c w a m) : a ∈ Icc (f r) (f p) := by
  obtain ⟨k, x, z, rfl, rfl, -, -, hz, -, hm, rfl⟩ := h
  exact value_mem_Icc_of_chain hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hz hm

/-- **The point on a level of a recorded broken trajectory is unique**, for a record on levels
dense between the levels of its ends. -/
private theorem IsLevelPoint.unique (hdense : Ioo (f r) (f p) ⊆ closure (range c)) {m' : M}
    (h : IsLevelPoint φ f p r c w a m) (h' : IsLevelPoint φ f p r c w a m') : m = m' := by
  obtain ⟨k, x, z, hx0, hxk, -, hxne, hz, hw, hm, rfl⟩ := h
  obtain ⟨k', x', z', hx'0, -, hx'c, hx'ne, hz', hw', hm', hfm'⟩ := h'
  exact eq_of_value_eq_of_chain hf hstrict hx'ne hz'
    (mem_chain_of_mem_chain hf hstrict hdense hx0 hxk hxne hz hw hx'0 hx'c hz' hw' hm) hm'
    hfm'.symm

omit hf hstrict

open Classical in
variable (φ f) in
/-- **The point on the level `b` of the broken trajectory from `p` to `r` recorded by `w`.** It is
`p` above the level of `p` and `r` below the level of `r`. For a record of a broken trajectory on
levels dense between `f r` and `f p`, it is the point of that broken trajectory on the level `b`
(`Flow.brokenTrajectoryLevelPoint_eq`); for other families `w` it is not meaningful. -/
noncomputable def brokenTrajectoryLevelPoint (p r : M) (c : ι → ℝ) (w : ι → M) (b : ℝ) : M :=
  if f p ≤ b then p else if b ≤ f r then r else
    if h : ∃ m, IsLevelPoint φ f p r c w b m then h.choose else p

omit [T2Space M] in
/-- Above the level of `p`, the point of a recorded broken trajectory is `p`. -/
theorem brokenTrajectoryLevelPoint_of_apply_le (h : f p ≤ a) :
    φ.brokenTrajectoryLevelPoint f p r c w a = p := by
  simp only [brokenTrajectoryLevelPoint, h, ↓reduceIte]

include hf hstrict

omit [T2Space M] in
/-- The point on a level of a recorded broken trajectory is a point of that broken trajectory, on
the level clamped between the levels of the ends. -/
private theorem isLevelPoint_brokenTrajectoryLevelPoint
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (a : ℝ) :
    IsLevelPoint φ f p r c w (max (f r) (min a (f p)))
      (φ.brokenTrajectoryLevelPoint f p r c w a) := by
  have hrp :=
    value_le_of_mem_brokenTrajectoryRecords hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hw
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := mem_brokenTrajectoryRecords.1 hw
  unfold brokenTrajectoryLevelPoint
  split_ifs with h₁ h₂ h₃
  · rw [min_eq_right h₁, max_eq_right hrp]
    exact ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec, Or.inl ⟨0, hx0⟩, rfl⟩
  · rw [min_eq_left (not_le.1 h₁).le, max_eq_left h₂]
    exact ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec, Or.inl ⟨_, hxk⟩, rfl⟩
  · rw [min_eq_left (not_le.1 h₁).le, max_eq_right (not_le.1 h₂).le]
    exact h₃.choose_spec
  · exfalso
    obtain ⟨m, hm, hfm⟩ := exists_value_eq_of_chain hf hz (a := a)
      ⟨hxk ▸ (not_le.1 h₂).le, hx0 ▸ (not_le.1 h₁).le⟩
    exact h₃ ⟨m, k, x, z, hx0, hxk, hxc, hxne, hz, hrec, hm, hfm⟩

omit [T2Space M] in
/-- Below the level of `r`, the point of a recorded broken trajectory is `r`. -/
theorem brokenTrajectoryLevelPoint_of_le_apply [T1Space M]
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (h : a ≤ f r) :
    φ.brokenTrajectoryLevelPoint f p r c w a = r := by
  by_cases hp : f p ≤ a
  · -- Then `f p = f r`, and the point is `p`, which is also the point on the level of `r`.
    have hrp :=
      value_le_of_mem_brokenTrajectoryRecords hf
        (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hw
    have h' := isLevelPoint_brokenTrajectoryLevelPoint hf hstrict hw a
    rw [min_eq_right hp, max_eq_right hrp] at h'
    obtain ⟨k, x, z, -, hxk, -, hxne, hz, -, hm, hfm⟩ := h'
    refine (eq_of_value_eq_of_chain hf hstrict hxne hz hm (Or.inl ⟨_, rfl⟩) ?_).trans hxk
    rw [hfm, hxk]
    exact le_antisymm (hp.trans h) hrp
  · simp only [brokenTrajectoryLevelPoint, hp, h, ↓reduceIte]

/-- **The point on a level of a recorded broken trajectory.** Let `w` record a broken trajectory
from `p` to `r`, through the chain `x` of rest points and the orbits of the points `z j`, on levels
dense between `f r` and `f p`. Then its point on the level of a point `m` of that broken trajectory
is `m`. -/
theorem brokenTrajectoryLevelPoint_eq (hdense : Ioo (f r) (f p) ⊆ closure (range c)) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hx0 : x 0 = p) (hxk : x (Fin.last k) = r)
    (hxc : ∀ j t, φ t (x j) = x j) (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i)
    (hm : (∃ l, x l = m) ∨ ∃ j t, φ t (z j) = m) :
    φ.brokenTrajectoryLevelPoint f p r c w (f m) = m := by
  have h : IsLevelPoint φ f p r c w (f m) m := ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hw, hm, rfl⟩
  have h' := isLevelPoint_brokenTrajectoryLevelPoint hf hstrict
    (mem_brokenTrajectoryRecords.2 ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hw⟩) (f m)
  rw [min_eq_left (h.mem_Icc hf hstrict).2, max_eq_right (h.mem_Icc hf hstrict).1] at h'
  exact h'.unique hf hstrict hdense h

omit [T2Space M] in
/-- The point on the level `a`, between the levels of the ends, of a recorded broken trajectory
lies on the level `a`. -/
theorem apply_brokenTrajectoryLevelPoint (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (hb : a ∈ Icc (f r) (f p)) : f (φ.brokenTrajectoryLevelPoint f p r c w a) = a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ :=
    isLevelPoint_brokenTrajectoryLevelPoint hf hstrict hw a
  rw [h, min_eq_left hb.2, max_eq_right hb.1]

omit [T2Space M] in
/-- **A level on which the flow moves the point of a recorded broken trajectory lies between the
levels of its ends.** Above `f p` and below `f r` that point is an end, which is a rest point. -/
theorem mem_Icc_of_apply_brokenTrajectoryLevelPoint_ne [T1Space M]
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a) :
    a ∈ Icc (f r) (f p) := by
  obtain ⟨s, hs⟩ := hmove
  by_contra ha
  rcases not_and_or.1 ha with h | h
  · rw [brokenTrajectoryLevelPoint_of_le_apply hf hstrict hw (not_le.1 h).le] at hs
    exact hs (apply_eq_of_mem_brokenTrajectoryRecords_right hw s)
  · rw [brokenTrajectoryLevelPoint_of_apply_le (not_le.1 h).le] at hs
    exact hs (apply_eq_of_mem_brokenTrajectoryRecords_left hw s)

/-- **On a recorded level, the point of a recorded broken trajectory is the recorded point**, for
a record on levels dense between `f r` and `f p`. -/
theorem brokenTrajectoryLevelPoint_apply_level (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (i : ι) :
    φ.brokenTrajectoryLevelPoint f p r c w (c i) = w i := by
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := mem_brokenTrajectoryRecords.1 hw
  rw [← (hrec i).1]
  exact brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hrec (Or.inr (hrec i).2)

/-- **The point on a level of a recorded broken trajectory lies on that broken trajectory.** Let
`w` record a broken trajectory from `p` to `r`, through the chain `x` of rest points and the orbits
of the points `z j`, on levels dense between `f r` and `f p`. Its point on each level is a rest
point of the chain or a point of one of the orbits. -/
theorem exists_brokenTrajectoryLevelPoint_eq (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} (hx0 : x 0 = p) (hxk : x (Fin.last k) = r)
    (hxc : ∀ j t, φ t (x j) = x j) (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) :
    (∃ l, x l = φ.brokenTrajectoryLevelPoint f p r c w a) ∨
      ∃ j t, φ t (z j) = φ.brokenTrajectoryLevelPoint f p r c w a := by
  by_cases hp : f p ≤ a
  · exact Or.inl ⟨0, hx0.trans (brokenTrajectoryLevelPoint_of_apply_le hp).symm⟩
  by_cases hr : a ≤ f r
  · exact Or.inl ⟨Fin.last k, hxk.trans (brokenTrajectoryLevelPoint_of_le_apply hf hstrict
      (mem_brokenTrajectoryRecords.2 ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hw⟩) hr).symm⟩
  push Not at hp hr
  subst hx0 hxk
  obtain ⟨m, hm, rfl⟩ := exists_value_eq_of_chain hf hz ⟨hr.le, hp.le⟩
  rw [brokenTrajectoryLevelPoint_eq hf hstrict hdense rfl rfl hxc hxne hz hw hm]
  exact hm

/-- **The point on a level crossed by one orbit of a broken trajectory lies on that orbit.** Let
`w` record a broken trajectory from `p` to `r`, through the chain `x` of rest points and the orbits
of the points `z j`, on levels dense between `f r` and `f p`. Its point on a level `b` strictly
between `f (x (j + 1))` and `f (x j)` lies on a trajectory from `x j` to `x (j + 1)`, on the level
`b`. -/
theorem brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) {k : ℕ} {x : Fin (k + 1) → M}
    {z : Fin k → M} (hx0 : x 0 = p) (hxk : x (Fin.last k) = r) (hxc : ∀ j t, φ t (x j) = x j)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) {j : Fin k}
    (ha : a ∈ Ioo (f (x j.succ)) (f (x j.castSucc))) :
    φ.brokenTrajectoryLevelPoint f p r c w a ∈
      φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ) ∩ f ⁻¹' {a} := by
  obtain ⟨t, rfl⟩ := hf.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hz j) ⟨ha.1, ha.2⟩
  rw [brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hw
    (Or.inr ⟨j, t, rfl⟩)]
  exact ⟨isInvariant_unstableSet_inter_stableSet φ _ _ t (hz j), rfl⟩

/-- On the record of an unbroken trajectory from `p` to `r`, on levels dense between `f r` and
`f p`, the point on each level strictly between `f r` and `f p` lies on a trajectory from `p` to
`r`. -/
theorem brokenTrajectoryLevelPoint_mem_of_mem_trajectoryRecords
    (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hw : w ∈ φ.trajectoryRecords f p r c) (ha : a ∈ Ioo (f r) (f p)) :
    φ.brokenTrajectoryLevelPoint f p r c w a ∈ φ.unstableSet p ∩ φ.stableSet r := by
  have hpr : p ≠ r := ne_of_apply_ne f (ha.1.trans ha.2).ne'
  obtain ⟨y, hy, hwy⟩ := mem_trajectoryRecords.1 hw
  have hxc := fixed_of_chain (x := ![p, r]) (z := ![y]) fun j ↦ by fin_cases j; exact hy
  exact (brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet (k := 1) (x := ![p, r])
    (z := ![y]) hf hstrict hdense rfl rfl hxc (fun j ↦ by fin_cases j; exact hpr)
    (fun j ↦ by fin_cases j; exact hy) (fun i ↦ ⟨(hwy i).1, 0, (hwy i).2⟩) (j := 0) ha).1

/-- **A point of a recorded broken trajectory that the flow moves lies on one of its orbits.** Let
`w` record a broken trajectory from `p` to `r`, through the chain `x` of rest points and the orbits
of the points `z j`, on levels dense between `f r` and `f p`. If `φ` moves its point on the level
`a`, then that point is `φ t (z j)` for some `j` and `t`. -/
theorem exists_apply_flow_eq_brokenTrajectoryLevelPoint
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) {k : ℕ} {x : Fin (k + 1) → M}
    {z : Fin k → M} (hx0 : x 0 = p) (hxk : x (Fin.last k) = r) (hxc : ∀ j t, φ t (x j) = x j)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i)
    (hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a) :
    ∃ j t, φ t (z j) = φ.brokenTrajectoryLevelPoint f p r c w a := by
  obtain ⟨s, hs⟩ := hmove
  rcases exists_brokenTrajectoryLevelPoint_eq (a := a) hf hstrict hdense hx0 hxk hxc hxne hz
      hw with ⟨l, hl⟩ | h
  · exact absurd (hl ▸ hxc l s) (hl ▸ hs)
  · exact h

/-- **A broken trajectory contains the whole orbit of each of its points that the flow moves.**
If `w` records a broken trajectory on levels dense between `f r` and `f p`, and `φ` moves its
point on the level `a`, then for every time `t` the point of the broken trajectory on the level of
the image of that point at time `t` is that image. -/
theorem brokenTrajectoryLevelPoint_apply_flow (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a) (t : ℝ) :
    φ.brokenTrajectoryLevelPoint f p r c w (f (φ t (φ.brokenTrajectoryLevelPoint f p r c w a))) =
      φ t (φ.brokenTrajectoryLevelPoint f p r c w a) := by
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := mem_brokenTrajectoryRecords.1 hw
  obtain ⟨j, s', hs'⟩ := exists_apply_flow_eq_brokenTrajectoryLevelPoint hf hstrict hdense hx0 hxk
    hxc hxne hz hrec hmove
  rw [← hs', ← map_add]
  exact brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hrec
    (Or.inr ⟨j, t + s', rfl⟩)

/-- **A broken trajectory contains every orbit that it records where that orbit meets the
levels.** Let `w` record a broken trajectory from `p` to `r`, with `f r < f p`, on levels dense
between `f r` and `f p`, and let `y` be a point that `φ` moves with `f y ∈ [f r, f p]`. If `w i` is
the point `φ t y` whenever `f (φ t y)` is the recorded level `c i`, then the point of the broken
trajectory on the level of `y` is `y`. -/
theorem brokenTrajectoryLevelPoint_eq_of_forall_apply_flow
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (hrp : f r < f p) {y : M} (hmove : ∃ s, φ s y ≠ y) (hy : f y ∈ Icc (f r) (f p))
    (hrec : ∀ i t, f (φ t y) = c i → w i = φ t y) :
    φ.brokenTrajectoryLevelPoint f p r c w (f y) = y := by
  have hanti := hstrict y hmove
  have h₁ : f (φ 1 y) < f y := by simpa using hanti zero_lt_one
  have h₂ : f y < f (φ (-1) y) := by simpa using hanti (show (-1 : ℝ) < 0 by norm_num)
  -- A recorded level close to `f y`, which the orbit of `y` meets at a time `t ∈ [-1, 1]`.
  obtain ⟨i, hi⟩ := TauCeti.exists_mem_Ioo_of_Ioo_subset_closure_range
    (a := max (f r) (f (φ 1 y))) (b := min (f p) (f (φ (-1) y)))
    (max_lt (lt_min hrp (hy.1.trans_lt h₂)) (lt_min (h₁.trans_le hy.2) (h₁.trans h₂)))
    ((Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)).trans hdense)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
    (hf.comp (φ.continuous_eval_const y)).continuousOn
    ⟨(max_lt_iff.1 hi.1).2.le, (lt_min_iff.1 hi.2).2.le⟩
  have hL := brokenTrajectoryLevelPoint_apply_level hf hstrict hdense hw i
  rw [hrec i t ht] at hL
  have hm : ∃ s, φ s (φ t y) ≠ φ t y := by simpa [← mem_periods] using hmove
  have := brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw (hL ▸ hm) (-t)
  rwa [hL, Flow.map_neg_apply_map] at this

/-- **A point of a recorded broken trajectory that the flow moves lies on a trajectory between two
of its rest points.** If `w` records a broken trajectory from `p` to `r` on levels dense between
`f r` and `f p`, and `φ` moves its point on the level `a`, then that point lies in
`W^u(q₁) ∩ W^s(q₂) ∩ {f = a}` for two distinct rest points `q₁` and `q₂` that are the points of the
broken trajectory on their own levels. -/
theorem exists_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a) :
    ∃ q₁ q₂, q₁ ≠ q₂ ∧ (∀ t, φ t q₁ = q₁) ∧ (∀ t, φ t q₂ = q₂) ∧
      φ.brokenTrajectoryLevelPoint f p r c w (f q₁) = q₁ ∧
      φ.brokenTrajectoryLevelPoint f p r c w (f q₂) = q₂ ∧
      φ.brokenTrajectoryLevelPoint f p r c w a ∈
        φ.unstableSet q₁ ∩ φ.stableSet q₂ ∩ f ⁻¹' {a} := by
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := mem_brokenTrajectoryRecords.1 hw
  obtain ⟨j, t, ht⟩ := exists_apply_flow_eq_brokenTrajectoryLevelPoint hf hstrict hdense hx0 hxk
    hxc hxne hz hrec hmove
  refine ⟨_, _, hxne j, hxc _, hxc _,
    brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hrec (Or.inl ⟨_, rfl⟩),
    brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hrec (Or.inl ⟨_, rfl⟩),
    ⟨?_, apply_brokenTrajectoryLevelPoint hf hstrict hw
      (mem_Icc_of_apply_brokenTrajectoryLevelPoint_ne hf hstrict hw hmove)⟩⟩
  rw [← ht]
  exact isInvariant_unstableSet_inter_stableSet φ _ _ t (hz j)

/-- **A broken trajectory through a point of the stable set of `q` passes through `q`.** If `w`
records a broken trajectory on levels dense between `f r` and `f p`, its point on the level of a
point `y` is `y`, and `y` lies in the stable set of `q`, then its point on the level of `q` is
`q`. -/
theorem brokenTrajectoryLevelPoint_eq_of_mem_stableSet
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    {y q : M} (hy : φ.brokenTrajectoryLevelPoint f p r c w (f y) = y)
    (hyq : y ∈ φ.stableSet q) : φ.brokenTrajectoryLevelPoint f p r c w (f q) = q := by
  by_cases hmove : ∃ s, φ s y ≠ y
  · obtain ⟨q₁, q₂, -, -, -, -, hL₂, hm⟩ :=
      exists_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet (a := f y) hf hstrict
        hdense hw (by rwa [hy])
    rw [hy] at hm
    obtain rfl : q = q₂ := eq_of_mem_stableSet_of_mem_stableSet hyq hm.1.2
    exact hL₂
  · push Not at hmove
    rwa [← eq_of_mem_stableSet hmove hyq]

/-- **A broken trajectory through a point of the unstable set of `q` passes through `q`.** If `w`
records a broken trajectory on levels dense between `f r` and `f p`, its point on the level of a
point `y` is `y`, and `y` lies in the unstable set of `q`, then its point on the level of `q` is
`q`. -/
theorem brokenTrajectoryLevelPoint_eq_of_mem_unstableSet
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    {y q : M} (hy : φ.brokenTrajectoryLevelPoint f p r c w (f y) = y)
    (hyq : y ∈ φ.unstableSet q) : φ.brokenTrajectoryLevelPoint f p r c w (f q) = q := by
  by_cases hmove : ∃ s, φ s y ≠ y
  · obtain ⟨q₁, q₂, -, -, -, hL₁, -, hm⟩ :=
      exists_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet (a := f y) hf hstrict
        hdense hw (by rwa [hy])
    rw [hy] at hm
    obtain rfl : q = q₁ :=
      by_contra fun hne ↦ disjoint_left.1 (disjoint_unstableSet hne) hyq hm.1.1
    exact hL₁
  · push Not at hmove
    rwa [← eq_of_mem_unstableSet hmove hyq]

/-- **A broken trajectory that records an orbit out of `q` passes through `q`.** Let `w` record a
broken trajectory from `p` to `r`, on levels dense between `f r` and `f p`, and let `y` be a
point that `φ` moves in the unstable set of `q`, with `f r < f q ≤ f p`. If `w i` is the point
`φ t y` whenever `f (φ t y)` is the recorded level `c i`, then the point of the broken
trajectory on the level of `q` is `q`. -/
theorem brokenTrajectoryLevelPoint_eq_of_forall_apply_flow_of_mem_unstableSet
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    {y q : M} (hmove : ∃ s, φ s y ≠ y) (hyq : y ∈ φ.unstableSet q)
    (hrq : f r < f q) (hqp : f q ≤ f p) (hrec : ∀ i t, f (φ t y) = c i → w i = φ t y) :
    φ.brokenTrajectoryLevelPoint f p r c w (f q) = q := by
  have hlim := (hf.tendsto q).comp (mem_unstableSet.1 hyq)
  obtain ⟨s, hs⟩ := (hlim.eventually (lt_mem_nhds hrq)).exists
  have hlt : f (φ s y) < f q := (hstrict y hmove).gt_of_tendsto hlim s
  refine brokenTrajectoryLevelPoint_eq_of_mem_unstableSet hf hstrict hdense hw ?_
    (isInvariant_unstableSet φ _ s hyq)
  refine brokenTrajectoryLevelPoint_eq_of_forall_apply_flow hf hstrict hdense hw
    (hrq.trans_le hqp) (by simpa [← mem_periods] using hmove) ⟨hs.le, hlt.le.trans hqp⟩
    fun i t ht ↦ ?_
  rw [← Flow.map_add] at ht ⊢
  exact hrec i _ ht

/-- **A broken trajectory that records an orbit into `q` passes through `q`.** Let `w` record a
broken trajectory from `p` to `r`, on levels dense between `f r` and `f p`, and let `y` be a
point that `φ` moves in the stable set of `q`, with `f r ≤ f q < f p`. If `w i` is the point
`φ t y` whenever `f (φ t y)` is the recorded level `c i`, then the point of the broken
trajectory on the level of `q` is `q`. -/
theorem brokenTrajectoryLevelPoint_eq_of_forall_apply_flow_of_mem_stableSet
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    {y q : M} (hmove : ∃ s, φ s y ≠ y) (hyq : y ∈ φ.stableSet q)
    (hrq : f r ≤ f q) (hqp : f q < f p) (hrec : ∀ i t, f (φ t y) = c i → w i = φ t y) :
    φ.brokenTrajectoryLevelPoint f p r c w (f q) = q := by
  have hlim := (hf.tendsto q).comp (mem_stableSet.1 hyq)
  obtain ⟨s, hs⟩ := (hlim.eventually (gt_mem_nhds hqp)).exists
  have hlt : f q < f (φ s y) := (hstrict y hmove).lt_of_tendsto hlim s
  refine brokenTrajectoryLevelPoint_eq_of_mem_stableSet hf hstrict hdense hw ?_
    (isInvariant_stableSet φ _ s hyq)
  refine brokenTrajectoryLevelPoint_eq_of_forall_apply_flow hf hstrict hdense hw
    (hrq.trans_lt hqp) (by simpa [← mem_periods] using hmove) ⟨hrq.trans hlt.le, hs.le⟩
    fun i t ht ↦ ?_
  rw [← Flow.map_add] at ht ⊢
  exact hrec i _ ht

/-- **A broken trajectory that records a chain of orbits passes through each of their points.**
Let `w` record a broken trajectory from `p` to `r`, with `f r < f p`, on levels dense between
`f r` and `f p`. Let `q 0, …, q n` be points with `q j ≠ q (j + 1)`, joined by the orbits of
points `x j` from `q j` to `q (j + 1)`, with the orbit of a point `z₀` running into `q 0` before
them and the orbit of a point `zₙ` coming out of `q n` after them. Let `p` be `q 0` or a point
that `z₀` comes from, and `r` be `q n` or a point that `zₙ` runs into. If `w i` is the point of
these orbits on each recorded level `c i` that they meet, then the point of the broken trajectory
on the level of each point `m` of these orbits, and of each `q l`, with `f m ∈ [f r, f p]`, is
`m`. -/
theorem brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (hrp : f r < f p) {n : ℕ} {q : Fin (n + 1) → M} {z₀ zₙ : M} {x : Fin n → M}
    (hqne : ∀ j : Fin n, q j.castSucc ≠ q j.succ) (hz₀ : z₀ ∈ φ.stableSet (q 0))
    (hx : ∀ j, x j ∈ φ.unstableSet (q j.castSucc) ∩ φ.stableSet (q j.succ))
    (hzₙ : zₙ ∈ φ.unstableSet (q (Fin.last n))) (hp : p = q 0 ∨ z₀ ∈ φ.unstableSet p)
    (hr : r = q (Fin.last n) ∨ zₙ ∈ φ.stableSet r)
    (hrec : ∀ i m, (m ∈ φ.orbit z₀ ∨ (∃ j, m ∈ φ.orbit (x j)) ∨ m ∈ φ.orbit zₙ) → f m = c i →
      w i = m)
    {m : M} (hm : m ∈ φ.orbit z₀ ∨ (∃ j, m ∈ φ.orbit (x j)) ∨ m ∈ φ.orbit zₙ ∨ ∃ l, q l = m)
    (hfm : f m ∈ Icc (f r) (f p)) :
    φ.brokenTrajectoryLevelPoint f p r c w (f m) = m := by
  set L := φ.brokenTrajectoryLevelPoint f p r c w
  -- The record follows the orbit of each of `z₀`, `x j` and `zₙ`.
  have hrec₀ : ∀ i t, f (φ t z₀) = c i → w i = φ t z₀ := fun i t ↦
    hrec i _ (Or.inl (isInvariant_orbit _ _ t (mem_orbit_self _ _)))
  have hrecx : ∀ j i t, f (φ t (x j)) = c i → w i = φ t (x j) := fun j i t ↦
    hrec i _ (Or.inr (Or.inl ⟨j, isInvariant_orbit _ _ t (mem_orbit_self _ _)⟩))
  have hrecₙ : ∀ i t, f (φ t zₙ) = c i → w i = φ t zₙ := fun i t ↦
    hrec i _ (Or.inr (Or.inr (isInvariant_orbit _ _ t (mem_orbit_self _ _))))
  -- A point `x j` is moved, since its ends differ.
  have hxmove : ∀ j, ∃ s, φ s (x j) ≠ x j := fun j ↦
    exists_apply_ne_of_mem_unstableSet_inter_stableSet_of_ne (hx j) (hqne j)
  -- The rest points `q l`.
  have hq : ∀ l, f (q l) ∈ Icc (f r) (f p) → L (f (q l)) = q l := by
    intro l hl
    rcases hl.1.lt_or_eq with hlt | heq
    · -- Above `f r`, use the orbit out of `q l`.
      induction l using Fin.lastCases with
      | last =>
        by_cases hzₙm : ∃ s, φ s zₙ ≠ zₙ
        · exact brokenTrajectoryLevelPoint_eq_of_forall_apply_flow_of_mem_unstableSet hf hstrict
            hdense hw hzₙm hzₙ hlt hl.2 hrecₙ
        · push Not at hzₙm
          have h := eq_of_mem_unstableSet hzₙm hzₙ
          rcases hr with rfl | hr
          · exact absurd hlt (lt_irrefl _)
          · exact absurd hlt (by rw [← h, ← eq_of_mem_stableSet hzₙm hr]; exact lt_irrefl _)
      | cast j =>
        exact brokenTrajectoryLevelPoint_eq_of_forall_apply_flow_of_mem_unstableSet hf hstrict
          hdense hw (hxmove j) (hx j).1 hlt hl.2 (hrecx j)
    · -- On the level `f r`, below `f p`, use the orbit into `q l`.
      have hlt : f (q l) < f p := heq ▸ hrp
      induction l using Fin.cases with
      | zero =>
        by_cases hz₀m : ∃ s, φ s z₀ ≠ z₀
        · exact brokenTrajectoryLevelPoint_eq_of_forall_apply_flow_of_mem_stableSet hf hstrict
            hdense hw hz₀m hz₀ hl.1 hlt hrec₀
        · push Not at hz₀m
          have h := eq_of_mem_stableSet hz₀m hz₀
          rcases hp with rfl | hp
          · exact absurd hlt (lt_irrefl _)
          · exact absurd hlt (by rw [← h, ← eq_of_mem_unstableSet hz₀m hp]; exact lt_irrefl _)
      | succ j =>
        exact brokenTrajectoryLevelPoint_eq_of_forall_apply_flow_of_mem_stableSet hf hstrict
          hdense hw (hxmove j) (hx j).2 hl.1 hlt (hrecx j)
  -- A point of the orbits that `φ` moves, between the levels of the ends.
  have hmoved : (m ∈ φ.orbit z₀ ∨ (∃ j, m ∈ φ.orbit (x j)) ∨ m ∈ φ.orbit zₙ) →
      (∃ s, φ s m ≠ m) → L (f m) = m := fun hO hmm ↦
    brokenTrajectoryLevelPoint_eq_of_forall_apply_flow hf hstrict hdense hw hrp hmm hfm
      fun i t ↦ hrec i _ (by
        rcases hO with hO | ⟨j, hO⟩ | hO
        · exact Or.inl (isInvariant_orbit _ _ t hO)
        · exact Or.inr (Or.inl ⟨j, isInvariant_orbit _ _ t hO⟩)
        · exact Or.inr (Or.inr (isInvariant_orbit _ _ t hO)))
  rcases hm with hm₀ | ⟨j, hmx⟩ | hmₙ | ⟨l, rfl⟩
  · by_cases hmm : ∃ s, φ s m ≠ m
    · exact hmoved (Or.inl hm₀) hmm
    push Not at hmm
    obtain ⟨t, rfl⟩ := hm₀
    rw [eq_of_mem_stableSet hmm (isInvariant_stableSet φ _ t hz₀)] at hfm ⊢
    exact hq 0 hfm
  · by_cases hmm : ∃ s, φ s m ≠ m
    · exact hmoved (Or.inr (Or.inl ⟨j, hmx⟩)) hmm
    push Not at hmm
    obtain ⟨t, rfl⟩ := hmx
    rw [eq_of_mem_stableSet hmm (isInvariant_stableSet φ _ t (hx j).2)] at hfm ⊢
    exact hq _ hfm
  · by_cases hmm : ∃ s, φ s m ≠ m
    · exact hmoved (Or.inr (Or.inr hmₙ)) hmm
    push Not at hmm
    obtain ⟨t, rfl⟩ := hmₙ
    rw [eq_of_mem_unstableSet hmm (isInvariant_unstableSet φ _ t hzₙ)] at hfm ⊢
    exact hq _ hfm
  · exact hq l hfm

/-- **A broken trajectory follows each of its trajectories between their ends.** If the point on
the level `a` of a recorded broken trajectory from `p` to `r`, on levels dense between `f r` and
`f p`, lies on a trajectory from `q₁` to `q₂`, then so does its point on every level `b`
strictly between `f q₂` and `f q₁`. -/
theorem brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet_of_mem
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    {q₁ q₂ : M}
    (hm : φ.brokenTrajectoryLevelPoint f p r c w a ∈ φ.unstableSet q₁ ∩ φ.stableSet q₂) {b : ℝ}
    (hb : b ∈ Ioo (f q₂) (f q₁)) :
    φ.brokenTrajectoryLevelPoint f p r c w b ∈
      φ.unstableSet q₁ ∩ φ.stableSet q₂ ∩ f ⁻¹' {b} := by
  have hq : q₁ ≠ q₂ := ne_of_apply_ne f (hb.1.trans hb.2).ne'
  have hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a :=
    exists_apply_ne_of_mem_unstableSet_inter_stableSet_of_ne hm hq
  obtain ⟨t, rfl⟩ := hf.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet hm
    ⟨hb.1, hb.2⟩
  rw [brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw hmove]
  exact ⟨isInvariant_unstableSet_inter_stableSet φ _ _ t hm, rfl⟩

/-- **A broken trajectory resting at `q` meets no trajectory across the level of `q`.** Let `q` be
a rest point that is the point of a recorded broken trajectory from `p` to `r`, on levels dense
between `f r` and `f p`, on its own level. If the point of the broken trajectory on a level `a`
lies on a trajectory from `q₁` to `q₂`, then `f q` is not strictly between `f q₂` and
`f q₁`. -/
theorem apply_notMem_Ioo_of_brokenTrajectoryLevelPoint_eq
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    {q q₁ q₂ : M} (hqfix : ∀ t, φ t q = q)
    (hwq : φ.brokenTrajectoryLevelPoint f p r c w (f q) = q)
    (hm : φ.brokenTrajectoryLevelPoint f p r c w a ∈ φ.unstableSet q₁ ∩ φ.stableSet q₂) :
    f q ∉ Ioo (f q₂) (f q₁) := by
  intro hq
  have hs := (brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet_of_mem hf hstrict hdense
    hw hm hq).1
  rw [hwq] at hs
  exact ne_of_apply_ne f (hq.1.trans hq.2).ne'
    (eq_of_mem_unstableSet_inter_stableSet_of_forall_eq hqfix hs)

/-- **Above a rest point at which it breaks, a broken trajectory runs into that point.** Let `q`
be a rest point that is the point of a recorded broken trajectory from `p` to `r`, on levels
dense between `f r` and `f p`, on its own level, and `a ∈ [f r, f p]` a level above `f q` such
that no rest point through which the broken trajectory passes has its value in `(f q, a]`. Then
the point of the broken trajectory on the level `a` lies in the stable set of `q`. -/
theorem brokenTrajectoryLevelPoint_mem_stableSet_of_eq
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    {q : M} (hqfix : ∀ t, φ t q = q) (hwq : φ.brokenTrajectoryLevelPoint f p r c w (f q) = q)
    (ha : a ∈ Icc (f r) (f p)) (hqa : f q < a)
    (hnone : ∀ q', (∀ t, φ t q' = q') → φ.brokenTrajectoryLevelPoint f p r c w (f q') = q' →
      f q' ∉ Ioc (f q) a) :
    φ.brokenTrajectoryLevelPoint f p r c w a ∈ φ.stableSet q := by
  have hfa := apply_brokenTrajectoryLevelPoint hf hstrict hw ha
  have hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a := by
    by_contra! hfix
    exact hnone _ hfix (by rw [hfa]) (by rw [hfa]; exact ⟨hqa, le_rfl⟩)
  obtain ⟨q₁, q₂, hne, -, hq₂, -, hL₂, hm, -⟩ :=
    exists_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet hf hstrict hdense hw hmove
  have hlt := mem_Ioo_of_mem_unstableSet_inter_stableSet hstrict hf.continuousAt hf.continuousAt
    hne hm
  rw [hfa] at hlt
  have hle : f q ≤ f q₂ := not_lt.1 fun h ↦
    apply_notMem_Ioo_of_brokenTrajectoryLevelPoint_eq hf hstrict hdense hw hqfix hwq hm
      ⟨h, hqa.trans hlt.2⟩
  have h₂ : f q₂ = f q := by_contra fun h ↦ hnone q₂ hq₂ hL₂ ⟨hle.lt_of_ne' h, hlt.1.le⟩
  rw [← hL₂, h₂, hwq] at hm
  exact hm.2

/-- **Below a rest point at which it breaks, a broken trajectory comes from that point.** Let `q`
be a rest point that is the point of a recorded broken trajectory from `p` to `r`, on levels
dense between `f r` and `f p`, on its own level, and `b ∈ [f r, f p]` a level below `f q` such
that no rest point through which the broken trajectory passes has its value in `[b, f q)`. Then
the point of the broken trajectory on the level `b` lies in the unstable set of `q`. -/
theorem brokenTrajectoryLevelPoint_mem_unstableSet_of_eq {b : ℝ}
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    {q : M} (hqfix : ∀ t, φ t q = q) (hwq : φ.brokenTrajectoryLevelPoint f p r c w (f q) = q)
    (hb : b ∈ Icc (f r) (f p)) (hbq : b < f q)
    (hnone : ∀ q', (∀ t, φ t q' = q') → φ.brokenTrajectoryLevelPoint f p r c w (f q') = q' →
      f q' ∉ Ico b (f q)) :
    φ.brokenTrajectoryLevelPoint f p r c w b ∈ φ.unstableSet q := by
  have hfb := apply_brokenTrajectoryLevelPoint hf hstrict hw hb
  have hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w b) ≠
      φ.brokenTrajectoryLevelPoint f p r c w b := by
    by_contra! hfix
    exact hnone _ hfix (by rw [hfb]) (by rw [hfb]; exact ⟨le_rfl, hbq⟩)
  obtain ⟨q₁, q₂, hne, hq₁, -, hL₁, -, hm, -⟩ :=
    exists_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet hf hstrict hdense hw hmove
  have hlt := mem_Ioo_of_mem_unstableSet_inter_stableSet hstrict hf.continuousAt hf.continuousAt
    hne hm
  rw [hfb] at hlt
  have hle : f q₁ ≤ f q := not_lt.1 fun h ↦
    apply_notMem_Ioo_of_brokenTrajectoryLevelPoint_eq hf hstrict hdense hw hqfix hwq hm
      ⟨hlt.1.trans hbq, h⟩
  have h₁ : f q₁ = f q := by_contra fun h ↦ hnone q₁ hq₁ hL₁ ⟨hlt.2.le, hle.lt_of_ne h⟩
  rw [← hL₁, h₁, hwq] at hm
  exact hm.1

/-- **Records with the same point on a trajectory agree along it.** Two records of broken
trajectories from `p` to `r`, on levels dense between `f r` and `f p`, with the same point on the
level `a`, where that point lies on a trajectory from `q₁` to `q₂`, have the same points on
every level strictly between `f q₂` and `f q₁`. -/
theorem brokenTrajectoryLevelPoint_eq_of_eq {w' : ι → M}
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (hw' : w' ∈ φ.brokenTrajectoryRecords f p r c)
    (heq : φ.brokenTrajectoryLevelPoint f p r c w a = φ.brokenTrajectoryLevelPoint f p r c w' a)
    {q₁ q₂ : M}
    (hm : φ.brokenTrajectoryLevelPoint f p r c w a ∈ φ.unstableSet q₁ ∩ φ.stableSet q₂) {b : ℝ}
    (hb : b ∈ Ioo (f q₂) (f q₁)) :
    φ.brokenTrajectoryLevelPoint f p r c w b = φ.brokenTrajectoryLevelPoint f p r c w' b := by
  have hq : q₁ ≠ q₂ := ne_of_apply_ne f (hb.1.trans hb.2).ne'
  have hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a :=
    exists_apply_ne_of_mem_unstableSet_inter_stableSet_of_ne hm hq
  obtain ⟨t, rfl⟩ := hf.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet hm
    ⟨hb.1, hb.2⟩
  rw [brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw hmove, heq,
    brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw' (heq ▸ hmove)]

/-- **A broken trajectory whose point on a level lies on a trajectory between its ends is
unbroken.** Let `w` record a broken trajectory from `p` to `r ≠ p`, on levels dense between `f r`
and `f p`. If its point on some level lies in `W^u(p) ∩ W^s(r)`, then `w` is the record of the
trajectory from `p` to `r` through that point. -/
theorem mem_trajectoryRecords_of_brokenTrajectoryLevelPoint_mem
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (hpr : p ≠ r)
    (hm : φ.brokenTrajectoryLevelPoint f p r c w a ∈ φ.unstableSet p ∩ φ.stableSet r) :
    w ∈ φ.trajectoryRecords f p r c := by
  have hmove := exists_apply_ne_of_mem_unstableSet_inter_stableSet_of_ne hm hpr
  refine mem_trajectoryRecords.2
    ⟨_, hm, fun i ↦ ⟨value_apply_eq_of_mem_brokenTrajectoryRecords hw i, ?_⟩⟩
  obtain ⟨t, ht⟩ := hf.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet hm
    (level_mem_Ioo_of_mem_brokenTrajectoryRecords hf hstrict hw i)
  refine ⟨t, ?_⟩
  rw [← brokenTrajectoryLevelPoint_apply_level hf hstrict hdense hw i, ← ht,
    brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw hmove]

/-- **The unbroken records are those whose point on a level lies on a trajectory between the
ends.** Let `w` record a broken trajectory from `p` to `r`, on levels dense between `f r` and
`f p`, and let `a` be a level strictly between `f r` and `f p`. The point of `w` on the level `a`
lies in `W^u(p) ∩ W^s(r)` exactly when `w` is the record of a trajectory from `p` to `r`. -/
theorem brokenTrajectoryLevelPoint_mem_iff_mem_trajectoryRecords
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (ha : a ∈ Ioo (f r) (f p)) :
    φ.brokenTrajectoryLevelPoint f p r c w a ∈ φ.unstableSet p ∩ φ.stableSet r ↔
      w ∈ φ.trajectoryRecords f p r c :=
  ⟨mem_trajectoryRecords_of_brokenTrajectoryLevelPoint_mem hf hstrict hdense hw
      (ne_of_apply_ne f (ha.1.trans ha.2).ne'),
    fun h ↦ brokenTrajectoryLevelPoint_mem_of_mem_trajectoryRecords hf hstrict hdense h ha⟩

/-- **An unbroken record is determined by its point on one level.** On the records of
trajectories from `p` to `r`, on levels dense between `f r` and `f p`, the point on a level `a`
strictly between `f r` and `f p` is injective. -/
theorem injOn_brokenTrajectoryLevelPoint_trajectoryRecords
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (ha : a ∈ Ioo (f r) (f p)) :
    InjOn (fun w ↦ φ.brokenTrajectoryLevelPoint f p r c w a) (φ.trajectoryRecords f p r c) := by
  have hpr : p ≠ r := ne_of_apply_ne f (ha.1.trans ha.2).ne'
  have hsub : ∀ {w}, w ∈ φ.trajectoryRecords f p r c → w ∈ φ.brokenTrajectoryRecords f p r c :=
    fun {w} hw ↦ by
      obtain ⟨y, hy, -⟩ := mem_trajectoryRecords.1 hw
      exact trajectoryRecords_subset_brokenTrajectoryRecords (fixed_of_mem_unstableSet hy.1)
        (fixed_of_mem_stableSet hy.2) hpr c hw
  intro w hw w' hw' heq
  funext i
  rw [← brokenTrajectoryLevelPoint_apply_level hf hstrict hdense (hsub hw) i,
    ← brokenTrajectoryLevelPoint_apply_level hf hstrict hdense (hsub hw') i]
  exact brokenTrajectoryLevelPoint_eq_of_eq hf hstrict hdense (hsub hw) (hsub hw') heq
    (brokenTrajectoryLevelPoint_mem_of_mem_trajectoryRecords hf hstrict hdense hw ha)
    (level_mem_Ioo_of_mem_brokenTrajectoryRecords hf hstrict (hsub hw) i)

end LevelPoint

/-! ### Going along a broken trajectory -/

section Chain

variable {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} (hf : Continuous f)
  (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
  (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
  (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
include hf hstrict hxne hz

/-- **Going down a broken trajectory.** A point `m` of a broken trajectory below a point `u` of the
orbit of `z j` is either on the forward orbit of `u`, or at most at the level of the end
`x (j + 1)` of that orbit. -/
private theorem chain_forward {j : Fin k} {s : ℝ} {m : M}
    (hm : (∃ l, x l = m) ∨ ∃ j t, φ t (z j) = m) (hlt : f m < f (φ s (z j))) :
    (∃ t, 0 ≤ t ∧ φ t (φ s (z j)) = m) ∨ f m ≤ f (x j.succ) := by
  have hanti := antitone_apply_of_chain hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hz
  have hu := value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j s
  rcases hm with ⟨l, rfl⟩ | ⟨j', t', rfl⟩
  · refine Or.inr (hanti ?_)
    by_contra! h
    exact (hlt.trans hu.2).not_ge (hanti (Fin.le_castSucc_iff.2 h))
  · have hm := value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j' t'
    rcases lt_trichotomy j' j with h | rfl | h
    · exact absurd (hm.1.trans_le' (hanti (Fin.succ_le_castSucc_iff.2 h))) (hlt.trans hu.2).not_gt
    · refine Or.inl ⟨t' - s, ?_, by rw [← map_add, sub_add_cancel]⟩
      have := (strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict (hxne j')
        (hz j')).lt_iff_gt.1 hlt
      linarith
    · exact Or.inr (hm.2.le.trans (hanti (Fin.succ_le_castSucc_iff.2 h)))

/-- **Going up a broken trajectory.** A point `m` of a broken trajectory above a point `u` of the
orbit of `z j` is either on the backward orbit of `u`, or at least at the level of the start `x j`
of that orbit. -/
private theorem chain_backward {j : Fin k} {s : ℝ} {m : M}
    (hm : (∃ l, x l = m) ∨ ∃ j t, φ t (z j) = m) (hgt : f (φ s (z j)) < f m) :
    (∃ t, 0 ≤ t ∧ φ (-t) (φ s (z j)) = m) ∨ f (x j.castSucc) ≤ f m := by
  have hanti := antitone_apply_of_chain hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hz
  have hu := value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j s
  rcases hm with ⟨l, rfl⟩ | ⟨j', t', rfl⟩
  · refine Or.inr (hanti ?_)
    by_contra! h
    exact (hu.1.trans hgt).not_ge (hanti (Fin.castSucc_lt_iff_succ_le.1 h))
  · have hm := value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j' t'
    rcases lt_trichotomy j' j with h | rfl | h
    · exact Or.inr ((hanti (Fin.succ_le_castSucc_iff.2 h)).trans hm.1.le)
    · refine Or.inl ⟨s - t', ?_, by rw [← map_add, neg_sub, sub_add_cancel]⟩
      have := (strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict (hxne j')
        (hz j')).lt_iff_gt.1 hgt
      linarith
    · exact absurd (hm.2.trans_le (hanti (Fin.succ_le_castSucc_iff.2 h))) (hu.1.trans hgt).not_gt

end Chain

/-! ### Records near a point of a broken trajectory -/

section Records

variable {p r : M} {c : ι → ℝ} {w : ι → M} {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
  (hf : Continuous f) (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
  (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
  (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
  (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i)
include hf hstrict hxne hz hw

/-- **Records just above a point of a trajectory of the chain are close to it.** -/
private theorem exists_lt_apply_mem_of_flow (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hx0 : x 0 = p) (hxk : x (Fin.last k) = r) {j : Fin k} {t₀ : ℝ} {V : Set M}
    (hV : V ∈ 𝓝 (φ t₀ (z j))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ i, c i ∈ Ioo (f (φ t₀ (z j))) (f (φ t₀ (z j)) + δ) ∧ w i ∈ V := by
  have hanti := strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict (hxne j) (hz j)
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.1
    ((φ.continuous_eval_const _).continuousAt.preimage_mem_nhds hV)
  set g := fun t ↦ f (φ t (z j))
  have hlt : g t₀ < g (t₀ - η / 2) := hanti (by linarith)
  obtain ⟨i, hi⟩ := TauCeti.exists_mem_Ioo_of_Ioo_subset_closure_range
    (lt_min hlt (lt_add_of_pos_right _ hδ))
    fun b hb ↦ hdense
      ⟨(value_apply_flow_mem_Ioo_ends_of_chain hf hstrict hxne hz hx0 hxk j t₀).1.trans hb.1,
        hb.2.trans_le ((min_le_left _ _).trans
          (value_apply_flow_mem_Ioo_ends_of_chain hf hstrict hxne hz hx0 hxk j _).2.le)⟩
  refine ⟨i, ⟨hi.1, hi.2.trans_le (min_le_right _ _)⟩,
    mem_of_forall_apply_flow_mem_of_chain hf hstrict hxne hz hw (by linarith : t₀ - η / 2 ≤ t₀)
      (fun s hs ↦ hηV ?_) ⟨hi.1.le, (hi.2.trans_le (min_le_left _ _)).le⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- **Records just above a rest point of the chain are close to it.** -/
private theorem exists_lt_apply_mem_of_succ (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hx0 : x 0 = p) (hxk : x (Fin.last k) = r) {j : Fin k} {V : Set M} (hV : V ∈ 𝓝 (x j.succ))
    {δ : ℝ} (hδ : 0 < δ) : ∃ i, c i ∈ Ioo (f (x j.succ)) (f (x j.succ) + δ) ∧ w i ∈ V := by
  have hlim := mem_stableSet.1 (hz j).2
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hlim.eventually_mem hV)
  set g := fun t ↦ f (φ t (z j))
  have hT₀l := value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j T₀
  have hanti := antitone_apply_of_chain hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hz
  obtain ⟨i, hi⟩ := TauCeti.exists_mem_Ioo_of_Ioo_subset_closure_range
    (lt_min hT₀l.1 (lt_add_of_pos_right _ hδ))
    fun b hb ↦ hdense <| by
      rw [← hx0, ← hxk]
      exact hanti.Ioo_succ_castSucc_subset j
        ⟨hb.1, (hb.2.trans_le (min_le_left _ _)).trans hT₀l.2⟩
  have hglim : Tendsto g atTop (𝓝 (f (x j.succ))) := (hf.tendsto _).comp hlim
  obtain ⟨T₁, hT₁, hT₀₁⟩ := ((hglim.eventually (gt_mem_nhds hi.1)).and
    (eventually_ge_atTop T₀)).exists
  exact ⟨i, ⟨hi.1, hi.2.trans_le (min_le_right _ _)⟩,
    mem_of_forall_apply_flow_mem_of_chain hf hstrict hxne hz hw hT₀₁ (fun s hs ↦ hT₀ s hs.1)
      ⟨hT₁.le, (hi.2.trans_le (min_le_left _ _)).le⟩⟩

/-- **Records just below a rest point of the chain are close to it.** -/
private theorem exists_apply_lt_mem_of_castSucc (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hx0 : x 0 = p) (hxk : x (Fin.last k) = r) {j : Fin k} {V : Set M}
    (hV : V ∈ 𝓝 (x j.castSucc)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ i, c i ∈ Ioo (f (x j.castSucc) - δ) (f (x j.castSucc)) ∧ w i ∈ V := by
  have hlim := mem_unstableSet.1 (hz j).1
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 (hlim.eventually_mem hV)
  set g := fun t ↦ f (φ t (z j))
  have hT₀l := value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j T₀
  have hanti := antitone_apply_of_chain hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hz
  obtain ⟨i, hi⟩ := TauCeti.exists_mem_Ioo_of_Ioo_subset_closure_range
    (max_lt hT₀l.2 (sub_lt_self _ hδ))
    fun b hb ↦ hdense <| by
      rw [← hx0, ← hxk]
      exact hanti.Ioo_succ_castSucc_subset j
        ⟨hT₀l.1.trans ((le_max_left _ _).trans_lt hb.1), hb.2⟩
  have hglim : Tendsto g atBot (𝓝 (f (x j.castSucc))) := (hf.tendsto _).comp hlim
  obtain ⟨T₁, hT₁, hT₀₁⟩ := ((hglim.eventually (lt_mem_nhds hi.2)).and
    (eventually_le_atBot T₀)).exists
  exact ⟨i, ⟨(le_max_right _ _).trans_lt hi.1, hi.2⟩,
    mem_of_forall_apply_flow_mem_of_chain hf hstrict hxne hz hw hT₀₁ (fun s hs ↦ hT₀ s hs.2)
      ⟨((le_max_left _ _).trans_lt hi.1).le, hT₁.le⟩⟩

end Records

/-! ### Continuity of the level points -/

section Continuity

variable {p r : M} {c : ι → ℝ} {w : ι → M} {a : ℝ} {m : M}
  (hf : Continuous f) (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
include hf hstrict

private theorem IsLevelPoint.eq_of_eq_top (h : IsLevelPoint φ f p r c w a m) (ha : a = f p) :
    m = p := by
  obtain ⟨k, x, z, hx0, -, -, hxne, hz, -, hm, rfl⟩ := h
  rw [← hx0] at ha ⊢
  exact eq_of_value_eq_of_chain hf hstrict hxne hz hm (Or.inl ⟨0, rfl⟩) ha

private theorem IsLevelPoint.eq_of_eq_bot (h : IsLevelPoint φ f p r c w a m) (ha : a = f r) :
    m = r := by
  obtain ⟨k, x, z, -, hxk, -, hxne, hz, -, hm, rfl⟩ := h
  rw [← hxk] at ha ⊢
  exact eq_of_value_eq_of_chain hf hstrict hxne hz hm (Or.inl ⟨_, rfl⟩) ha

/-- **The forward step of the continuity argument.** Let `m` be the point of a broken trajectory
on the level `a`, below a recorded level `c i`. If the forward orbit of the recorded point `w i`
lies in a closed set `U` as long as it stays at or above the level `a`, then either `m` lies in
`U`, or the broken trajectory breaks, between the two levels, at a rest point of `U` above `a`. -/
private theorem IsLevelPoint.mem_or_exists_of_lt (h : IsLevelPoint φ f p r c w a m) {i : ι}
    (hlt : a < c i) {U : Set M} (hU : IsClosed U)
    (hstep : ∀ t, 0 ≤ t → a ≤ f (φ t (w i)) → φ t (w i) ∈ U) :
    m ∈ U ∨ ∃ y ∈ U, (∀ t, φ t y = y) ∧ a < f y := by
  obtain ⟨k, x, z, -, -, hxc, hxne, hz, hw, hm, rfl⟩ := h
  obtain ⟨hwc, j, s, hs⟩ := hw i
  rw [← hwc, ← hs] at hlt
  rw [← hs] at hstep
  rcases chain_forward hf hstrict hxne hz hm hlt with ⟨t, ht, rfl⟩ | hle
  · exact Or.inl (hstep t ht le_rfl)
  -- The forward orbit converges to the end `x (j + 1)` of its trajectory, staying above its level.
  have hst := (isInvariant_unstableSet_inter_stableSet φ _ _ s (hz j)).2
  have hyU : x j.succ ∈ U := hU.mem_of_tendsto (mem_stableSet.1 hst)
    (eventually_atTop.2 ⟨0, fun t ht ↦ hstep t ht (hle.trans
      (le_of_mem_stableSet_of_antitone (isInvariant_stableSet _ _ t hst)
        hf.continuousAt (antitone_apply_of_strictAnti (hstrict _))))⟩)
  by_cases heq : f m = f (x j.succ)
  · exact Or.inl (eq_of_value_eq_of_chain hf hstrict hxne hz hm (Or.inl ⟨_, rfl⟩) heq ▸ hyU)
  · exact Or.inr ⟨_, hyU, hxc _, lt_of_le_of_ne hle heq⟩

/-- **The backward step of the continuity argument.** Let `m` be the point of a broken trajectory
on the level `a`, above a recorded level `c i`. If the backward orbit of the recorded point `w i`
lies in a closed set `U` as long as it stays at or below the level `a`, then either `m` lies in
`U`, or the broken trajectory breaks, between the two levels, at a rest point of `U` below `a`. -/
private theorem IsLevelPoint.mem_or_exists_of_gt (h : IsLevelPoint φ f p r c w a m) {i : ι}
    (hgt : c i < a) {U : Set M} (hU : IsClosed U)
    (hstep : ∀ t, 0 ≤ t → f (φ (-t) (w i)) ≤ a → φ (-t) (w i) ∈ U) :
    m ∈ U ∨ ∃ y ∈ U, (∀ t, φ t y = y) ∧ f y < a := by
  obtain ⟨k, x, z, -, -, hxc, hxne, hz, hw, hm, rfl⟩ := h
  obtain ⟨hwc, j, s, hs⟩ := hw i
  rw [← hwc, ← hs] at hgt
  rw [← hs] at hstep
  rcases chain_backward hf hstrict hxne hz hm hgt with ⟨t, ht, rfl⟩ | hle
  · exact Or.inl (hstep t ht le_rfl)
  -- The backward orbit converges to the start `x j` of its trajectory, staying below its level.
  have hun := (isInvariant_unstableSet_inter_stableSet φ _ _ s (hz j)).1
  have hyU : x j.castSucc ∈ U := hU.mem_of_tendsto
    ((mem_unstableSet.1 hun).comp tendsto_neg_atTop_atBot)
    (eventually_atTop.2 ⟨0, fun t ht ↦ hstep t ht
      ((le_of_mem_unstableSet_of_antitone (isInvariant_unstableSet _ _ (-t) hun)
        hf.continuousAt (antitone_apply_of_strictAnti (hstrict _))).trans hle)⟩)
  by_cases heq : f m = f (x j.castSucc)
  · exact Or.inl (eq_of_value_eq_of_chain hf hstrict hxne hz hm (Or.inl ⟨_, rfl⟩) heq ▸ hyU)
  · exact Or.inr ⟨_, hyU, hxc _, lt_of_le_of_ne hle (Ne.symm heq)⟩

section Limit

variable [CompactSpace M] {α : Type*} {l : Filter α} {w : α → ι → M} {w₀ : ι → M}
  (hw : Tendsto w l (𝓝 w₀))
  {a : α → ℝ} {m : α → M} {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} (hx0 : x 0 = p)
  (hxk : x (Fin.last k) = r)
  (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
  (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
  (hw₀ : ∀ i, f (w₀ i) = c i ∧ ∃ j t, φ t (z j) = w₀ i)
include hw hx0 hxk hxne hz hw₀

/-- **Continuity at a point that the flow moves.** If records `w n` of broken trajectories
converge to a record `w₀` of a broken trajectory, and levels `a n` to the level of a point `m₀`
of one of its orbits, then the points of `w n` on the levels `a n` converge to `m₀`. The records
are compared on a recorded level slightly above, where `w₀` is close to `m₀`. -/
private theorem tendsto_of_isLevelPoint_of_flow (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hm : ∀ᶠ n in l, IsLevelPoint φ f p r c (w n) (a n) (m n)) {j : Fin k} {t₀ : ℝ}
    (ha : Tendsto a l (𝓝 (f (φ t₀ (z j))))) : Tendsto m l (𝓝 (φ t₀ (z j))) := by
  refine tendsto_def.2 fun U hU ↦ ?_
  -- `φ` moves the point `φ t₀ (z j)`, which lies on an orbit joining two distinct rest points.
  have hmz := isInvariant_unstableSet_inter_stableSet φ _ _ t₀ (hz j)
  have hmove : ∃ s, φ s (φ t₀ (z j)) ≠ φ t₀ (z j) :=
    exists_apply_ne_of_mem_unstableSet_inter_stableSet_of_ne hmz (hxne j)
  -- Shrink `U` to a closed neighbourhood containing no rest point.
  obtain ⟨U₁, ⟨hU₁, hU₁c⟩, hU₁U⟩ := (closed_nhds_basis _).mem_iff.1
    (inter_mem hU ((isClosed_setOf_forall_apply_eq φ).compl_mem_nhds
      fun h ↦ hmove.elim fun s hs ↦ hs (h s)))
  obtain ⟨V, hV, ε, hε, hVU⟩ := exists_mem_nhds_forall_apply_mem_of_sub_le hf
    (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) (hstrict _ hmove) hU₁
  obtain ⟨i, hi, hwi⟩ := exists_lt_apply_mem_of_flow hf hstrict hxne hz hw₀ hdense hx0 hxk
    (interior_mem_nhds.2 hV) (half_pos hε)
  filter_upwards [hm, (tendsto_pi_nhds.1 hw i).eventually_mem (isOpen_interior.mem_nhds hwi),
    ha.eventually (gt_mem_nhds hi.1),
    ha.eventually (lt_mem_nhds (by linarith [hi.2] : c i - ε < f (φ t₀ (z j))))]
    with n hn hni hnc hnε
  have hwc : f (w n i) = c i := by
    obtain ⟨_, _, _, _, _, _, _, _, hw', _⟩ := hn
    exact (hw' i).1
  rcases hn.mem_or_exists_of_lt hf hstrict hnc hU₁c
    (fun t ht hlev ↦ hVU _ (interior_subset hni) t ht (by rw [hwc]; linarith))
    with h | ⟨y, hy, hyc, -⟩
  · exact (hU₁U h).1
  · exact absurd hyc (hU₁U hy).2

variable {l₀ : Fin (k + 1)} {U : Set M} (hU : U ∈ 𝓝 (x l₀)) (hUc : IsClosed U)
  (honly : ∀ y ∈ U, (∀ t, φ t y = y) → y = x l₀)
include hU hUc honly

/-- **Continuity at a rest point, from above.** If records `w n` of broken trajectories converge
to a record `w₀` of a broken trajectory through a rest point `x l₀`, and levels `a n` to the level
of `x l₀`, then the points of `w n` on the levels `a n` at least that of `x l₀` lie, eventually, in
a closed neighbourhood `U` of `x l₀` containing no other rest point. The records are compared on a
recorded level slightly above. -/
private theorem eventually_mem_of_isLevelPoint_of_le
    (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hm : ∀ᶠ n in l, IsLevelPoint φ f p r c (w n) (a n) (m n))
    (hxc : ∀ j t, φ t (x j) = x j) (ha : Tendsto a l (𝓝 (f (x l₀)))) :
    ∀ᶠ n in l, f (x l₀) ≤ a n → m n ∈ U := by
  obtain ⟨V, hV, hVU⟩ := exists_mem_nhds_forall_apply_mem_of_le hf hstrict (hxc l₀)
    (mem_of_superset hU honly) hU
  rcases Fin.eq_zero_or_eq_succ l₀ with rfl | ⟨j, rfl⟩
  · filter_upwards [hm] with n hn hle
    have hp : a n = f p :=
      le_antisymm (hn.mem_Icc hf hstrict).2 ((congrArg f hx0).symm.trans_le hle)
    rw [hn.eq_of_eq_top hf hstrict hp, ← hx0]
    exact mem_of_mem_nhds hU
  obtain ⟨i, hi, hwi⟩ := exists_lt_apply_mem_of_succ hf hstrict hxne hz hw₀ hdense hx0 hxk
    (interior_mem_nhds.2 hV) one_pos
  filter_upwards [hm, (tendsto_pi_nhds.1 hw i).eventually_mem (isOpen_interior.mem_nhds hwi),
    ha.eventually (gt_mem_nhds hi.1)] with n hn hni hnc hle
  rcases hn.mem_or_exists_of_lt hf hstrict hnc hUc
    (fun t ht hlev ↦ hVU _ (interior_subset hni) t ht (hle.trans hlev)) with h | ⟨y, hy, hyc, hlt⟩
  · exact h
  · exact absurd (honly y hy hyc ▸ hlt) hle.not_gt

/-- **Continuity at a rest point, from below.** If records `w n` of broken trajectories converge
to a record `w₀` of a broken trajectory through a rest point `x l₀`, and levels `a n` to the level
of `x l₀`, then the points of `w n` on the levels `a n` at most that of `x l₀` lie, eventually, in
a closed neighbourhood `U` of `x l₀` containing no other rest point. The records are compared on a
recorded level slightly below. -/
private theorem eventually_mem_of_isLevelPoint_of_ge
    (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hm : ∀ᶠ n in l, IsLevelPoint φ f p r c (w n) (a n) (m n))
    (hxc : ∀ j t, φ t (x j) = x j) (ha : Tendsto a l (𝓝 (f (x l₀)))) :
    ∀ᶠ n in l, a n ≤ f (x l₀) → m n ∈ U := by
  obtain ⟨V, hV, hVU⟩ := exists_mem_nhds_forall_apply_neg_mem_of_le hf hstrict (hxc l₀)
    (mem_of_superset hU honly) hU
  rcases Fin.eq_castSucc_or_eq_last l₀ with ⟨j, rfl⟩ | rfl
  · obtain ⟨i, hi, hwi⟩ := exists_apply_lt_mem_of_castSucc hf hstrict hxne hz hw₀ hdense hx0 hxk
      (interior_mem_nhds.2 hV) one_pos
    filter_upwards [hm, (tendsto_pi_nhds.1 hw i).eventually_mem (isOpen_interior.mem_nhds hwi),
      ha.eventually (lt_mem_nhds hi.2)] with n hn hni hnc hle
    rcases hn.mem_or_exists_of_gt hf hstrict hnc hUc
      (fun t ht hlev ↦ hVU _ (interior_subset hni) t ht (hlev.trans hle)) with h | ⟨y, hy, hyc, hlt⟩
    · exact h
    · exact absurd (honly y hy hyc ▸ hlt) hle.not_gt
  · filter_upwards [hm] with n hn hle
    have hr : a n = f r := le_antisymm (hle.trans_eq (congrArg f hxk)) (hn.mem_Icc hf hstrict).1
    rw [hn.eq_of_eq_bot hf hstrict hr, ← hxk]
    exact mem_of_mem_nhds hU

end Limit

variable [CompactSpace M] (hisol : ∀ q, (∀ t, φ t q = q) → ∀ᶠ y in 𝓝 q, (∀ t, φ t y = y) → y = q)
include hisol

/-- **The points on the levels of recorded broken trajectories depend continuously on the record
and the level.** If records `w n` of broken trajectories converge to a record `w₀`, and levels
`a n` to `a₀`, then the points of `w n` on the levels `a n` converge to the point of `w₀` on the
level `a₀`. -/
private theorem tendsto_of_isLevelPoint (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    {α : Type*} {l : Filter α} {w : α → ι → M} {w₀ : ι → M} (hw : Tendsto w l (𝓝 w₀))
    {a : α → ℝ} {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) {m : α → M}
    (hm : ∀ᶠ n in l, IsLevelPoint φ f p r c (w n) (a n) (m n)) {m₀ : M}
    (hm₀ : IsLevelPoint φ f p r c w₀ a₀ m₀) : Tendsto m l (𝓝 m₀) := by
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hw₀, hm₀, rfl⟩ := hm₀
  rcases hm₀ with ⟨l₀, rfl⟩ | ⟨j, t₀, rfl⟩
  · -- At a rest point, shrink `U` to a closed neighbourhood containing no other rest point, and
    -- treat the levels above and below that of `x l₀` separately.
    refine tendsto_def.2 fun U hU ↦ ?_
    obtain ⟨U₁, ⟨hU₁, hU₁c⟩, hU₁U⟩ :=
      (closed_nhds_basis (x l₀)).mem_iff.1 (inter_mem hU (hisol _ (hxc l₀)))
    have honly : ∀ y ∈ U₁, (∀ t, φ t y = y) → y = x l₀ := fun y hy hyc ↦ (hU₁U hy).2 hyc
    filter_upwards [eventually_mem_of_isLevelPoint_of_le hf hstrict hw hx0 hxk hxne hz hw₀ hU₁
        hU₁c honly hdense hm hxc ha,
      eventually_mem_of_isLevelPoint_of_ge hf hstrict hw hx0 hxk hxne hz hw₀ hU₁ hU₁c honly
        hdense hm hxc ha] with n h₁ h₂
    exact (hU₁U ((le_total (f (x l₀)) (a n)).elim h₁ h₂)).1
  · exact tendsto_of_isLevelPoint_of_flow hf hstrict hw hx0 hxk hxne hz hw₀ hdense hm ha

/-- **The points on the levels of recorded broken trajectories depend continuously on the record
and the level together.** Let `φ` be a flow on a compact Hausdorff space whose rest points are
isolated, and `f` a continuous function that decreases strictly along the orbit of each point that
`φ` moves. On the records of broken trajectories from `p` to `r` on levels dense between `f r` and
`f p`, the point on a level is a continuous function of the record and the level. -/
theorem continuousOn_brokenTrajectoryLevelPoint (hdense : Ioo (f r) (f p) ⊆ closure (range c)) :
    ContinuousOn (fun q : (ι → M) × ℝ ↦ φ.brokenTrajectoryLevelPoint f p r c q.1 q.2)
      (φ.brokenTrajectoryRecords f p r c ×ˢ univ) := fun q hq ↦
  tendsto_of_isLevelPoint hf hstrict hisol hdense
    ((continuous_fst.tendsto q).mono_left nhdsWithin_le_nhds)
    (((continuous_const.max (continuous_snd.min continuous_const)).tendsto q).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun q' hq' ↦
      isLevelPoint_brokenTrajectoryLevelPoint hf hstrict (mem_prod.1 hq').1 q'.2)
    (isLevelPoint_brokenTrajectoryLevelPoint hf hstrict hq.1 q.2)

/-- **The point on a fixed level of a recorded broken trajectory depends continuously on the
record**, for a flow on a compact Hausdorff space whose rest points are isolated, on the records of
broken trajectories from `p` to `r` on levels dense between `f r` and `f p`. -/
theorem continuousOn_brokenTrajectoryLevelPoint_level
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (b : ℝ) :
    ContinuousOn (fun w ↦ φ.brokenTrajectoryLevelPoint f p r c w b)
      (φ.brokenTrajectoryRecords f p r c) :=
  (continuousOn_brokenTrajectoryLevelPoint hf hstrict hisol hdense).comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ hw ↦ ⟨hw, mem_univ b⟩

/-- **The point on a level of a recorded broken trajectory depends continuously on the level**,
for a flow on a compact Hausdorff space whose rest points are isolated, and a record on levels
dense between `f r` and `f p`. -/
theorem continuous_brokenTrajectoryLevelPoint (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) :
    Continuous (φ.brokenTrajectoryLevelPoint f p r c w) :=
  (continuousOn_brokenTrajectoryLevelPoint hf hstrict hisol hdense).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hw, mem_univ _⟩

/-- **Records near a recorded broken trajectory stay close to it on a compact set of levels.** For
a flow on a compact Hausdorff space whose rest points are isolated, and a continuous `f` that
decreases strictly along the orbit of each point that the flow moves, let `w₀` be a record of a
broken trajectory from `p` to `r` on levels dense between `f r` and `f p`, `L` a compact set of
levels and `W` an open set that contains the point of `w₀` on each level of `L`. Then every record
`w` near `w₀`, within the records from `p` to `r`, has its point on each level of `L` in `W`. -/
theorem eventually_forall_brokenTrajectoryLevelPoint_mem
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) {w₀ : ι → M}
    (hw₀ : w₀ ∈ φ.brokenTrajectoryRecords f p r c) {L : Set ℝ} (hL : IsCompact L) {W : Set M}
    (hW : IsOpen W) (hmem : ∀ b ∈ L, φ.brokenTrajectoryLevelPoint f p r c w₀ b ∈ W) :
    ∀ᶠ w in 𝓝[φ.brokenTrajectoryRecords f p r c] w₀,
      ∀ b ∈ L, φ.brokenTrajectoryLevelPoint f p r c w b ∈ W :=
  hL.eventually_forall_mem_of_tendsto_prod_nhds hW (fun b _ ↦ by
    simpa only [nhdsWithin_prod_eq, nhdsWithin_univ] using
      continuousOn_brokenTrajectoryLevelPoint hf hstrict hisol hdense (w₀, b)
        ⟨hw₀, mem_univ b⟩ |>.tendsto) hmem

end Continuity

/-! ### Records near a record -/

section Near

variable {p r : M} {c : ι → ℝ} {w₀ : ι → M} [CompactSpace M]
  (hf : Continuous f) (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
  (hfin : {y | ∀ t, φ t y = y}.Finite) (hdense : Ioo (f r) (f p) ⊆ closure (range c))
  (hw₀ : w₀ ∈ φ.brokenTrajectoryRecords f p r c)
include hf hstrict hfin hdense hw₀

/-- **Near a recorded broken trajectory, broken trajectories pass only through its rest points.**
Let `φ` be a flow on a compact Hausdorff space with finitely many rest points, and `f` a continuous
function that decreases strictly along the orbit of each point that `φ` moves. Near a record `w₀`
of a broken trajectory from `p` to `r` on levels dense between `f r` and `f p`, every record `w`
of such a broken trajectory passes only through rest points through which `w₀` passes: if the
point of `w` on the level of a rest point `q` is `q`, so is the point of `w₀`. -/
theorem eventually_brokenTrajectoryLevelPoint_eq_imp :
    ∀ᶠ w in 𝓝[φ.brokenTrajectoryRecords f p r c] w₀, ∀ q, (∀ t, φ t q = q) →
      φ.brokenTrajectoryLevelPoint f p r c w (f q) = q →
        φ.brokenTrajectoryLevelPoint f p r c w₀ (f q) = q := by
  have hisol : ∀ q, (∀ t, φ t q = q) → ∀ᶠ y in 𝓝 q, (∀ t, φ t y = y) → y = q := fun q hq ↦
    eventually_nhdsWithin_iff.1 <| (isDiscrete_iff_nhdsWithin.1 hfin.isDiscrete q hq).symm ▸
      (eventually_pure.2 rfl : ∀ᶠ y in pure q, y = q)
  have h := hfin.eventually_all (l := 𝓝[φ.brokenTrajectoryRecords f p r c] w₀)
    (p := fun q w ↦ φ.brokenTrajectoryLevelPoint f p r c w (f q) = q →
      φ.brokenTrajectoryLevelPoint f p r c w₀ (f q) = q)
  refine (h.2 fun q _ ↦ ?_).mono fun w hw q hq ↦ hw q hq
  by_cases hq : φ.brokenTrajectoryLevelPoint f p r c w₀ (f q) = q
  · exact Eventually.of_forall fun _ _ ↦ hq
  · exact ((continuousOn_brokenTrajectoryLevelPoint_level hf hstrict hisol hdense (f q) w₀
      hw₀).eventually_ne hq).mono fun _ h h' ↦ absurd h' h

/-- **Near a recorded broken trajectory, the point on a level that the flow moves lies on a
trajectory between two of its rest points.** Under the hypotheses of
`Flow.eventually_brokenTrajectoryLevelPoint_eq_imp`, let `φ` move the point of `w₀` on the level
`a`. Then for every record `w` near `w₀`, the point of `w` on the level `a` lies in
`W^u(q₁) ∩ W^s(q₂)` for two distinct rest points `q₁`, `q₂` through which both `w` and `w₀` pass,
and on the level `a`. -/
theorem eventually_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet {a : ℝ}
    (hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w₀ a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w₀ a) :
    ∀ᶠ w in 𝓝[φ.brokenTrajectoryRecords f p r c] w₀,
      ∃ q₁ q₂, q₁ ≠ q₂ ∧ (∀ t, φ t q₁ = q₁) ∧ (∀ t, φ t q₂ = q₂) ∧
        φ.brokenTrajectoryLevelPoint f p r c w₀ (f q₁) = q₁ ∧
        φ.brokenTrajectoryLevelPoint f p r c w₀ (f q₂) = q₂ ∧
        φ.brokenTrajectoryLevelPoint f p r c w (f q₁) = q₁ ∧
        φ.brokenTrajectoryLevelPoint f p r c w (f q₂) = q₂ ∧
        φ.brokenTrajectoryLevelPoint f p r c w a ∈
          φ.unstableSet q₁ ∩ φ.stableSet q₂ ∩ f ⁻¹' {a} := by
  have ha := mem_Icc_of_apply_brokenTrajectoryLevelPoint_ne hf hstrict hw₀ hmove
  filter_upwards [eventually_brokenTrajectoryLevelPoint_eq_imp hf hstrict hfin hdense hw₀,
    self_mem_nhdsWithin] with w hpass hw
  have hfa := apply_brokenTrajectoryLevelPoint hf hstrict hw ha
  -- The flow moves the point of `w`: a rest point there would be a rest point of `w₀` too.
  have hmove' : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a := by
    by_contra! hfix
    have h := hpass _ hfix (by rw [hfa])
    rw [hfa] at h
    exact hmove.elim fun s hs ↦ hs (h ▸ hfix s)
  obtain ⟨q₁, q₂, hq, hq₁, hq₂, h₁, h₂, hm⟩ :=
    exists_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet hf hstrict hdense hw hmove'
  exact ⟨q₁, q₂, hq, hq₁, hq₂, hpass q₁ hq₁ h₁, hpass q₂ hq₂ h₂, h₁, h₂, hm⟩

/-- **Near a recorded broken trajectory, a broken trajectory is determined by its points on a few
levels.** Under the hypotheses of `Flow.eventually_brokenTrajectoryLevelPoint_eq_imp`, let `B` be
a set of levels that meets the interval between the levels of any two rest points through which
`w₀` passes. Then every record `w` near `w₀` is equal to each record `w'` of a broken trajectory
from `p` to `r` that has the same points as `w` on the levels of `B`. -/
theorem eventually_eq_of_forall_brokenTrajectoryLevelPoint_eq {B : Set ℝ}
    (hB : ∀ q₁ q₂, (∀ t, φ t q₁ = q₁) → (∀ t, φ t q₂ = q₂) →
      φ.brokenTrajectoryLevelPoint f p r c w₀ (f q₁) = q₁ →
      φ.brokenTrajectoryLevelPoint f p r c w₀ (f q₂) = q₂ → f q₂ < f q₁ →
        ∃ b ∈ B, b ∈ Ioo (f q₂) (f q₁)) :
    ∀ᶠ w in 𝓝[φ.brokenTrajectoryRecords f p r c] w₀, ∀ w' ∈ φ.brokenTrajectoryRecords f p r c,
      (∀ b ∈ B, φ.brokenTrajectoryLevelPoint f p r c w b =
        φ.brokenTrajectoryLevelPoint f p r c w' b) → w = w' := by
  filter_upwards [eventually_brokenTrajectoryLevelPoint_eq_imp hf hstrict hfin hdense hw₀,
    self_mem_nhdsWithin] with w hpass hw w' hw' heq
  funext i
  rw [← brokenTrajectoryLevelPoint_apply_level hf hstrict hdense hw i,
    ← brokenTrajectoryLevelPoint_apply_level hf hstrict hdense hw' i]
  -- The recorded point lies on the orbit of `z j`, between the rest points `x j` and `x (j + 1)`
  -- of `w`, which are rest points of `w₀`; a level of `B` lies between them.
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := mem_brokenTrajectoryRecords.1 hw
  obtain ⟨-, j, t, ht⟩ := hrec i
  have hci : c i ∈ Ioo (f (x j.succ)) (f (x j.castSucc)) := by
    rw [← (hrec i).1, ← ht]
    exact value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j t
  have hx : ∀ l, φ.brokenTrajectoryLevelPoint f p r c w (f (x l)) = x l := fun l ↦
    brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hrec (Or.inl ⟨l, rfl⟩)
  obtain ⟨b, hbB, hb⟩ := hB _ _ (hxc _) (hxc _) (hpass _ (hxc _) (hx _))
    (hpass _ (hxc _) (hx _)) (hci.1.trans hci.2)
  exact brokenTrajectoryLevelPoint_eq_of_eq hf hstrict hdense hw hw' (heq b hbB)
    (brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet hf hstrict hdense hx0 hxk hxc hxne
      hz hrec hb).1 hci

end Near

end Flow

end
