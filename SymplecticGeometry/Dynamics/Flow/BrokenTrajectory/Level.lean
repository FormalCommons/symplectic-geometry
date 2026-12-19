/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Basic
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Topology.Order.OrderClosed

/-!
# Level points of records of broken trajectories

Let `φ` be a flow of `ℝ` on a Hausdorff space `M` and `f : M → ℝ` a continuous function that
decreases strictly along the orbit of each point that `φ` moves. A broken trajectory from `p` to
`r`, a chain of rest points `p = x 0, …, x k = r` joined by the orbits of points `z j`, meets each
level `b` between `f r` and `f p` in exactly one point: `f` decreases strictly along the chain and
along each orbit, and the values on the orbit of `z j` lie strictly between `f (x (j + 1))` and
`f (x j)`.

A family `w` that records broken trajectories from `p` to `r` on levels `c : ι → ℝ` dense in
`Ioo (f r) (f p)` (`Flow.brokenTrajectoryRecords`) may record several of them, but they all have
the same point on each level: every orbit of one of them meets a recorded level, so lies on the
other, and then so does each rest point of its chain, a limit of that orbit. This file defines
the point `Flow.brokenTrajectoryLevelPoint φ f p r c w b` on the level `b` of a broken trajectory
recorded by `w`, set to `p` above `f p` and to `r` below `f r`, and proves the facts about it that
need no continuity.

This adapts the definitions `OnChain`, `IsLevelPoint` and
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
rest points in place of critical points. The private lemmas on one chain follow those of that file
of the same names. Tau Ceti proves that the point on a level is unique through the continuity of
the level points; here it follows from the density of the levels alone, by the argument above.

## Main declarations

In the namespace `Flow`:

* `brokenTrajectoryLevelPoint φ f p r c w b`: the point on the level `b` of the broken trajectory
  from `p` to `r` recorded by `w`.
* `brokenTrajectoryLevelPoint_eq`: it is the point on that level of any broken trajectory recorded
  by `w`.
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

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Filter Set Topology

namespace Flow

variable {M : Type*} [TopologicalSpace M] [T2Space M] {φ : Flow ℝ M} {f : M → ℝ} {ι : Type*}

/-! ### Points of a chain -/

section Chain

variable {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}

/-- `m` lies on the broken trajectory through the chain `x` made of the orbits of the points
`z j`. -/
private def OnChain (φ : Flow ℝ M) (x : Fin (k + 1) → M) (z : Fin k → M) (m : M) : Prop :=
  (∃ l, x l = m) ∨ ∃ j t, φ t (z j) = m

variable (hf : Continuous f) (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
  (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
  (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
include hf hstrict hz

include hxne

/-- The orbit of `z j` lies strictly between the levels of `x (j + 1)` and `x j`. -/
private theorem apply_flow_mem_Ioo (j : Fin k) (t : ℝ) :
    f (φ t (z j)) ∈ Ioo (f (x j.succ)) (f (x j.castSucc)) :=
  mem_Ioo_of_mem_unstableSet_inter_stableSet hstrict hf.continuousAt hf.continuousAt (hxne j)
    (isInvariant_unstableSet_inter_stableSet φ _ _ t (hz j))

omit hxne [T2Space M] in
/-- The level of a point of the chain is not strictly between the levels of the two ends of a
step. -/
private theorem apply_notMem_Ioo (l : Fin (k + 1)) (j : Fin k) :
    f (x l) ∉ Ioo (f (x j.succ)) (f (x j.castSucc)) := fun ⟨h₁, h₂⟩ ↦ by
  have hanti := antitone_apply_of_chain hf (antitone_apply_of_strictAnti hstrict) hz
  rcases le_or_gt l j.castSucc with h | h
  · exact (hanti h).not_gt h₂
  · exact (hanti (Fin.castSucc_lt_iff_succ_le.1 h)).not_gt h₁

/-- The level of a point of a broken trajectory lies between the levels of its ends. -/
private theorem apply_mem_Icc_of_onChain {m : M} (hm : OnChain φ x z m) :
    f m ∈ Icc (f (x (Fin.last k))) (f (x 0)) := by
  have hanti := antitone_apply_of_chain hf (antitone_apply_of_strictAnti hstrict) hz
  rcases hm with ⟨l, rfl⟩ | ⟨j, t, rfl⟩
  · exact ⟨hanti (Fin.le_last l), hanti (Fin.zero_le l)⟩
  · have h := apply_flow_mem_Ioo hf hstrict hxne hz j t
    exact ⟨(hanti (Fin.le_last _)).trans h.1.le, h.2.le.trans (hanti (Fin.zero_le _))⟩

/-- **A broken trajectory meets each level at most once.** -/
private theorem eq_of_onChain {m m' : M} (hm : OnChain φ x z m) (hm' : OnChain φ x z m')
    (h : f m = f m') : m = m' := by
  have hrest : ∀ y, (∀ t, f (φ t y) = f y) → ∀ t, φ t y = y := fun y hy t ↦
    apply_eq_self_of_forall_apply_eq_of_strictAnti (hstrict y) hy t
  rcases hm with ⟨l, rfl⟩ | ⟨j, t, rfl⟩ <;> rcases hm' with ⟨l', rfl⟩ | ⟨j', t', rfl⟩
  · rw [(strictAnti_apply_of_chain hf (antitone_apply_of_strictAnti hstrict) hrest hxne
      hz).injective h]
  · exact absurd (h ▸ apply_flow_mem_Ioo hf hstrict hxne hz j' t')
      (apply_notMem_Ioo hf hstrict hz l j')
  · exact absurd (h ▸ apply_flow_mem_Ioo hf hstrict hxne hz j t)
      (apply_notMem_Ioo hf hstrict hz l' j)
  · obtain rfl : j = j' :=
      Antitone.eq_of_mem_Ioo_of_mem_Icc_fin
      (antitone_apply_of_chain hf (antitone_apply_of_strictAnti hstrict) hz)
      (apply_flow_mem_Ioo hf hstrict hxne hz j t)
      (h ▸ Ioo_subset_Icc_self (apply_flow_mem_Ioo hf hstrict hxne hz j' t'))
    rw [(strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict (hxne j)
      (hz j)).injective h]

omit hxne hstrict [T2Space M] in
/-- **A broken trajectory meets each level between its ends.** -/
private theorem exists_onChain {a : ℝ} (ha : a ∈ Icc (f (x (Fin.last k))) (f (x 0))) :
    ∃ m, OnChain φ x z m ∧ f m = a := by
  by_cases hcrit : ∃ l, f (x l) = a
  · obtain ⟨l, hl⟩ := hcrit
    exact ⟨x l, Or.inl ⟨l, rfl⟩, hl⟩
  push Not at hcrit
  obtain ⟨j, hj₁, hj₂⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun l ↦ f (x l)) hcrit
    (lt_of_le_of_ne ha.2 (hcrit 0).symm) (lt_of_le_of_ne ha.1 (hcrit _))
  obtain ⟨t, ht⟩ := exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.comp (φ.continuous continuous_id continuous_const)) hf.continuousAt hf.continuousAt
    (hz j) ⟨hj₁, hj₂⟩
  exact ⟨_, Or.inr ⟨j, t, rfl⟩, ht⟩

end Chain

/-! ### Two broken trajectories with the same record -/

section TwoChains

variable {p r : M} {c : ι → ℝ} {w : ι → M} {k k' : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
  {x' : Fin (k' + 1) → M} {z' : Fin k' → M}

/-- **The orbits of a broken trajectory lie on every other broken trajectory with the same
record**, for a record on levels dense between the levels of its ends: each orbit meets a recorded
level. -/
private theorem onChain_apply_flow (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hx0 : x 0 = p) (hxk : x (Fin.last k) = r)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i)
    (hw' : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z' j) = w i) (j : Fin k) (t : ℝ) :
    OnChain φ x' z' (φ t (z j)) := by
  have hanti := antitone_apply_of_chain hf (antitone_apply_of_strictAnti hstrict) hz
  have h0 := apply_flow_mem_Ioo hf hstrict hxne hz j 0
  obtain ⟨i, hi⟩ := TauCeti.exists_mem_Ioo_of_Ioo_subset_closure_range (h0.1.trans h0.2)
    fun b hb ↦ hdense ⟨hxk ▸ (hanti (Fin.le_last _)).trans_lt hb.1,
      hx0 ▸ hb.2.trans_le (hanti (Fin.zero_le _))⟩
  obtain ⟨s, hs⟩ := exists_apply_eq_of_mem_Ioo hf (antitone_apply_of_strictAnti hstrict) hz hw hi
  obtain ⟨-, j', s', hs'⟩ := hw' i
  refine Or.inr ⟨j', t - s + s', ?_⟩
  rw [map_add, hs', ← hs, ← map_add, sub_add_cancel]

/-- **The points of a broken trajectory lie on every other broken trajectory with the same
record**, for a record on levels dense between the levels of its ends. A rest point `x (j + 1)` of
the first chain is the limit of the orbit of `z j`, which is an orbit of the second chain. -/
private theorem onChain_of_onChain (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hx0 : x 0 = p) (hxk : x (Fin.last k) = r)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) (hx'0 : x' 0 = p)
    (hx'c : ∀ j t, φ t (x' j) = x' j)
    (hz' : ∀ j : Fin k', z' j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ))
    (hw' : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z' j) = w i) {m : M} (hm : OnChain φ x z m) :
    OnChain φ x' z' m := by
  rcases hm with ⟨l, rfl⟩ | ⟨j, t, rfl⟩
  · induction l using Fin.cases with
    | zero => exact Or.inl ⟨0, hx'0.trans hx0.symm⟩
    | succ j =>
      have hzj := onChain_apply_flow (x' := x') hf hstrict hdense hx0 hxk hxne hz hw hw' j 0
      rw [map_zero_apply] at hzj
      rcases hzj with ⟨l', hl'⟩ | ⟨j', s, hs⟩
      · -- `z j` is not a rest point, since it joins two distinct rest points.
        have hfix : ∀ t, φ t (z j) = z j := fun t ↦ hl' ▸ hx'c l' t
        exact absurd ((eq_of_mem_unstableSet hfix (hz j).1).symm.trans
          (eq_of_mem_stableSet hfix (hz j).2)) (hxne j)
      · refine Or.inl ⟨j'.succ, by_contra fun hne ↦ ?_⟩
        have h' : z j ∈ φ.stableSet (x' j'.succ) :=
          hs ▸ (apply_mem_stableSet_iff φ s).2 (hz' j').2
        exact Set.disjoint_left.1 (disjoint_stableSet hne) h' (hz j).2
  · exact onChain_apply_flow hf hstrict hdense hx0 hxk hxne hz hw hw' j t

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
    (∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) ∧ OnChain φ x z m ∧ f m = a

variable {w : ι → M} {a : ℝ} {m : M}
  (hf : Continuous f) (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
include hf hstrict

private theorem IsLevelPoint.mem_Icc (h : IsLevelPoint φ f p r c w a m) : a ∈ Icc (f r) (f p) := by
  obtain ⟨k, x, z, rfl, rfl, -, hxne, hz, -, hm, rfl⟩ := h
  exact apply_mem_Icc_of_onChain hf hstrict hxne hz hm

/-- **The point on a level of a recorded broken trajectory is unique**, for a record on levels
dense between the levels of its ends. -/
private theorem IsLevelPoint.unique (hdense : Ioo (f r) (f p) ⊆ closure (range c)) {m' : M}
    (h : IsLevelPoint φ f p r c w a m) (h' : IsLevelPoint φ f p r c w a m') : m = m' := by
  obtain ⟨k, x, z, hx0, hxk, -, hxne, hz, hw, hm, rfl⟩ := h
  obtain ⟨k', x', z', hx'0, -, hx'c, hx'ne, hz', hw', hm', hfm'⟩ := h'
  exact eq_of_onChain hf hstrict hx'ne hz'
    (onChain_of_onChain hf hstrict hdense hx0 hxk hxne hz hw hx'0 hx'c hz' hw' hm) hm' hfm'.symm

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

include hf hstrict

omit [T2Space M] in
/-- The point on a level of a recorded broken trajectory is a point of that broken trajectory, on
the level clamped between the levels of the ends. -/
private theorem isLevelPoint_brokenTrajectoryLevelPoint
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (a : ℝ) :
    IsLevelPoint φ f p r c w (max (f r) (min a (f p)))
      (φ.brokenTrajectoryLevelPoint f p r c w a) := by
  have hrp := value_le_of_mem_brokenTrajectoryRecords hf (antitone_apply_of_strictAnti hstrict) hw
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
    obtain ⟨m, hm, hfm⟩ := exists_onChain hf hz (a := a)
      ⟨hxk ▸ (not_le.1 h₂).le, hx0 ▸ (not_le.1 h₁).le⟩
    exact h₃ ⟨m, k, x, z, hx0, hxk, hxc, hxne, hz, hrec, hm, hfm⟩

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
of the points `z j`, on levels dense between `f r` and `f p`. Its point on a level between `f r`
and `f p` is a rest point of the chain or a point of one of the orbits. -/
theorem exists_brokenTrajectoryLevelPoint_eq (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} (hx0 : x 0 = p) (hxk : x (Fin.last k) = r)
    (hxc : ∀ j t, φ t (x j) = x j) (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) (ha : a ∈ Icc (f r) (f p)) :
    (∃ l, x l = φ.brokenTrajectoryLevelPoint f p r c w a) ∨
      ∃ j t, φ t (z j) = φ.brokenTrajectoryLevelPoint f p r c w a := by
  subst hx0 hxk
  obtain ⟨m, hm, rfl⟩ := exists_onChain hf hz ha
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
  obtain ⟨t, rfl⟩ := exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.comp (φ.continuous continuous_id continuous_const)) hf.continuousAt hf.continuousAt
    (hz j) ⟨ha.1, ha.2⟩
  rw [brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hw
    (Or.inr ⟨j, t, rfl⟩)]
  exact ⟨isInvariant_unstableSet_inter_stableSet φ _ _ t (hz j), rfl⟩

/-- On the record of an unbroken trajectory from `p` to `r ≠ p`, on levels dense between `f r` and
`f p`, the point on each level strictly between `f r` and `f p` lies on a trajectory from `p` to
`r`. -/
theorem brokenTrajectoryLevelPoint_mem_of_mem_trajectoryRecords
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hpr : p ≠ r)
    (hw : w ∈ φ.trajectoryRecords f p r c) (ha : a ∈ Ioo (f r) (f p)) :
    φ.brokenTrajectoryLevelPoint f p r c w a ∈ φ.unstableSet p ∩ φ.stableSet r := by
  obtain ⟨y, hy, hwy⟩ := mem_trajectoryRecords.1 hw
  have hxc : ∀ (j : Fin 2) t, φ t (![p, r] j) = ![p, r] j := fun j t ↦ by
    fin_cases j
    exacts [fixed_of_mem_unstableSet hy.1 t, fixed_of_mem_stableSet hy.2 t]
  exact (brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet (k := 1) (x := ![p, r])
    (z := ![y]) hf hstrict hdense rfl rfl hxc (fun j ↦ by fin_cases j; exact hpr)
    (fun j ↦ by fin_cases j; exact hy) (fun i ↦ ⟨(hwy i).1, 0, (hwy i).2⟩) (j := 0) ha).1

/-- **A broken trajectory contains the whole orbit of each of its points that the flow moves.**
If `w` records a broken trajectory on levels dense between `f r` and `f p`, and `φ` moves its
point on the level `a`, then for every time `t` the point of the broken trajectory on the level of
the image of that point at time `t` is that image. -/
theorem brokenTrajectoryLevelPoint_apply_flow (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (ha : a ∈ Icc (f r) (f p))
    (hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a) (t : ℝ) :
    φ.brokenTrajectoryLevelPoint f p r c w (f (φ t (φ.brokenTrajectoryLevelPoint f p r c w a))) =
      φ t (φ.brokenTrajectoryLevelPoint f p r c w a) := by
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := mem_brokenTrajectoryRecords.1 hw
  obtain ⟨s, hs⟩ := hmove
  rcases exists_brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hrec ha with
    ⟨l, hl⟩ | ⟨j, s', hs'⟩
  · exact absurd (hl ▸ hxc l s) (hl ▸ hs)
  · rw [← hs', ← map_add]
    exact brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hrec
      (Or.inr ⟨j, t + s', rfl⟩)

/-- **Records with the same point on a trajectory agree along it.** Two records of broken
trajectories from `p` to `r`, on levels dense between `f r` and `f p`, with the same point on the
level `a`, where that point lies on a trajectory from `q₁` to `q₂ ≠ q₁`, have the same points on
every level between `f q₂` and `f q₁`. -/
theorem brokenTrajectoryLevelPoint_eq_of_eq {w' : ι → M}
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (hw' : w' ∈ φ.brokenTrajectoryRecords f p r c) (ha : a ∈ Icc (f r) (f p))
    (heq : φ.brokenTrajectoryLevelPoint f p r c w a = φ.brokenTrajectoryLevelPoint f p r c w' a)
    {q₁ q₂ : M} (hq : q₁ ≠ q₂)
    (hm : φ.brokenTrajectoryLevelPoint f p r c w a ∈ φ.unstableSet q₁ ∩ φ.stableSet q₂) {b : ℝ}
    (hb : b ∈ Ioo (f q₂) (f q₁)) :
    φ.brokenTrajectoryLevelPoint f p r c w b = φ.brokenTrajectoryLevelPoint f p r c w' b := by
  have hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a := by
    by_contra! hfix
    exact hq ((eq_of_mem_unstableSet hfix hm.1).symm.trans (eq_of_mem_stableSet hfix hm.2))
  obtain ⟨t, rfl⟩ := exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.comp (φ.continuous continuous_id continuous_const)) hf.continuousAt hf.continuousAt hm
    ⟨hb.1, hb.2⟩
  rw [brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw ha hmove, heq,
    brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw' ha (heq ▸ hmove)]

omit hf hstrict [T2Space M] in
/-- Above the level of `p`, the point of a recorded broken trajectory is `p`. -/
theorem brokenTrajectoryLevelPoint_of_apply_le (h : f p ≤ a) :
    φ.brokenTrajectoryLevelPoint f p r c w a = p := by
  simp only [brokenTrajectoryLevelPoint, h, ↓reduceIte]

/-- Below the level of `r`, the point of a recorded broken trajectory is `r`. -/
theorem brokenTrajectoryLevelPoint_of_le_apply (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (h : a ≤ f r) : φ.brokenTrajectoryLevelPoint f p r c w a = r := by
  by_cases hp : f p ≤ a
  · -- Then `f p = f r`, and the point is `p`, which is also the point on the level of `r`.
    have hrp := value_le_of_mem_brokenTrajectoryRecords hf (antitone_apply_of_strictAnti hstrict) hw
    have h' := isLevelPoint_brokenTrajectoryLevelPoint hf hstrict hw a
    rw [min_eq_right hp, max_eq_right hrp] at h'
    obtain ⟨k, x, z, -, hxk, -, hxne, hz, -, hm, hfm⟩ := h'
    refine (eq_of_onChain hf hstrict hxne hz hm (Or.inl ⟨_, rfl⟩) ?_).trans hxk
    rw [hfm, hxk]
    exact le_antisymm (hp.trans h) hrp
  · simp only [brokenTrajectoryLevelPoint, hp, h, ↓reduceIte]

end LevelPoint

end Flow

end
