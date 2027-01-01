/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
public import TauCeti.Dynamics.Flow.ExitTime
public import TauCeti.Dynamics.Flow.LevelCrossing
import Mathlib.Topology.Order.IntermediateValue
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Dynamics.Flow.SuperlevelExit

/-!
# Transit times of broken trajectories between two levels

Let `φ` be a flow of `ℝ` on a space `M` and `f : M → ℝ` a continuous function that decreases
strictly along the orbit of each point that `φ` moves. For a record `w` of a broken trajectory from
`p` to `r`, the transit time `Flow.brokenTrajectoryTransitTime φ f p r c w a b ∈ [0, ∞]` from the
level `a` to a lower level `b` is Tau Ceti's exit time `Flow.exitTime` from the superlevel set
`{b ≤ f}` of the point of the broken trajectory on the level `a`: the time that the orbit of that
point takes to reach the level `b`, and `∞` if it never does.

The transit time is positive. When it is finite, the flow carries the point on the level `a` in
that time to the point on the level `b`; for an unbroken trajectory through `z` it is the
difference of Tau Ceti's crossing times `Flow.levelCrossingTime` of the two levels from `z`. It is
`∞` exactly when the broken trajectory passes through a rest point on a level between `b` and `a`,
and on a compact Hausdorff space with isolated rest points it is continuous on the records of
broken trajectories, as a function to `[0, ∞]`. The properties of the exit time used here are in
`SymplecticGeometry/Dynamics/Flow/SuperlevelExit.lean`.

## Main declarations

In the namespace `Flow`:

* `brokenTrajectoryTransitTime φ f p r c w a b`: the transit time of a recorded broken trajectory
  from the level `a` to the level `b`.
* `brokenTrajectoryLevelPoint_eq_flow_toReal_brokenTrajectoryTransitTime`: a finite transit time
  carries the point on the level `a` to the point on the level `b`.
* `brokenTrajectoryTransitTime_eq_ofReal_sub_levelCrossingTime`: for an unbroken trajectory, the
  transit time is the difference of the crossing times of the two levels.
* `levelCrossingTime_brokenTrajectoryLevelPoint_eq_toReal_brokenTrajectoryTransitTime`: for an
  unbroken trajectory, the real transit time is the crossing time of the lower level from the point
  on the upper one.
* `brokenTrajectoryTransitTime_eq_top_iff`: the transit time is `∞` exactly when the broken
  trajectory passes through a rest point on a level in `[b, a]`.
* `continuousOn_brokenTrajectoryTransitTime`: it is continuous on the records.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Flow

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ} {b : ℝ}

/-! ### Transit times of broken trajectories -/

section BrokenTrajectory

variable {ι : Type*} {p r : M} {c : ι → ℝ} {w : ι → M} {a : ℝ}

variable (φ f) in
/-- **The transit time from the level `a` to the level `b` of the broken trajectory from `p` to `r`
recorded by `w`**: the exit time from the superlevel set `{b ≤ f}` of its point on the level `a`,
that is the time that the orbit of that point takes to reach the level `b`, or `∞` if it never
does. -/
noncomputable def brokenTrajectoryTransitTime (p r : M) (c : ι → ℝ) (w : ι → M) (a b : ℝ) :
    ℝ≥0∞ :=
  φ.exitTime (f ⁻¹' Ici b) (φ.brokenTrajectoryLevelPoint f p r c w a)

theorem brokenTrajectoryTransitTime_def :
    φ.brokenTrajectoryTransitTime f p r c w a b =
      φ.exitTime (f ⁻¹' Ici b) (φ.brokenTrajectoryLevelPoint f p r c w a) :=
  (rfl)

variable [T2Space M] (hf : Continuous f)
  (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
include hf hstrict

omit [T2Space M] in
/-- The transit time of a recorded broken trajectory from a level `a` between the levels of its
ends to a lower level `b` is positive. -/
theorem brokenTrajectoryTransitTime_pos (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (ha : a ∈ Icc (f r) (f p)) (hba : b < a) :
    0 < φ.brokenTrajectoryTransitTime f p r c w a b :=
  exitTime_preimage_Ici_pos (antitone_apply_of_strictAnti (hstrict _)) hf
    (by rwa [apply_brokenTrajectoryLevelPoint hf hstrict hw ha])

/-- **A finite transit time carries the point on one level to the point on the other.** If the
transit time of a recorded broken trajectory from the level `a` to a level `b ≤ a` is finite, the
flow carries its point on the level `a` in that time to its point on the level `b`. -/
theorem brokenTrajectoryLevelPoint_eq_flow_toReal_brokenTrajectoryTransitTime
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (ha : a ∈ Icc (f r) (f p)) (hba : b ≤ a)
    (hT : φ.brokenTrajectoryTransitTime f p r c w a b ≠ ∞) :
    φ.brokenTrajectoryLevelPoint f p r c w b =
      φ (φ.brokenTrajectoryTransitTime f p r c w a b).toReal
        (φ.brokenTrajectoryLevelPoint f p r c w a) := by
  obtain ⟨m, hm⟩ : ∃ m, φ.brokenTrajectoryLevelPoint f p r c w a = m := ⟨_, rfl⟩
  have hfm : f m = a := hm ▸ apply_brokenTrajectoryLevelPoint hf hstrict hw ha
  rw [brokenTrajectoryTransitTime_def, hm] at hT ⊢
  have hft := apply_flow_toReal_exitTime_preimage_Ici (antitone_apply_of_strictAnti (hstrict _)) hf
    (hfm ▸ hba) hT
  by_cases hmove : ∃ s, φ s m ≠ m
  · have := brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw (hm.symm ▸ hmove)
      (φ.exitTime (f ⁻¹' Ici b) m).toReal
    rwa [hm, hft] at this
  · -- a rest point on the level `a` is on the level `b` only for `b = a`
    push Not at hmove
    have hab : b = a := by rw [← hft, hmove, hfm]
    rw [hab, hm, hmove]

/-- **The transit time of an unbroken trajectory is the difference of the crossing times.** Let
`w` record the trajectory from `p` to `r` through `z`, on levels dense between `f r` and
`f p`. For levels `b < a` strictly between `f r` and `f p`, the transit time from the level `a` to
the level `b` is the difference of the crossing times of the levels `b` and `a` from `z`. -/
theorem brokenTrajectoryTransitTime_eq_ofReal_sub_levelCrossingTime
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) {z : M}
    (hz : z ∈ φ.unstableSet p ∩ φ.stableSet r) (hw : ∀ i, f (w i) = c i ∧ ∃ t, φ t z = w i)
    (ha : a ∈ Ioo (f r) (f p)) (hb : b ∈ Ioo (f r) (f p)) (hba : b < a) :
    φ.brokenTrajectoryTransitTime f p r c w a b =
      ENNReal.ofReal (levelCrossingTime φ f b z - levelCrossingTime φ f a z) := by
  have hpr : p ≠ r := ne_of_apply_ne f (ha.1.trans ha.2).ne'
  have hτa := hf.apply_flow_levelCrossingTime_of_mem_unstableSet_inter_stableSet hz ⟨ha.1, ha.2⟩
  have hτb := hf.apply_flow_levelCrossingTime_of_mem_unstableSet_inter_stableSet hz ⟨hb.1, hb.2⟩
  -- the orbit of `z` meets two distinct levels, so `φ` moves `z`
  have hzs : StrictAnti fun t ↦ f (φ t z) := hstrict z (by
    by_contra! h
    rw [h] at hτa hτb
    exact hba.ne (hτb.symm.trans hτa))
  have hlt : levelCrossingTime φ f a z < levelCrossingTime φ f b z :=
    hzs.lt_iff_gt.1 (hτb.trans_lt (hba.trans_eq hτa.symm))
  have hxc := fixed_of_chain (x := ![p, r]) (z := ![z]) fun j ↦ by fin_cases j; exact hz
  have hma := brokenTrajectoryLevelPoint_eq (k := 1) (x := ![p, r]) (z := ![z])
    (m := φ (levelCrossingTime φ f a z) z) hf hstrict hdense rfl rfl hxc
    (fun j ↦ by fin_cases j; exact hpr) (fun j ↦ by fin_cases j; exact hz)
    (fun i ↦ ⟨(hw i).1, 0, (hw i).2⟩) (Or.inr ⟨0, _, rfl⟩)
  rw [hτa] at hma
  rw [brokenTrajectoryTransitTime_def, hma,
    exitTime_preimage_Ici_eq_ofReal_iff hf (hstrict _) (by rwa [hτa]) (sub_nonneg.2 hlt.le),
    ← map_add, sub_add_cancel, hτb]

/-- **The real transit time of an unbroken trajectory is the crossing time of the lower level.**
Let `w` record a trajectory from `p` to `r` on levels dense between `f r` and `f p`. For levels
`b < a` strictly between `f r` and `f p`, the time that the orbit of the point of `w` on the level
`a` takes to reach the level `b` is the real transit time of `w` from `a` to `b`. -/
theorem levelCrossingTime_brokenTrajectoryLevelPoint_eq_toReal_brokenTrajectoryTransitTime
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.trajectoryRecords f p r c)
    (ha : a ∈ Ioo (f r) (f p)) (hb : b ∈ Ioo (f r) (f p)) (hba : b < a) :
    levelCrossingTime φ f b (φ.brokenTrajectoryLevelPoint f p r c w a) =
      (φ.brokenTrajectoryTransitTime f p r c w a b).toReal := by
  have hw' := trajectoryRecords_subset_brokenTrajectoryRecords_of_ne
    (ne_of_apply_ne f (ha.1.trans ha.2).ne') c hw
  obtain ⟨z, hz, hwz⟩ := mem_trajectoryRecords.1 hw
  have hT : φ.brokenTrajectoryTransitTime f p r c w a b ≠ ∞ := by
    rw [brokenTrajectoryTransitTime_eq_ofReal_sub_levelCrossingTime hf hstrict hdense hz hwz ha hb
      hba]
    exact ENNReal.ofReal_ne_top
  -- the flow carries the point on the level `a` to the level `b` in the transit time
  have hfb : f (φ (φ.brokenTrajectoryTransitTime f p r c w a b).toReal
      (φ.brokenTrajectoryLevelPoint f p r c w a)) = b := by
    rw [← brokenTrajectoryLevelPoint_eq_flow_toReal_brokenTrajectoryTransitTime hf hstrict hdense
      hw' (Ioo_subset_Icc_self ha) hba.le hT]
    exact apply_brokenTrajectoryLevelPoint hf hstrict hw' (Ioo_subset_Icc_self hb)
  have hfa := apply_brokenTrajectoryLevelPoint hf hstrict hw' (Ioo_subset_Icc_self ha)
  -- the point on the level `a` is not on the level `b`, so `φ` moves it
  have hmove := hstrict _ ⟨_, fun h ↦ hba.ne (hfb.symm.trans (by rw [h, hfa]))⟩
  exact ((eq_levelCrossingTime_iff hmove ⟨_, hfb⟩).2 hfb).symm

/-- **The transit time is infinite exactly when the broken trajectory rests between the levels.**
For a record of a broken trajectory from `p` to `r` on levels dense between `f r` and `f p`, a level
`a` between `f r` and `f p` and a level `b ≤ a`, the transit time from the level `a` to the level
`b` is `∞` exactly when the point of the broken trajectory on some level in `[b, a]` is a rest
point. -/
theorem brokenTrajectoryTransitTime_eq_top_iff (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (ha : a ∈ Icc (f r) (f p)) (hba : b ≤ a) :
    φ.brokenTrajectoryTransitTime f p r c w a b = ∞ ↔
      ∃ d ∈ Icc b a, ∀ t, φ t (φ.brokenTrajectoryLevelPoint f p r c w d) =
        φ.brokenTrajectoryLevelPoint f p r c w d := by
  obtain ⟨m, hm⟩ : ∃ m, φ.brokenTrajectoryLevelPoint f p r c w a = m := ⟨_, rfl⟩
  have hfm : f m = a := hm ▸ apply_brokenTrajectoryLevelPoint hf hstrict hw ha
  have hanti := fun y ↦ antitone_apply_of_strictAnti (hstrict y)
  simp only [brokenTrajectoryTransitTime_def, hm, exitTime_eq_top_iff, mem_preimage, mem_Ici]
  constructor
  · intro habove
    by_cases hmove : ∃ s, φ s m ≠ m
    swap
    · push Not at hmove
      exact ⟨a, right_mem_Icc.2 hba, hm ▸ hmove⟩
    -- The forward orbit of `m` stays above the level `b`, and ends at a rest point of the chain.
    obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := mem_brokenTrajectoryRecords.1 hw
    rcases exists_brokenTrajectoryLevelPoint_eq (a := a) hf hstrict hdense hx0 hxk hxc hxne hz
        hrec with ⟨l, hl⟩ | ⟨j, s, hs⟩
    · rw [hm] at hl
      exact absurd (fun t ↦ hl ▸ hxc l t) (not_forall.2 hmove)
    rw [hm] at hs
    have hms : m ∈ φ.stableSet (x j.succ) := hs ▸ isInvariant_stableSet φ _ s (hz j).2
    have hlim : Tendsto (fun t ↦ f (φ t m)) atTop (𝓝 (f (x j.succ))) :=
      hf.continuousAt.tendsto.comp (mem_stableSet.1 hms)
    refine ⟨f (x j.succ), ⟨ge_of_tendsto hlim (eventually_atTop.2 ⟨0, habove⟩), ?_⟩, ?_⟩
    · calc f (x j.succ) ≤ f (φ 1 m) := (hanti m).le_of_tendsto hlim 1
        _ ≤ f (φ 0 m) := hanti m zero_le_one
        _ = a := by rw [φ.map_zero_apply, hfm]
    · rw [brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hrec
        (Or.inl ⟨j.succ, rfl⟩)]
      exact hxc j.succ
  · -- An orbit from `m` that went below `b` would cross the level `d` of a rest point.
    rintro ⟨d, hd, hfix⟩ t ht
    refine not_lt.1 fun hlt ↦ ?_
    have hcont : Continuous fun t ↦ f (φ t m) :=
      hf.comp (φ.continuous_eval_const _)
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht hcont.continuousOn
      ⟨hlt.le.trans hd.1, by rw [φ.map_zero_apply, hfm]; exact hd.2⟩
    have hmove : ∃ s, φ s m ≠ m := ⟨t, fun h ↦ by rw [h, hfm] at hlt; exact hlt.not_ge hba⟩
    have hq := brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw (hm.symm ▸ hmove) s
    rw [hm] at hq
    rw [show f (φ s m) = d from hs] at hq
    obtain ⟨u, hu⟩ := hmove
    have hmq : m = φ s m := by
      calc m = φ (-s) (φ s m) := (φ.map_neg_apply_map s m).symm
        _ = φ (-s) (φ.brokenTrajectoryLevelPoint f p r c w d) := by rw [hq]
        _ = φ s m := (hfix _).trans hq
    exact hu (by rw [hmq, ← hq, hfix u])

variable [CompactSpace M] (hisol : ∀ q, (∀ t, φ t q = q) → ∀ᶠ y in 𝓝 q, (∀ t, φ t y = y) → y = q)
include hisol

/-- **The transit time of a broken trajectory depends continuously on the broken trajectory**,
with the value `∞` allowed. Let `φ` be a flow on a compact Hausdorff space whose rest points are
isolated. On the records of broken trajectories from `p` to `r` on levels dense between `f r` and
`f p`, the transit time from a level `a` between `f r` and `f p` to a lower level `b` is a
continuous function of the record. -/
theorem continuousOn_brokenTrajectoryTransitTime (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (ha : a ∈ Icc (f r) (f p)) (hba : b < a) :
    ContinuousOn (fun w ↦ φ.brokenTrajectoryTransitTime f p r c w a b)
      (φ.brokenTrajectoryRecords f p r c) := fun w hw ↦
  (continuousAt_exitTime_preimage_Ici hf hstrict
    (by rwa [apply_brokenTrajectoryLevelPoint hf hstrict hw ha])).comp_continuousWithinAt
    (((continuousOn_brokenTrajectoryLevelPoint hf hstrict hisol hdense).comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hw ↦ ⟨hw, mem_univ a⟩) w hw)

end BrokenTrajectory

end Flow

end
