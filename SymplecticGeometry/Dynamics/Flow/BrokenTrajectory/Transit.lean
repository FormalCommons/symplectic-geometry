/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
public import TauCeti.Dynamics.Flow.LevelCrossing
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic

/-!
# Transit times of broken trajectories between two levels

Let `φ` be a flow of `ℝ` on a space `M` and `f : M → ℝ` a continuous function that decreases
strictly along the orbit of each point that `φ` moves. The time `Flow.levelTransitTime φ f b x`
that the orbit of `x` takes to reach the level `b` of `f` is Tau Ceti's crossing time
`Flow.levelCrossingTime φ f b x` when the orbit meets that level, and `⊤ : EReal` when it never
does. For `b < f x` it is positive, it is beyond a real time `a` exactly when the orbit is still
above the level at the time `a`, and it is continuous in `x` (`Flow.continuousAt_levelTransitTime`).
The proof of continuity follows that of Tau Ceti's `Flow.continuousOn_levelCrossingTime`, on the
open set of points above the level and with the value `⊤` allowed.

For a record `w` of a broken trajectory from `p` to `r`, the transit time
`Flow.brokenTrajectoryTransitTime φ f p r c w a b` from the level `a` to a lower level `b` is the
time that the orbit of its point on the level `a` takes to reach the level `b`. When it is finite,
the flow carries the point on the level `a` to the point on the level `b` in that time; it is `⊤`
exactly when the broken trajectory passes through a rest point on a level between `b` and `a`; and
on a compact Hausdorff space with isolated rest points it is continuous on the records of broken
trajectories, as a function to `EReal`.

## Main declarations

In the namespace `Flow`:

* `levelTransitTime φ f b x`: the time that the orbit of `x` takes to reach the level `b`, or `⊤`.
* `coe_lt_levelTransitTime_iff`, `levelTransitTime_pos`, `continuousAt_levelTransitTime`.
* `brokenTrajectoryTransitTime φ f p r c w a b`: the transit time of a recorded broken trajectory
  from the level `a` to the level `b`.
* `brokenTrajectoryLevelPoint_eq_flow_of_brokenTrajectoryTransitTime_eq`: a finite transit time
  carries the point on the level `a` to the point on the level `b`.
* `brokenTrajectoryTransitTime_eq_top_iff`: the transit time is `⊤` exactly when the broken
  trajectory passes through a rest point on a level in `[b, a]`.
* `continuousOn_brokenTrajectoryTransitTime`: it is continuous on the records.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Filter Set Topology

namespace Flow

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ} {b : ℝ} {x : M}

/-! ### The time to reach a level -/

section LevelTransit

variable (φ f) in
/-- The time that the orbit of `x` takes to reach the level `b` of `f`: the crossing time
`Flow.levelCrossingTime φ f b x` if the orbit meets that level, and `⊤` if it never does. -/
noncomputable def levelTransitTime (b : ℝ) (x : M) : EReal :=
  open Classical in if ∃ t, f (φ t x) = b then (levelCrossingTime φ f b x : EReal) else ⊤

theorem levelTransitTime_of_exists (h : ∃ t, f (φ t x) = b) :
    levelTransitTime φ f b x = levelCrossingTime φ f b x := by
  simp only [levelTransitTime, h, ↓reduceIte]

theorem levelTransitTime_eq_top_iff : levelTransitTime φ f b x = ⊤ ↔ ∀ t, f (φ t x) ≠ b := by
  by_cases h : ∃ t, f (φ t x) = b
  · rw [levelTransitTime_of_exists h]
    exact ⟨fun h' ↦ absurd h' (EReal.coe_ne_top _), fun h' ↦ absurd h (not_exists.2 h')⟩
  · simp only [levelTransitTime, h, ↓reduceIte, true_iff]
    exact fun t ht ↦ h ⟨t, ht⟩

theorem bot_lt_levelTransitTime : ⊥ < levelTransitTime φ f b x := by
  unfold levelTransitTime
  split_ifs
  exacts [EReal.bot_lt_coe _, bot_lt_top]

/-- At a finite transit time, the orbit lies on the level. -/
theorem apply_flow_of_levelTransitTime_eq {t : ℝ} (h : levelTransitTime φ f b x = t) :
    f (φ t x) = b := by
  by_cases hex : ∃ t, f (φ t x) = b
  · rw [levelTransitTime_of_exists hex, EReal.coe_eq_coe_iff] at h
    exact h ▸ apply_flow_levelCrossingTime hex
  · simp only [levelTransitTime, hex, ↓reduceIte] at h
    exact absurd h.symm (EReal.coe_ne_top t)

/-- Along an orbit on which `f` is strictly decreasing, the transit time is the time at which the
orbit lies on the level. -/
theorem levelTransitTime_eq_coe_iff (hanti : StrictAnti fun t ↦ f (φ t x)) {t : ℝ} :
    levelTransitTime φ f b x = t ↔ f (φ t x) = b := by
  refine ⟨apply_flow_of_levelTransitTime_eq, fun h ↦ ?_⟩
  rw [levelTransitTime_of_exists ⟨t, h⟩, EReal.coe_eq_coe_iff,
    ← eq_levelCrossingTime_iff hanti ⟨t, h⟩ |>.2 h]

variable (hf : Continuous f) (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
include hstrict

/-- A point whose orbit meets a level other than its own is moved by `φ`, so `f` decreases
strictly along its orbit. -/
theorem strictAnti_apply_flow_of_apply_flow_eq {t : ℝ} (ht : f (φ t x) = b) (hb : b ≠ f x) :
    StrictAnti fun t ↦ f (φ t x) :=
  hstrict x ⟨t, fun h ↦ hb (by rw [← ht, h])⟩

include hf

/-- **The transit time to a lower level is beyond a time exactly when the orbit is still above the
level at that time.** -/
theorem coe_lt_levelTransitTime_iff (hx : b < f x) {a : ℝ} :
    (a : EReal) < levelTransitTime φ f b x ↔ b < f (φ a x) := by
  have hanti := antitone_apply_of_strictAnti hstrict
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hle
    push Not at hle
    rcases le_or_gt a 0 with ha | ha
    · exact hle.not_gt (hx.trans_le (by simpa only [φ.map_zero_apply] using hanti x ha))
    obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc' ha.le
      (hf.comp (φ.continuous continuous_id continuous_const)).continuousOn
      ⟨hle, by simpa only [id_eq, φ.map_zero_apply, Function.comp_apply] using hx.le⟩
    have hs' : levelTransitTime φ f b x = s :=
      (levelTransitTime_eq_coe_iff (strictAnti_apply_flow_of_apply_flow_eq hstrict hsb hx.ne)).2
        hsb
    rw [hs', EReal.coe_lt_coe_iff] at h
    exact h.not_ge hs.2
  · by_contra hle
    push Not at hle
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, levelTransitTime φ f b x = σ := by
      by_cases hex : ∃ t, f (φ t x) = b
      · exact ⟨_, levelTransitTime_of_exists hex⟩
      · simp only [levelTransitTime, hex, ↓reduceIte, top_le_iff] at hle
        exact absurd hle (EReal.coe_ne_top a)
    rw [hσ, EReal.coe_le_coe_iff] at hle
    exact h.not_ge ((hanti x hle).trans (apply_flow_of_levelTransitTime_eq hσ).le)

/-- The transit time to a lower level is positive. -/
theorem levelTransitTime_pos (hx : b < f x) : 0 < levelTransitTime φ f b x := by
  rw [← EReal.coe_zero, coe_lt_levelTransitTime_iff hf hstrict hx, φ.map_zero_apply]
  exact hx

/-- **The transit time to a lower level depends continuously on the point**, with the value `⊤`
for the points whose orbits never reach the level. -/
theorem continuousAt_levelTransitTime (hx : b < f x) :
    ContinuousAt (levelTransitTime φ f b) x := by
  have hval (t : ℝ) : Continuous fun y ↦ f (φ t y) :=
    hf.comp (φ.continuous continuous_const continuous_id)
  have habove : ∀ᶠ y in 𝓝 x, b < f y := hf.continuousAt.eventually (eventually_gt_nhds hx)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · induction a using EReal.rec with
    | bot => exact Eventually.of_forall fun _ ↦ bot_lt_levelTransitTime
    | top => exact absurd ha not_top_lt
    | coe a =>
      filter_upwards [habove, (hval a).continuousAt.eventually
        (eventually_gt_nhds ((coe_lt_levelTransitTime_iff hf hstrict hx).1 ha))] with y hy hya
      exact (coe_lt_levelTransitTime_iff hf hstrict hy).2 hya
  · obtain ⟨a₁, h₁, h₁a⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    obtain ⟨a₂, h₂, h₂₁⟩ := EReal.lt_iff_exists_real_btwn.1 h₁
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, levelTransitTime φ f b x = σ := by
      by_cases hex : ∃ t, f (φ t x) = b
      · exact ⟨_, levelTransitTime_of_exists hex⟩
      · simp only [levelTransitTime, hex, ↓reduceIte] at h₂
        exact absurd h₂ not_top_lt
    have hstrx := strictAnti_apply_flow_of_apply_flow_eq hstrict
      (apply_flow_of_levelTransitTime_eq hσ) hx.ne
    have h₂b : f (φ a₂ x) ≤ b := not_lt.1 fun h ↦
      (coe_lt_levelTransitTime_iff hf hstrict hx).2 h |>.not_ge h₂.le
    have h₁b : f (φ a₁ x) < b :=
      (hstrx (EReal.coe_lt_coe_iff.1 h₂₁)).trans_le h₂b
    filter_upwards [habove, (hval a₁).continuousAt.eventually (eventually_lt_nhds h₁b)] with y hy
      hya
    exact (not_lt.1 fun h ↦ ((coe_lt_levelTransitTime_iff hf hstrict hy).1 h).not_gt hya).trans_lt
      h₁a

end LevelTransit

/-! ### Transit times of broken trajectories -/

section BrokenTrajectory

variable {ι : Type*} {p r : M} {c : ι → ℝ} {w : ι → M} {a : ℝ}

variable (φ f) in
/-- **The transit time from the level `a` to the level `b` of the broken trajectory from `p` to `r`
recorded by `w`**: the time that the orbit of its point on the level `a` takes to reach the level
`b`, or `⊤` if it never does. -/
noncomputable def brokenTrajectoryTransitTime (p r : M) (c : ι → ℝ) (w : ι → M) (a b : ℝ) :
    EReal :=
  levelTransitTime φ f b (φ.brokenTrajectoryLevelPoint f p r c w a)

theorem brokenTrajectoryTransitTime_def :
    φ.brokenTrajectoryTransitTime f p r c w a b =
      levelTransitTime φ f b (φ.brokenTrajectoryLevelPoint f p r c w a) :=
  (rfl)

variable [T2Space M] (hf : Continuous f)
  (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
include hf hstrict

omit [T2Space M] in
/-- The transit time of a recorded broken trajectory from the level `a` to a lower level `b`,
between the levels of its ends, is positive. -/
theorem brokenTrajectoryTransitTime_pos (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (ha : a ∈ Icc (f r) (f p)) (hba : b < a) :
    0 < φ.brokenTrajectoryTransitTime f p r c w a b :=
  levelTransitTime_pos hf hstrict (by rwa [apply_brokenTrajectoryLevelPoint hf hstrict hw ha])

/-- **A finite transit time carries the point on one level to the point on the other.** If the
transit time of a recorded broken trajectory from the level `a` to a level `b ≠ a` is a real
number `t`, the flow carries its point on the level `a` in the time `t` to its point on the level
`b`. -/
theorem brokenTrajectoryLevelPoint_eq_flow_of_brokenTrajectoryTransitTime_eq
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (ha : a ∈ Icc (f r) (f p)) (hba : b ≠ a) {t : ℝ}
    (ht : φ.brokenTrajectoryTransitTime f p r c w a b = t) :
    φ.brokenTrajectoryLevelPoint f p r c w b =
      φ t (φ.brokenTrajectoryLevelPoint f p r c w a) := by
  have hft := apply_flow_of_levelTransitTime_eq ht
  have hmove : ∃ s, φ s (φ.brokenTrajectoryLevelPoint f p r c w a) ≠
      φ.brokenTrajectoryLevelPoint f p r c w a := ⟨t, fun h ↦ hba (by
    rw [← hft, h, apply_brokenTrajectoryLevelPoint hf hstrict hw ha])⟩
  have := brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw hmove t
  rwa [hft] at this

/-- **The transit time is infinite exactly when the broken trajectory rests between the levels.**
For a record of a broken trajectory from `p` to `r` on levels dense between `f r` and `f p`, a level
`a` between `f r` and `f p` and a level `b < a`, the transit time from the level `a` to the level
`b` is `⊤` exactly when the point of the broken trajectory on some level in `[b, a]` is a rest
point. -/
theorem brokenTrajectoryTransitTime_eq_top_iff (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (ha : a ∈ Icc (f r) (f p)) (hba : b < a) :
    φ.brokenTrajectoryTransitTime f p r c w a b = ⊤ ↔
      ∃ d ∈ Icc b a, ∀ t, φ t (φ.brokenTrajectoryLevelPoint f p r c w d) =
        φ.brokenTrajectoryLevelPoint f p r c w d := by
  obtain ⟨m, hm⟩ : ∃ m, φ.brokenTrajectoryLevelPoint f p r c w a = m := ⟨_, rfl⟩
  have hfm : f m = a := hm ▸ apply_brokenTrajectoryLevelPoint hf hstrict hw ha
  have hanti := antitone_apply_of_strictAnti hstrict
  have hcont : Continuous fun t ↦ f (φ t m) := hf.comp (φ.continuous continuous_id continuous_const)
  rw [brokenTrajectoryTransitTime_def, levelTransitTime_eq_top_iff, hm]
  constructor
  · intro hne
    by_cases hmove : ∃ s, φ s m ≠ m
    swap
    · push Not at hmove
      exact ⟨a, right_mem_Icc.2 hba.le, hm ▸ hmove⟩
    -- The orbit of `m` stays above the level `b`, and ends at a rest point of the chain.
    have habove : ∀ t, b < f (φ t m) := fun t ↦ by
      by_contra hle
      push Not at hle
      rcases le_or_gt t 0 with ht | ht
      · have : f m ≤ f (φ t m) := by simpa only [φ.map_zero_apply] using hanti m ht
        rw [hfm] at this
        exact hle.not_gt (hba.trans_le this)
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht.le hcont.continuousOn
        ⟨hle, by rw [φ.map_zero_apply, hfm]; exact hba.le⟩
      exact hne s hs
    obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := mem_brokenTrajectoryRecords.1 hw
    rcases exists_brokenTrajectoryLevelPoint_eq (a := a) hf hstrict hdense hx0 hxk hxc hxne hz
        hrec with ⟨l, hl⟩ | ⟨j, s, hs⟩
    · rw [hm] at hl
      exact absurd (fun t ↦ hl ▸ hxc l t) (not_forall.2 hmove)
    rw [hm] at hs
    have hms : m ∈ φ.stableSet (x j.succ) := hs ▸ isInvariant_stableSet φ _ s (hz j).2
    have hlim : Tendsto (fun t ↦ f (φ t m)) atTop (𝓝 (f (x j.succ))) :=
      hf.continuousAt.tendsto.comp (mem_stableSet.1 hms)
    refine ⟨f (x j.succ), ⟨ge_of_tendsto' hlim fun t ↦ (habove t).le, ?_⟩, ?_⟩
    · calc f (x j.succ) ≤ f (φ 1 m) := (hanti m).le_of_tendsto hlim 1
        _ ≤ f (φ 0 m) := hanti m zero_le_one
        _ = a := by rw [φ.map_zero_apply, hfm]
    · rw [brokenTrajectoryLevelPoint_eq hf hstrict hdense hx0 hxk hxc hxne hz hrec
        (Or.inl ⟨j.succ, rfl⟩)]
      exact hxc j.succ
  · rintro ⟨d, hd, hfix⟩ t ht
    have ht0 : 0 < t := by
      by_contra h0
      push Not at h0
      have : f m ≤ f (φ t m) := by simpa only [φ.map_zero_apply] using hanti m h0
      rw [ht, hfm] at this
      exact hba.not_ge this
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht0.le hcont.continuousOn
      ⟨ht ▸ hd.1, by rw [φ.map_zero_apply, hfm]; exact hd.2⟩
    have hmove : ∃ s, φ s m ≠ m := ⟨t, fun h ↦ hba.ne (by rw [← ht, h, hfm])⟩
    have hq := brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense hw (hm ▸ hmove) s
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
with the value `⊤` allowed. Let `φ` be a flow on a compact Hausdorff space whose rest points are
isolated. On the records of broken trajectories from `p` to `r` on levels dense between `f r` and
`f p`, the transit time from a level `a` between `f r` and `f p` to a lower level `b` is a
continuous function of the record. -/
theorem continuousOn_brokenTrajectoryTransitTime (hdense : Ioo (f r) (f p) ⊆ closure (range c))
    (ha : a ∈ Icc (f r) (f p)) (hba : b < a) :
    ContinuousOn (fun w ↦ φ.brokenTrajectoryTransitTime f p r c w a b)
      (φ.brokenTrajectoryRecords f p r c) := fun w hw ↦
  (continuousAt_levelTransitTime hf hstrict
    (by rwa [apply_brokenTrajectoryLevelPoint hf hstrict hw ha])).comp_continuousWithinAt
    (((continuousOn_brokenTrajectoryLevelPoint hf hstrict hisol hdense).comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hw ↦ ⟨hw, mem_univ a⟩) w hw)

end BrokenTrajectory

end Flow

end
