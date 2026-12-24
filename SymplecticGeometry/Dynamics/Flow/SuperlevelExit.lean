/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.ExitTime
import Mathlib.Topology.Semicontinuity.Basic
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import TauCeti.Dynamics.Flow.ExitTime.Level

/-!
# Exit times from closed superlevel sets

Let `φ` be a flow of `ℝ` on a space `M` and `f : M → ℝ` a continuous function. The exit time
`φ.exitTime (f ⁻¹' Ici b) x` of Tau Ceti from the closed superlevel set `{b ≤ f}` is the supremum
of the times up to which the orbit of `x` stays in that set, and it is `∞` when the orbit stays in
`{b ≤ f}` for all times `t ≥ 0`. This file gives it the properties of a time of arrival at the
level `b`.

If `f` is antitone along the orbit of `x`, then for `b < f x` the exit time of `x` is positive
(`Flow.exitTime_preimage_Ici_pos`), and for `b ≤ f x` a finite exit time of `x` is a time at
which its orbit lies on the level `b` (`Flow.apply_flow_toReal_exitTime_preimage_Ici`).

If `f` decreases strictly along the orbit of `x` when `φ` moves `x`, a hypothesis that allows `x`
to be a rest point, then for `b < f x` the exit time of `x` is `t` exactly when its orbit lies on
the level `b` at the time `t` (`Flow.exitTime_preimage_Ici_eq_ofReal_iff`). If this holds at every
point, so that rest points are allowed on the level `b`, the exit time is continuous at each `x`
with `b < f x`, as a map to `[0, ∞]` (`Flow.continuousAt_exitTime_preimage_Ici`).

Tau Ceti proves the analogous statements for the exit time from a band `f⁻¹[a, b]`, under the
hypothesis that the orbits through the lower level all decrease strictly below it, which excludes
rest points there: `Flow.exitTime_preimage_Icc_eq_ofReal_iff` and
`Flow.continuousOn_exitTime_preimage_Icc` (`TauCeti/Dynamics/Flow/ExitTime/Level.lean`). The proofs
here follow theirs, with the strict decrease along the orbit of `x` alone in place of that
hypothesis for the first, and along the orbits of the points moved by `φ` for the second.

## Main results

* `Flow.exitTime_preimage_Ici_pos`: from above the level, the exit time is positive.
* `Flow.apply_flow_toReal_exitTime_preimage_Ici`: at a finite exit time the orbit is on the level.
* `Flow.exitTime_preimage_Ici_eq_ofReal_iff`: the exit time is the time at which the orbit lies on
  the level.
* `Flow.exitTime_preimage_Ici_apply_flow`: the exit time to the level that the orbit reaches at a
  time `t ≥ 0` is `t`.
* `Flow.continuousAt_exitTime_preimage_Ici`: the exit time is continuous at the points above the
  level.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Flow

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ} {b : ℝ} {x : M}

section Antitone

variable (hanti : Antitone fun t ↦ f (φ t x))
include hanti

/-- If `f` is antitone along the orbit of `x`, a time at which that orbit is still in `{b ≤ f}` is
at most the exit time of `x` from `{b ≤ f}`. -/
theorem ofReal_le_exitTime_preimage_Ici {t : ℝ} (ht : b ≤ f (φ t x)) :
    ENNReal.ofReal t ≤ φ.exitTime (f ⁻¹' Ici b) x :=
  ofReal_le_exitTime fun _ hs ↦ mem_preimage.2 (mem_Ici.2 (ht.trans (hanti hs.2)))

variable (hf : Continuous f)
include hf

/-- If `f` is continuous and antitone along the orbit of `x`, and `x` is strictly above the level
`b`, the exit time of `x` from `{b ≤ f}` is positive. -/
theorem exitTime_preimage_Ici_pos (hx : b < f x) : 0 < φ.exitTime (f ⁻¹' Ici b) x := by
  obtain ⟨δ, hδ, hδx⟩ := exists_pos_lt_apply (ϕ := φ) hf hx
  exact (ENNReal.ofReal_pos.2 hδ).trans_le (ofReal_le_exitTime_preimage_Ici hanti hδx.le)

/-- **At a finite exit time the orbit is on the level.** If `f` is continuous and antitone along
the orbit of a point `x` of `{b ≤ f}`, and the exit time of `x` from that set is finite, then the
orbit of `x` lies on the level `b` at that time. -/
theorem apply_flow_toReal_exitTime_preimage_Ici (hx : b ≤ f x)
    (h : φ.exitTime (f ⁻¹' Ici b) x ≠ ∞) :
    f (φ (φ.exitTime (f ⁻¹' Ici b) x).toReal x) = b := by
  set T := (φ.exitTime (f ⁻¹' Ici b) x).toReal
  have hmem := apply_mem_of_le_exitTime (isClosed_Ici.preimage hf) (mem_preimage.2 (mem_Ici.2 hx))
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal h).le
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (mem_Ici.1 (mem_preimage.1 hmem))
  exact (exitTime_preimage_Ici_pos (antitone_apply_flow_of_antitone hanti T) hf hlt).ne'
    (exitTime_flow_exitTime_eq_zero h)

end Antitone

/-- **The exit time is the time of arrival at the level.** Let `f` be continuous, and let it
decrease strictly along the orbit of `x` if `φ` moves `x`. If `x` is strictly above the level `b`
and `t ≥ 0`, the exit time of `x` from `{b ≤ f}` is `t` exactly when the orbit of `x` lies on the
level `b` at the time `t`. -/
theorem exitTime_preimage_Ici_eq_ofReal_iff (hf : Continuous f)
    (hstrict : (∃ t, φ t x ≠ x) → StrictAnti fun t ↦ f (φ t x)) (hx : b < f x) {t : ℝ}
    (ht : 0 ≤ t) :
    φ.exitTime (f ⁻¹' Ici b) x = ENNReal.ofReal t ↔ f (φ t x) = b := by
  have hanti := antitone_apply_of_strictAnti hstrict
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm ?_ (ofReal_le_exitTime_preimage_Ici hanti h.ge)⟩
  · have := apply_flow_toReal_exitTime_preimage_Ici hanti hf hx.le (h ▸ ENNReal.ofReal_ne_top)
    rwa [h, ENNReal.toReal_ofReal ht] at this
  · -- the orbit meets the level `b ≠ f x`, so `φ` moves `x` and `f` decreases strictly along it
    have hs : StrictAnti fun t ↦ f (φ t x) :=
      hstrict ⟨t, fun h' ↦ hx.ne' (by rw [← h, h'])⟩
    refine not_lt.1 fun hlt ↦ ?_
    obtain ⟨r, -, htr, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have htr' : t < r := (ENNReal.ofReal_lt_ofReal_iff'.1 htr).1
    have hmem := apply_mem_of_lt_exitTime (ht.trans htr'.le) hr
    exact (mem_Ici.1 (mem_preimage.1 hmem)).not_gt (h ▸ hs htr')

/-- **The exit time to the level reached at a given time.** If `f` decreases strictly along the
orbit of `x`, then for `t ≥ 0` the exit time of `x` from `{f (φ t x) ≤ f}` is `t`. -/
theorem exitTime_preimage_Ici_apply_flow (hs : StrictAnti fun t ↦ f (φ t x)) {t : ℝ}
    (ht : 0 ≤ t) : φ.exitTime (f ⁻¹' Ici (f (φ t x))) x = ENNReal.ofReal t := by
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (ofReal_le_exitTime_preimage_Ici hs.antitone le_rfl)
  obtain ⟨r, -, htr, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have htr' : t < r := (ENNReal.ofReal_lt_ofReal_iff'.1 htr).1
  exact (mem_Ici.1 (mem_preimage.1 (apply_mem_of_lt_exitTime (ht.trans htr'.le) hr))).not_gt
    (hs htr')

/-- **Continuity of the exit time from a superlevel set.** If `f` is continuous and decreases
strictly along the orbit of each point that `φ` moves, the exit time from `{b ≤ f}` is continuous,
as a map to `[0, ∞]`, at each point strictly above the level `b`. -/
theorem continuousAt_exitTime_preimage_Ici (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) (hx : b < f x) :
    ContinuousAt (φ.exitTime (f ⁻¹' Ici b)) x := by
  have hanti := fun y ↦ antitone_apply_of_strictAnti (hstrict y)
  have hopen : IsOpen (f ⁻¹' Ioi b) := isOpen_Ioi.preimage hf
  have hPx : f ⁻¹' Ici b ∈ 𝓝 x :=
    mem_of_superset (hopen.mem_nhds hx) (preimage_mono Ioi_subset_Ici_self)
  refine continuousAt_iff_lower_upperSemicontinuousAt.2
    ⟨fun r hr ↦ nhdsWithin_eq_nhds.2 hPx ▸ lowerSemicontinuousWithinAt_exitTime ?_ ?_ r hr,
      upperSemicontinuous_exitTime (isClosed_Ici.preimage hf) x⟩
  · -- at a small time `δ > 0` the orbit of `x` is still above `b`, and so are the orbits of the
    -- points near `x`, which then stay in `{b ≤ f}` during `[0, δ]`
    obtain ⟨δ, hδ, hδx⟩ := exists_pos_lt_apply (ϕ := φ) hf hx
    refine ⟨δ, hδ, nhdsWithin_le_nhds ?_⟩
    filter_upwards [((hf.comp (φ.continuous_toFun δ)).tendsto x).eventually (lt_mem_nhds hδx)]
      with y hy s hs
    exact mem_preimage.2 (mem_Ici.2 (hy.le.trans (hanti y hs.2)))
  · -- before its exit time the orbit is strictly above `b`, by the characterization of the exit
    -- time as the time of arrival at the level
    intro s hs hlt
    refine interior_maximal (preimage_mono Ioi_subset_Ici_self) hopen (mem_preimage.2 ?_)
    refine mem_Ioi.2 ((mem_Ici.1 (mem_preimage.1 (apply_mem_of_lt_exitTime hs.le hlt))).lt_of_ne
      fun heq ↦ hlt.ne ?_)
    exact ((exitTime_preimage_Ici_eq_ofReal_iff hf (hstrict x) hx hs.le).2 heq.symm).symm

end Flow

end
