/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.MeasureTheory.Measure.BubblingSet

/-!
# Points of the plane over a finite set, near a point of the plane

Read the plane `ℝ × ℝ` as the universal cover of the cylinder `ℝ × (ℝ / ℤ)`, a point `y` lying over
`(y.1, Int.fract y.2)` in the strip `ℝ × [0, 1)`. This file shows that near any point `z` of the
plane, the points other than `z` do not lie over a given finite set `Z`: the points of `Z` other
than `(z.1, Int.fract z.2)` are at positive distance from it on the cylinder, and the other lifts
of `(z.1, Int.fract z.2)` are at distance at least `1` from `z`.

## Main results

* `SymplecticGeometry.eventually_nhdsNE_fract_snd_notMem`: for any `z : ℝ × ℝ` and a finite set
  `Z`, eventually in the punctured neighbourhoods of `z`, `(y.1, Int.fract y.2) ∉ Z`.

The proof applies Tau Ceti's `TauCeti.isOpen_setOf_fract_snd_notMem` to `Z` without
`(z.1, Int.fract z.2)`.
-/

public section

open Filter Metric Set Topology

namespace SymplecticGeometry

/-- Near any point `z` of the plane, every point `y ≠ z` lies off a finite set `Z` after reduction
of its second coordinate modulo `1`: `(y.1, Int.fract y.2) ∉ Z`. -/
theorem eventually_nhdsNE_fract_snd_notMem (Z : Finset (ℝ × ℝ)) (z : ℝ × ℝ) :
    ∀ᶠ y in 𝓝[≠] z, (y.1, Int.fract y.2) ∉ Z := by
  classical
  filter_upwards [nhdsWithin_le_nhds ((TauCeti.isOpen_setOf_fract_snd_notMem
      (Z.erase (z.1, Int.fract z.2))).mem_nhds (by simp)),
    nhdsWithin_le_nhds (ball_mem_nhds z one_pos), self_mem_nhdsWithin]
    with y hy hy1 (hyz : y ≠ z) hyZ
  -- A point over `(z.1, fract z.2)` at distance less than `1` from `z` is `z`.
  have hyz' : (y.1, Int.fract y.2) = (z.1, Int.fract z.2) := by
    by_contra h
    exact hy (Finset.mem_erase.2 ⟨h, hyZ⟩)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hyz'
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h2
  have h3 : |y.2 - z.2| < 1 := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy1
    exact hy1.2
  rw [hk, abs_lt] at h3
  have hk0 : k = 0 := by
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
    omega
  rw [hk0, Int.cast_zero, sub_eq_zero] at hk
  exact hyz (Prod.ext h1 hk)

end SymplecticGeometry

end
