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
# Points of the plane over a finite set of the strip, near a point of the strip

Read the plane `ℝ × ℝ` as the universal cover of the cylinder `ℝ × (ℝ / ℤ)`, a point `y` lying over
`(y.1, Int.fract y.2)` in the strip `ℝ × [0, 1)`. This file shows that near a point `z` of the
strip, the points other than `z` do not lie over a given finite set `Z` of the strip: the other
points of `Z` are at positive distance from `z` on the cylinder, and the other lifts of `z` are at
distance at least `1`.

## Main results

* `SymplecticGeometry.eventually_nhdsNE_fract_snd_notMem`: for `z.2 ∈ [0, 1)` and a finite set
  `Z`, eventually in the punctured neighbourhoods of `z`, `(y.1, Int.fract y.2) ∉ Z`.

The proof applies Tau Ceti's `TauCeti.isOpen_setOf_fract_snd_notMem` to `Z` without `z`.
-/

public section

open Filter Metric Set Topology

namespace SymplecticGeometry

/-- Near a point `z` of the strip `ℝ × [0, 1)`, every point `y ≠ z` of the plane lies off a finite
set `Z` of the strip after reduction of its second coordinate modulo `1`:
`(y.1, Int.fract y.2) ∉ Z`. -/
theorem eventually_nhdsNE_fract_snd_notMem (Z : Finset (ℝ × ℝ)) {z : ℝ × ℝ}
    (hz : z.2 ∈ Ico (0 : ℝ) 1) : ∀ᶠ y in 𝓝[≠] z, (y.1, Int.fract y.2) ∉ Z := by
  classical
  have hz' : (z.1, Int.fract z.2) = z := Prod.ext rfl (Int.fract_eq_self.2 hz)
  filter_upwards [nhdsWithin_le_nhds ((TauCeti.isOpen_setOf_fract_snd_notMem (Z.erase z)).mem_nhds
    (by simp [hz'])), nhdsWithin_le_nhds (ball_mem_nhds z one_pos), self_mem_nhdsWithin]
    with y hy hy1 (hyz : y ≠ z) hyZ
  -- A point over `z` at distance less than `1` from `z` is `z`.
  have hyz' : (y.1, Int.fract y.2) = z := by
    by_contra h
    exact hy (Finset.mem_erase.2 ⟨h, hyZ⟩)
  have h1 : y.1 = z.1 := by rw [← hyz']
  have h2 : Int.fract y.2 = z.2 := by rw [← hyz']
  refine hyz (Prod.ext h1 ?_)
  have h3 : |y.2 - z.2| < 1 := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy1
    exact hy1.2
  rw [← h2, Int.self_sub_fract, abs_lt] at h3
  have h4 : ⌊y.2⌋ = 0 := by
    have : -1 < ⌊y.2⌋ ∧ ⌊y.2⌋ < 1 := ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
    omega
  rw [← h2, Int.fract, h4, Int.cast_zero, sub_zero]

end SymplecticGeometry

end
