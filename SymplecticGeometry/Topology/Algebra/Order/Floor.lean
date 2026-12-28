/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Algebra.Ring.Periodic
import TauCeti.MeasureTheory.Measure.BubblingSet

/-!
# Points of the plane over a finite set, near a point of the plane

Read the plane `ℝ × ℝ` as the universal cover of the cylinder `ℝ × (ℝ / ℤ)`, a point `y` lying over
`(y.1, Int.fract y.2)` in the strip `ℝ × [0, 1)`. This file shows that near any point `z` of the
plane, the points other than `z` do not lie over a given finite set `Z`: the points of `Z` other
than `(z.1, Int.fract z.2)` are at positive distance from it on the cylinder, and the other lifts
of `(z.1, Int.fract z.2)` are at distance at least `1` from `z`. It also carries a limit of a map
of period one in the second coordinate from `(z.1, Int.fract z.2)` over to `z`, and shows that
the points over a countable set form a countable set.

## Main results

* `SymplecticGeometry.eventually_nhdsNE_fract_snd_notMem`: for any `z : ℝ × ℝ` and a finite set
  `Z`, eventually in the punctured neighbourhoods of `z`, `(y.1, Int.fract y.2) ∉ Z`.
* `SymplecticGeometry.tendsto_nhdsNE_of_tendsto_nhdsNE_fract_snd`: a map of period one in the
  second coordinate that tends to `q` at `(z.1, Int.fract z.2)` tends to `q` at `z`.
* `SymplecticGeometry.exists_forall_mem_Ioo_and_mem_of_fract_mem`: a finite set `Z` of points of
  `ℝ × [0, 1)` lies in an open strip `c < y.2 < c + 1` whose closure holds no other point over `Z`.
* `SymplecticGeometry.countable_setOf_fract_snd_mem`: the points `y` with `(y.1, Int.fract y.2)`
  in a countable set `Z` form a countable set.

The first proof applies Tau Ceti's `TauCeti.isOpen_setOf_fract_snd_notMem` to `Z` without
`(z.1, Int.fract z.2)`. The second translates by `(0, ⌊z.2⌋)` and takes the integer periods from
Tau Ceti's `Function.apply_add_int_mul_of_periodic`.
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

/-- A map `v` on the plane of period one in its second coordinate that tends to `q` in the
punctured neighbourhoods of `(z.1, Int.fract z.2)` also tends to `q` in the punctured
neighbourhoods of `z`. -/
theorem tendsto_nhdsNE_of_tendsto_nhdsNE_fract_snd {X : Type*} [TopologicalSpace X]
    {v : ℝ × ℝ → X} (hv : ∀ s t, v (s, t + 1) = v (s, t)) {z : ℝ × ℝ} {q : X}
    (h : Tendsto v (𝓝[≠] (z.1, Int.fract z.2)) (𝓝 q)) : Tendsto v (𝓝[≠] z) (𝓝 q) := by
  set c : ℝ × ℝ := (0, (⌊z.2⌋ : ℝ))
  have hc : z - c = (z.1, Int.fract z.2) := by
    ext
    · simp [c]
    · simp only [c, Prod.snd_sub, Int.self_sub_floor]
  have ht : Tendsto (· - c) (𝓝[≠] z) (𝓝[≠] (z.1, Int.fract z.2)) := by
    rw [← hc]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right c).tendsto z).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy h ↦ hy (sub_left_injective h))
  -- `v` has every integer as a period in its second coordinate.
  have hvc : v ∘ (· - c) = v := funext fun y ↦ by
    have h := Function.apply_add_int_mul_of_periodic hv ⌊z.2⌋ y.1 (y.2 - ⌊z.2⌋)
    simp only [mul_one, sub_add_cancel] at h
    rw [Function.comp_apply, show y - c = (y.1, y.2 - ⌊z.2⌋) by ext <;> simp [c]]
    exact h.symm
  rw [← hvc]
  exact h.comp ht

/-- **A strip that holds a finite set of the unit strip and none of its other translates.** For a
finite set `Z` of points of `ℝ × [0, 1)` there is `c` such that every point of `Z` has its second
coordinate in `(c, c + 1)`, and every point `y` with second coordinate in `[c, c + 1]` whose
reduction `(y.1, Int.fract y.2)` lies in `Z` lies itself in `Z`. -/
theorem exists_forall_mem_Ioo_and_mem_of_fract_mem {Z : Finset (ℝ × ℝ)}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) :
    ∃ c : ℝ, (∀ z ∈ Z, z.2 ∈ Ioo c (c + 1)) ∧
      ∀ y : ℝ × ℝ, y.2 ∈ Icc c (c + 1) → (y.1, Int.fract y.2) ∈ Z → y ∈ Z := by
  obtain ⟨τ, hτ1, hτ⟩ : ∃ τ : ℝ, τ < 1 ∧ ∀ z ∈ Z, z.2 ≤ τ := by
    refine ⟨(insert 0 (Z.image Prod.snd)).max' (by simp), ?_,
      fun z hz ↦ Finset.le_max' _ _ (by simpa using Or.inr ⟨z.1, hz⟩)⟩
    rcases Finset.mem_insert.1 (Finset.max'_mem (insert 0 (Z.image Prod.snd)) (by simp))
      with h0 | hmem
    · rw [h0]; exact one_pos
    · obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 hmem
      rw [← hz']; exact (hZ hz).2.2
  refine ⟨(τ - 1) / 2, fun z hz ↦ ⟨by linarith [(hZ hz).2.1], by linarith [hτ z hz]⟩,
    fun y hy hmem ↦ ?_⟩
  have hfl := Int.fract_add_floor y.2
  have hw2 : Int.fract y.2 ≤ τ := hτ _ hmem
  rcases lt_trichotomy ⌊y.2⌋ 0 with hn | hn | hn
  · have : (⌊y.2⌋ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hn
    linarith [hy.1]
  · have hy' : (y.1, Int.fract y.2) = y := by
      ext
      · rfl
      · rw [hn, Int.cast_zero, add_zero] at hfl; exact hfl
    rwa [hy'] at hmem
  · have : (1 : ℝ) ≤ ⌊y.2⌋ := by exact_mod_cast hn
    linarith [hy.2, Int.fract_nonneg y.2]

/-- The points `y` of the plane with `(y.1, Int.fract y.2)` in a countable set `Z` form a countable
set: they lie among the translates `z + (0, n)`, `z ∈ Z`, `n ∈ ℤ`. -/
theorem countable_setOf_fract_snd_mem {Z : Set (ℝ × ℝ)} (hZ : Z.Countable) :
    {y : ℝ × ℝ | (y.1, Int.fract y.2) ∈ Z}.Countable := by
  refine ((hZ.prod (countable_univ (α := ℤ))).image
    fun p : (ℝ × ℝ) × ℤ ↦ p.1 + ((0 : ℝ), (p.2 : ℝ))).mono fun y hy ↦ ?_
  refine ⟨((y.1, Int.fract y.2), ⌊y.2⌋), ⟨hy, mem_univ _⟩, ?_⟩
  ext
  · simp
  · simp [Int.fract_add_floor]

end SymplecticGeometry

end
