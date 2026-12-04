/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Contour.Crossing.Windows

/-!
# Points of the real line in open intervals

`Set.Finite.exists_ball_subset_Ioo_forall_lt_abs_sub`: for a finite set `A ⊆ ℝ` and `a < b`,
there is a ball `Metric.ball x ρ`, `ρ > 0`, that keeps a distance `ρ` from both ends of
`(a, b)` and whose points are all more than `ρ` away from every point of `A`. A level chosen
anywhere in such a ball then stays clear of `A` and of the ends of the interval.

The radius comes from Tau Ceti's `TauCeti.Contour.exists_common_window_radius`, applied to a single
point `x` of `(a, b)` off `A`; the ball has half that radius.

`Real.exists_injective_forall_mem_Ioo`: for countably many nonempty open intervals `(a i, b i)`
of the real line, there is a point `c i` in each of them, with `c` injective. Its points are
taken in pairwise disjoint dense sets: the point of the `i`-th interval lies in `ℚ + n • √2`,
for `n` the number of `i` in an injection of the index type into `ℕ`. Two such sets for
different `n` are disjoint since `√2` is irrational (`irrational_sqrt_two`).

`Filter.Tendsto.exists_pos_forall_notMem_Ioo`: a real `x` that is no term of a sequence
`b : ℕ → ℝ` tending to infinity is the center of an interval `(x - w, x + w)`, `0 < w ≤ ε`, that
contains no term of `b`. Only finitely many terms lie below `x + 1`, and these keep a positive
distance from `x`.
-/

public section

open Set Function Filter

/-- For a finite set `A` of reals and `a < b`, there are `x` and `ρ > 0` such that the ball
`Metric.ball x ρ` lies in `Ioo (a + ρ) (b - ρ)` and each of its points is more than `ρ` away from
every point of `A`. -/
theorem Set.Finite.exists_ball_subset_Ioo_forall_lt_abs_sub {A : Set ℝ} (hA : A.Finite)
    {a b : ℝ} (hab : a < b) :
    ∃ x, ∃ ρ > 0, Metric.ball x ρ ⊆ Ioo (a + ρ) (b - ρ) ∧
      ∀ y ∈ Metric.ball x ρ, ∀ z ∈ A, ρ < |z - y| := by
  classical
  obtain ⟨x, hx, hxA⟩ : (Ioo a b \ A).Nonempty := ((Ioo_infinite hab).sdiff hA).nonempty
  obtain ⟨r, hr, hab', -, hrA⟩ := TauCeti.Contour.exists_common_window_radius (crossings := {x})
    (P := hA.toFinset) (by simpa using hx) (by simpa using hxA)
  obtain ⟨hax, hxb⟩ := hab' x (Finset.mem_singleton_self x)
  refine ⟨x, r / 2, half_pos hr, fun y hy ↦ ?_, fun y hy z hz ↦ ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    constructor <;> linarith
  · rw [Metric.mem_ball, Real.dist_eq] at hy
    have h1 := hrA x (Finset.mem_singleton_self x) z (hA.mem_toFinset.2 hz)
    have h2 : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
    rw [abs_sub_comm x y, abs_sub_comm y z] at h2
    linarith

/-- If `b : ℕ → ℝ` tends to infinity and `x` is no term of `b`, then for every `ε > 0` there is
`w ∈ (0, ε]` such that no term of `b` lies in `(x - w, x + w)`. -/
theorem Filter.Tendsto.exists_pos_forall_notMem_Ioo {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {x : ℝ} (hx : x ∉ range b) {ε : ℝ} (hε : 0 < ε) :
    ∃ w > 0, w ≤ ε ∧ ∀ k, b k ∉ Ioo (x - w) (x + w) := by
  have hfin : (b '' {k | b k ≤ x + 1}).Finite :=
    ((eventually_cofinite.1 ((Nat.cofinite_eq_atTop ▸ hb).eventually_gt_atTop (x + 1))).subset
      fun _ hk ↦ not_lt.2 hk).image b
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl x
    fun ⟨k, _, hk⟩ ↦ hx ⟨k, hk⟩
  refine ⟨min (min δ 1) ε, by positivity, min_le_right _ _, fun k hk ↦ ?_⟩
  have h₁ := min_le_left (min δ 1) ε
  have h₂ := min_le_left δ 1
  have h₃ := min_le_right δ 1
  refine hδs ?_ ⟨k, (by linarith [hk.2] : b k ≤ x + 1), rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hk.1, hk.2]

namespace Real

/-- For a countable family of nonempty open intervals `(a i, b i)` of `ℝ`, there is an injective
choice of a point `c i` in each interval. -/
theorem exists_injective_forall_mem_Ioo {ι : Type*} [Countable ι] {a b : ι → ℝ}
    (h : ∀ i, a i < b i) : ∃ c : ι → ℝ, Injective c ∧ ∀ i, c i ∈ Ioo (a i) (b i) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have hq (i : ι) : ∃ q : ℚ, (q : ℝ) + e i * √2 ∈ Ioo (a i) (b i) := by
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_sub_right (h i) (e i * √2))
    exact ⟨q, by constructor <;> linarith⟩
  choose q hq using hq
  refine ⟨fun i ↦ q i + e i * √2, fun i j hij ↦ ?_, hq⟩
  by_contra hne
  have hne' : (e i : ℝ) - e j ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne (he.ne hne))
  refine irrational_sqrt_two.ne_rat ((q j - q i) / (e i - e j)) ?_
  push_cast
  rw [eq_div_iff hne']
  linear_combination hij

end Real

end
