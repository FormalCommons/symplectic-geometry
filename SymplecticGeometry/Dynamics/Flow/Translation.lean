/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Separation.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Periodic functions with limits at the ends, in a `T1` space

A function with a nonzero period `c` that converges along a filter `l`, into which the iterated
translates `z + n • c` of a point `z` run, takes its limit as its value at `z`
(`Function.Periodic.eq_of_tendsto_of_tendsto_add_nsmul_of_t1Space`). For `f : ℝ → X` this gives
that `f` is constant, equal to its limit at the end to which the period points
(`Function.Periodic.eq_of_tendsto_atBot_of_neg` and `Function.Periodic.eq_of_tendsto_atTop_of_pos`),
and that each value of `f` is one of its two limits
(`Function.Periodic.eq_or_eq_of_tendsto_of_t1Space`).

The target `X` is only assumed `T1`: a constant sequence converges to `x` in a `T1` space only if
it is `x` (`tendsto_const_nhds_iff`). This covers manifolds modelled on a Hausdorff space, which
need not be Hausdorff themselves.

These results adapt Tau Ceti's `Function.Periodic.eq_of_tendsto_of_tendsto_add_nsmul` and
`Function.Periodic.eq_or_eq_of_tendsto` (in `TauCeti.Dynamics.Flow.Translation`), which assume
the target `T2`, to a `T1` target, with the same proofs.
-/

public section

open Filter Topology

namespace Function.Periodic

variable {X : Type*} [TopologicalSpace X] [T1Space X]

/-- If `c` is a period of `u`, `u` tends to `x` along a filter `l`, and the iterated translates
`z + n • c` tend to `l`, then `u z = x`. The target only needs to be `T1`. -/
theorem eq_of_tendsto_of_tendsto_add_nsmul_of_t1Space {α : Type*} [AddMonoid α] {u : α → X}
    {c : α} (h : Periodic u c) {l : Filter α} {x : X} (hu : Tendsto u l (𝓝 x)) {z : α}
    (hz : Tendsto (fun n : ℕ ↦ z + n • c) atTop l) : u z = x :=
  tendsto_const_nhds_iff.1 ((hu.comp hz).congr fun n ↦ h.nsmul n z)

variable {f : ℝ → X} {a : ℝ}

/-- A function `f : ℝ → X` with a negative period that tends to `x` at `-∞` is constant, equal
to `x`. -/
theorem eq_of_tendsto_atBot_of_neg (h : Periodic f a) (ha : a < 0) {x : X}
    (hf : Tendsto f atBot (𝓝 x)) (s : ℝ) : f s = x := by
  refine h.eq_of_tendsto_of_tendsto_add_nsmul_of_t1Space hf ?_
  simp only [nsmul_eq_mul]
  exact tendsto_atBot_add_const_left _ _
    (Tendsto.atTop_mul_const_of_neg ha tendsto_natCast_atTop_atTop)

/-- A function `f : ℝ → X` with a positive period that tends to `x` at `+∞` is constant, equal
to `x`. -/
theorem eq_of_tendsto_atTop_of_pos (h : Periodic f a) (ha : 0 < a) {x : X}
    (hf : Tendsto f atTop (𝓝 x)) (s : ℝ) : f s = x := by
  refine h.eq_of_tendsto_of_tendsto_add_nsmul_of_t1Space hf ?_
  simp only [nsmul_eq_mul]
  exact tendsto_atTop_add_const_left _ _ (Tendsto.atTop_mul_const ha tendsto_natCast_atTop_atTop)

/-- **A nonzero period moves every point to an end.** If `f : ℝ → X` has a period `a ≠ 0` and
tends to `xm` and `xp` at `-∞` and `+∞`, then each value `f s` is `xm` or `xp`. The target only
needs to be `T1`. -/
theorem eq_or_eq_of_tendsto_of_t1Space (h : Periodic f a) (ha : a ≠ 0) {xm xp : X}
    (hm : Tendsto f atBot (𝓝 xm)) (hp : Tendsto f atTop (𝓝 xp)) (s : ℝ) :
    f s = xm ∨ f s = xp :=
  ha.lt_or_gt.imp (fun ha ↦ h.eq_of_tendsto_atBot_of_neg ha hm s)
    (fun ha ↦ h.eq_of_tendsto_atTop_of_pos ha hp s)

end Function.Periodic

end
