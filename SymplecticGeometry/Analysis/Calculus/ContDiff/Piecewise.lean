/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import SymplecticGeometry.Topology.Order.Piecewise

/-!
# Gluing two smooth functions of a real variable that agree on an interval

Let `g` be `Cⁿ` at every point before `b`, let `f` be `Cⁿ` at every point past `a`, and let
`f = g` on `(a, b)`.
For a cut `m ∈ (a, b)`, the function `fun x ↦ if x ≤ m then g x else f x` is then `Cⁿ` on all of
`ℝ`: near each point left of `b` it is `g`, and near each point right of `a` it is `f`
(`Set.EqOn.eventuallyEq_ite_le_left`, `Set.EqOn.eventuallyEq_ite_le_right`). The same holds at a
single point, and on any set where `g` is `Cⁿ` left of `b` and `f` right of `a`.

## Main results

* `contDiffAt_ite_le_of_eqOn`: the glued function is `Cⁿ` at a point.
* `contDiffOn_ite_le_of_eqOn`: the glued function is `Cⁿ` on a set.
* `contDiff_ite_le_of_eqOn`: the glued function is `Cⁿ`.
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `f = g` on `(a, b)` and `m ∈ (a, b)`. The function that is `g` up to `m` and `f` beyond
is `Cⁿ` at `x` if `g` is `Cⁿ` at `x` when `x < b`, and `f` is `Cⁿ` at `x` when `a < x`. -/
theorem contDiffAt_ite_le_of_eqOn {n : WithTop ℕ∞} {f g : ℝ → E} {a m b x : ℝ}
    (hg : x < b → ContDiffAt ℝ n g x) (hf : a < x → ContDiffAt ℝ n f x)
    (hfg : EqOn f g (Ioo a b)) (hm : m ∈ Ioo a b) :
    ContDiffAt ℝ n (fun x ↦ if x ≤ m then g x else f x) x := by
  rcases lt_or_ge x b with hx | hx
  · exact (hg hx).congr_of_eventuallyEq (hfg.symm.eventuallyEq_ite_le_left hm.1.le hx)
  · have hax : a < x := hm.1.trans (hm.2.trans_le hx)
    exact (hf hax).congr_of_eventuallyEq (hfg.symm.eventuallyEq_ite_le_right hm.2 hax)

/-- Let `g` be `Cⁿ` on the part of `s` left of `b`, `f` be `Cⁿ` on the part of `s` right of `a`,
and `f = g` on `(a, b)`. Then for `m ∈ (a, b)` the function that is `g` up to `m` and `f` beyond
is `Cⁿ` on `s`. -/
theorem contDiffOn_ite_le_of_eqOn {n : WithTop ℕ∞} {f g : ℝ → E} {a m b : ℝ} {s : Set ℝ}
    (hg : ContDiffOn ℝ n g (s ∩ Iio b)) (hf : ContDiffOn ℝ n f (s ∩ Ioi a))
    (hfg : EqOn f g (Ioo a b)) (hm : m ∈ Ioo a b) :
    ContDiffOn ℝ n (fun x ↦ if x ≤ m then g x else f x) s := by
  intro x hx
  rcases lt_or_ge x b with h | h
  · have e := hfg.symm.eventuallyEq_ite_le_left hm.1.le h
    exact ((contDiffWithinAt_inter (isOpen_Iio.mem_nhds h)).1
      (hg x ⟨hx, h⟩)).congr_of_eventuallyEq (e.filter_mono nhdsWithin_le_nhds) e.eq_of_nhds
  · have hax : a < x := hm.1.trans (hm.2.trans_le h)
    have e := hfg.symm.eventuallyEq_ite_le_right hm.2 hax
    exact ((contDiffWithinAt_inter (isOpen_Ioi.mem_nhds hax)).1
      (hf x ⟨hx, hax⟩)).congr_of_eventuallyEq (e.filter_mono nhdsWithin_le_nhds) e.eq_of_nhds

/-- If `g` is `Cⁿ` at every point before `b`, `f` is `Cⁿ` at every point past `a`, and `f = g`
on `(a, b)`, then for `m ∈ (a, b)` the function that is `g` up to `m` and `f` beyond is `Cⁿ`. -/
theorem contDiff_ite_le_of_eqOn {n : WithTop ℕ∞} {f g : ℝ → E} {a m b : ℝ}
    (hg : ∀ x, x < b → ContDiffAt ℝ n g x) (hf : ∀ x, a < x → ContDiffAt ℝ n f x)
    (hfg : EqOn f g (Ioo a b)) (hm : m ∈ Ioo a b) :
    ContDiff ℝ n fun x ↦ if x ≤ m then g x else f x :=
  contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_ite_le_of_eqOn (hg x) (hf x) hfg hm

end
