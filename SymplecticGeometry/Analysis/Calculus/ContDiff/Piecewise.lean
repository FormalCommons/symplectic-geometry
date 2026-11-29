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

Let `g` be `Cⁿ` on `ℝ`, let `f` be `Cⁿ` at every point past `a`, and let `f = g` on `(a, b)`.
For a cut `m ∈ (a, b)`, the function `fun x ↦ if x ≤ m then g x else f x` is then `Cⁿ` on all of
`ℝ`: near each point left of `b` it is `g`, and near each point right of `a` it is `f`
(`Set.EqOn.eventuallyEq_ite_le_left`, `Set.EqOn.eventuallyEq_ite_le_right`).

## Main results

* `contDiff_ite_le_of_eqOn`: the glued function is `Cⁿ`.
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g` is `Cⁿ`, `f` is `Cⁿ` at every point past `a`, and `f = g` on `(a, b)`, then for
`m ∈ (a, b)` the function that is `g` up to `m` and `f` beyond is `Cⁿ`. -/
theorem contDiff_ite_le_of_eqOn {n : WithTop ℕ∞} {f g : ℝ → E} {a m b : ℝ}
    (hg : ContDiff ℝ n g) (hf : ∀ x, a < x → ContDiffAt ℝ n f x) (hfg : EqOn f g (Ioo a b))
    (hm : m ∈ Ioo a b) : ContDiff ℝ n fun x ↦ if x ≤ m then g x else f x := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases lt_or_ge x b with hx | hx
  · exact hg.contDiffAt.congr_of_eventuallyEq (hfg.symm.eventuallyEq_ite_le_left hm.1.le hx)
  · have hax : a < x := hm.1.trans (hm.2.trans_le hx)
    exact (hf x hax).congr_of_eventuallyEq (hfg.symm.eventuallyEq_ite_le_right hm.2 hax)

end
