/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# A right inverse on the one-point compactification that prefers finite points

For a map `f : OnePoint X → β`, `OnePoint.invFun f` picks for each `b` in the range of `f` a
point at which `f` takes the value `b`: a point of `X` if there is one, and otherwise the choice of
`Function.invFun f`, which is `∞` when `∞` alone is sent to `b`. Unlike `Function.invFun f`, it
is determined by `f` on `X` wherever `f` is injective on `X`, even if `f ∞` is also `b`; this is
the case of the readings of the Riemann sphere in an affine chart, which send `∞` to `0`. Unlike
`Function.invFunOn f (Set.range (↑))`, it still gives a preimage of `b` when only `∞` is one.

## Main results

* `OnePoint.invFun`: the right inverse.
* `OnePoint.apply_invFun`: it is a right inverse on the range of `f`.
* `OnePoint.invFun_eq_coe`: if `f` is injective on `X` and `f x = b`, it picks `x`.
-/

public section

namespace OnePoint

variable {X β : Type*}

/-- **A right inverse that prefers finite points.** For `f : OnePoint X → β` and `b : β`, a point
of `X` at which `f` is `b` if there is one, and otherwise `Function.invFun f b`. -/
noncomputable def invFun (f : OnePoint X → β) (b : β) : OnePoint X :=
  open Classical in
  if h : ∃ x : X, f x = b then (h.choose : OnePoint X) else Function.invFun f b

theorem invFun_def (f : OnePoint X → β) (b : β) :
    invFun f b =
      open Classical in
      if h : ∃ x : X, f x = b then (h.choose : OnePoint X) else Function.invFun f b :=
  (rfl)

/-- `OnePoint.invFun f` is a right inverse of `f` on its range. -/
theorem apply_invFun {f : OnePoint X → β} {b : β} (hb : b ∈ Set.range f) : f (invFun f b) = b := by
  rw [invFun_def]
  split_ifs with h
  · exact h.choose_spec
  · exact Function.invFun_eq hb

/-- If `f` is injective on `X` and takes the value `b` at `x : X`, then `OnePoint.invFun f b` is
`x`, whatever `f ∞` is. -/
theorem invFun_eq_coe {f : OnePoint X → β} (hf : Function.Injective fun x : X ↦ f x) {x : X}
    {b : β} (hx : f x = b) : invFun f b = x := by
  have h : ∃ x : X, f x = b := ⟨x, hx⟩
  rw [invFun_def, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg _ (hf (h.choose_spec.trans hx.symm))

end OnePoint

end
