/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Derivatives of functions constant on half-lines

A function of a real variable that is constant on `(-∞, a]` and on `[b, ∞)` is locally constant
near every point outside `[a, b]`, so its derivative vanishes there. Such functions are the cut-off
functions that interpolate between two constant values on an interval. A real function that is
constant on `(-∞, a]` and nowhere below that constant has a minimum at every point of `(-∞, a]`,
so its derivative vanishes on the closed half-line, its end point included.

## Main results

* `deriv_eq_zero_of_notMem_Icc`: a function constant on `(-∞, a]` and on `[b, ∞)` has derivative
  zero outside `[a, b]`.
* `eqOn_deriv_zero_Iic_of_le`: a real function equal to `c` on `(-∞, a]` and at least `c`
  everywhere has derivative zero on `(-∞, a]`.
-/

public section

namespace SymplecticGeometry

open Set Filter

/-- A function of a real variable that is constant on `(-∞, a]` and on `[b, ∞)` has derivative
zero outside `[a, b]`. -/
theorem deriv_eq_zero_of_notMem_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : ℝ} {u w : F} (hfa : ∀ t ≤ a, f t = u) (hfb : ∀ t ≥ b, f t = w) {t : ℝ}
    (ht : t ∉ Icc a b) : deriv f t = 0 := by
  rcases not_and_or.1 ht with h | h
  · have : f =ᶠ[nhds t] fun _ ↦ u :=
      (eventually_lt_nhds (not_le.1 h)).mono fun s hs ↦ hfa s hs.le
    rw [this.deriv_eq, deriv_const]
  · have : f =ᶠ[nhds t] fun _ ↦ w :=
      (eventually_gt_nhds (not_le.1 h)).mono fun s hs ↦ hfb s hs.le
    rw [this.deriv_eq, deriv_const]

/-- A real function equal to `c` on `(-∞, a]` and at least `c` everywhere has a minimum at every
point of `(-∞, a]`, so its derivative vanishes there. -/
theorem eqOn_deriv_zero_Iic_of_le {f : ℝ → ℝ} {a c : ℝ} (hfa : EqOn f (fun _ ↦ c) (Iic a))
    (hf : ∀ x, c ≤ f x) : EqOn (deriv f) (fun _ ↦ 0) (Iic a) := fun x hx ↦
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y ↦ by simpa [hfa hx] using hf y)

end SymplecticGeometry

end
