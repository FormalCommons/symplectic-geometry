/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Derivatives of functions constant on half-lines

A function of a real variable that is constant on `(-∞, a]` and on `[b, ∞)` is locally constant
near every point outside `[a, b]`, so its derivative vanishes there. Such functions are the cut-off
functions that interpolate between two constant values on an interval. A real function that is
constant on `(-∞, a]` and nowhere below that constant has a minimum at every point of `(-∞, a]`,
so its derivative vanishes on the closed half-line, its end point included. Finally, at the left
end of an interval on which a function is constant, the one-sided derivatives of the constant
are the derivatives of the function, where these exist.

## Main results

* `deriv_eq_zero_of_notMem_Icc`: a function constant on `(-∞, a]` and on `[b, ∞)` has derivative
  zero outside `[a, b]`.
* `eqOn_deriv_zero_Iic_of_le`: a real function equal to `c` on `(-∞, a]` and at least `c`
  everywhere has derivative zero on `(-∞, a]`.
* `DifferentiableAt.deriv_eq_zero_of_eventually_nhdsGE` and
  `ContDiffAt.iteratedDeriv_two_eq_zero_of_eventually_nhdsGE`: a function that is constant on
  `[x, x + δ)` for some `δ > 0`, and differentiable (respectively `C²`) at `x`, has first
  (respectively second) derivative zero at `x`, the end point of that half-open interval.
-/

public section

namespace SymplecticGeometry

open Set Filter Topology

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

/-- **A function constant on a right neighbourhood has derivative zero.** If `f` is differentiable
at `x` and `f y = f x` for all `y ≥ x` near `x`, then `f' x = 0`: the derivative is the
one-sided one, that of a constant. -/
theorem _root_.DifferentiableAt.deriv_eq_zero_of_eventually_nhdsGE {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (h : ∀ᶠ y in 𝓝[≥] x, f y = f x) : deriv f x = 0 := by
  rw [← hf.derivWithin (uniqueDiffWithinAt_Ici x),
    EventuallyEq.derivWithin_eq (f₁ := f) (f := fun _ ↦ f x) h rfl, derivWithin_fun_const,
    Pi.zero_apply]

/-- **A function constant on a right neighbourhood has second derivative zero.** If `f` is `C²` at
`x` and `f y = f x` for all `y ≥ x` near `x`, then `f'' x = 0`. -/
theorem _root_.ContDiffAt.iteratedDeriv_two_eq_zero_of_eventually_nhdsGE {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (h : ∀ᶠ y in 𝓝[≥] x, f y = f x) : iteratedDeriv 2 f x = 0 := by
  have hd : ∀ᶠ y in 𝓝[≥] x, deriv f y = 0 := by
    filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hf.eventually_differentiableAt one_le_two)] with y hy hyx hy1
    refine hy1.deriv_eq_zero_of_eventually_nhdsGE ?_
    filter_upwards [nhdsWithin_mono _ (Ici_subset_Ici.2 hyx) hy] with z hz
    rw [hz, hy.self_of_nhdsWithin hyx]
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hf.differentiableAt_deriv_two.deriv_eq_zero_of_eventually_nhdsGE (by
    filter_upwards [hd] with y hy
    rw [hy, hd.self_of_nhdsWithin self_mem_Ici])

end SymplecticGeometry

end
