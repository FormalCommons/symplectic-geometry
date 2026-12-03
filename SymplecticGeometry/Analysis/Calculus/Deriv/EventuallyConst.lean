/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Derivatives of functions constant on half-lines

A function of a real variable that is constant on `(-∞, a]` and on `[b, ∞)` is locally constant
near every point outside `[a, b]`, so its derivative vanishes there. Such functions are the cut-off
functions that interpolate between two constant values on an interval. A real function that is
constant on `(-∞, a]` and nowhere below that constant has a minimum at every point of `(-∞, a]`,
so its derivative vanishes on the closed half-line, its end point included. Finally, a function
that is constant on `[x, x + δ)` for some `δ > 0` has all its derivatives of positive order zero
at `x`, with no regularity assumed: where it is differentiable, its derivative is the one-sided
one, that of a constant, and elsewhere `deriv` is zero by convention.

## Main results

* `deriv_eq_zero_of_notMem_Icc`: a function constant on `(-∞, a]` and on `[b, ∞)` has derivative
  zero outside `[a, b]`.
* `eqOn_deriv_zero_Iic_of_le`: a real function equal to `c` on `(-∞, a]` and at least `c`
  everywhere has derivative zero on `(-∞, a]`.
* `eventually_deriv_eq_zero_of_eventually_nhdsGE`: a function constant on `[x, x + δ)` has
  derivative zero at every point of `[x, x + δ')` for some `δ' > 0`.
* `deriv_eq_zero_of_eventually_nhdsGE` and `iteratedDeriv_eq_zero_of_eventually_nhdsGE`: a
  function constant on `[x, x + δ)` has `deriv f x = 0` and `iteratedDeriv n f x = 0` for
  `n ≠ 0`.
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

open Filter Topology

/-- If `f y = f x` for all `y ≥ x` near `x`, then the derivative of `f` vanishes at every `y ≥ x`
near `x`: each such point has a right neighbourhood on which `f` is constant. -/
theorem eventually_deriv_eq_zero_of_eventually_nhdsGE {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {x : ℝ} (h : ∀ᶠ y in 𝓝[≥] x, f y = f x) :
    ∀ᶠ y in 𝓝[≥] x, deriv f y = 0 := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with y hy hyx
  by_cases hf : DifferentiableAt ℝ f y
  · have hc : f =ᶠ[𝓝[≥] y] fun _ ↦ f y := by
      filter_upwards [nhdsWithin_mono _ (Set.Ici_subset_Ici.2 hyx) hy] with z hz
      rw [hz, hy.self_of_nhdsWithin hyx]
    rw [← hf.derivWithin (uniqueDiffWithinAt_Ici y), hc.derivWithin_eq rfl,
      derivWithin_fun_const, Pi.zero_apply]
  · exact deriv_zero_of_not_differentiableAt hf

/-- **A function constant on a right neighbourhood has derivative zero.** If `f y = f x` for all
`y ≥ x` near `x`, then `deriv f x = 0`. -/
theorem deriv_eq_zero_of_eventually_nhdsGE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (h : ∀ᶠ y in 𝓝[≥] x, f y = f x) : deriv f x = 0 :=
  (eventually_deriv_eq_zero_of_eventually_nhdsGE h).self_of_nhdsWithin Set.self_mem_Ici

/-- **A function constant on a right neighbourhood has all its higher derivatives zero.** If
`f y = f x` for all `y ≥ x` near `x`, then `iteratedDeriv n f x = 0` for every `n ≠ 0`. -/
theorem iteratedDeriv_eq_zero_of_eventually_nhdsGE {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {x : ℝ} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ᶠ y in 𝓝[≥] x, f y = f x) : iteratedDeriv n f x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction n generalizing f with
  | zero => rw [iteratedDeriv_one, deriv_eq_zero_of_eventually_nhdsGE h]
  | succ n ih =>
    have hd := eventually_deriv_eq_zero_of_eventually_nhdsGE h
    rw [iteratedDeriv_succ']
    refine ih ?_
    filter_upwards [hd] with y hy
    rw [hy, hd.self_of_nhdsWithin Set.self_mem_Ici]

end
