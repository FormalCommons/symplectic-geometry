/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.Deriv.Const

/-!
# Derivatives of functions constant on half-lines

A function that is constant on `[x, x + δ)` for some `δ > 0` has all its derivatives of
positive order zero at `x`, with no regularity assumed: where it is differentiable, its derivative
is the one-sided one, that of a constant, and elsewhere `deriv` is zero by convention.

For a function constant on `(-∞, a]` and on `[b, ∞)`, Tau Ceti's
`TauCeti.deriv_eq_zero_of_not_mem_Ioo` gives a zero derivative outside `(a, b)`;
`deriv_eq_zero_of_eqOn_Iic_of_eqOn_Ici` states it with the two constant values given, as for a
cut-off equal to `1` on `(-∞, a]` and to `0` on `[b, ∞)`.

## Main results

* `eventually_deriv_eq_zero_of_eventually_nhdsGE`: a function constant on `[x, x + δ)` has
  derivative zero at every point of `[x, x + δ')` for some `δ' > 0`.
* `deriv_eq_zero_of_eventually_nhdsGE` and `iteratedDeriv_eq_zero_of_eventually_nhdsGE`: a
  function constant on `[x, x + δ)` has `deriv f x = 0` and `iteratedDeriv n f x = 0` for
  `n ≠ 0`.
-/

public section

open Filter Topology

/-- If `f y = f x` for all `y ≥ x` near `x`, then the derivative of `f` vanishes at every `y ≥ x`
near `x`: each such point has a right neighbourhood on which `f` is constant. -/
theorem eventually_deriv_eq_zero_of_eventually_nhdsGE {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {x : ℝ} (h : ∀ᶠ y in 𝓝[≥] x, f y = f x) :
    ∀ᶠ y in 𝓝[≥] x, deriv f y = 0 := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with y hy hyx
  exact ((hasDerivWithinAt_const y (Set.Ici y) (f x)).congr_of_eventuallyEq
    (nhdsWithin_mono _ (Set.Ici_subset_Ici.2 hyx) hy) (hy.self_of_nhdsWithin hyx)).deriv_eq_zero
    (uniqueDiffWithinAt_Ici y)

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

/-- **A function constant on two half-lines has derivative zero off the interval between them.**
If `f` is equal to `c` on `(-∞, a]` and to `d` on `[b, ∞)`, then `deriv f x = 0` for every
`x ∉ (a, b)`. -/
theorem deriv_eq_zero_of_eqOn_Iic_of_eqOn_Ici {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a b : ℝ} {c d : F} (hfa : Set.EqOn f (fun _ ↦ c) (Set.Iic a))
    (hfb : Set.EqOn f (fun _ ↦ d) (Set.Ici b)) {x : ℝ} (hx : x ∉ Set.Ioo a b) :
    deriv f x = 0 :=
  TauCeti.deriv_eq_zero_of_not_mem_Ioo (fun _ hr ↦ (hfa hr).trans (hfa le_rfl).symm)
    (fun _ hr ↦ hfb hr) x hx

end
