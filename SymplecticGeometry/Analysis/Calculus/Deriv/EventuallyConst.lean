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
`TauCeti.deriv_eq_zero_of_not_mem_Ioo` gives a zero derivative outside `(a, b)`, with the value
on `(-∞, a]` written as `μ a`; `deriv_eq_zero_of_notMem_Ioo` takes that value as given, as
for a cut-off function.

## Main results

* `eventually_deriv_eq_zero_of_eventually_nhdsGE`: a function constant on `[x, x + δ)` has
  derivative zero at every point of `[x, x + δ')` for some `δ' > 0`.
* `deriv_eq_zero_of_eventually_nhdsGE` and `iteratedDeriv_eq_zero_of_eventually_nhdsGE`: a
  function constant on `[x, x + δ)` has `deriv f x = 0` and `iteratedDeriv n f x = 0` for
  `n ≠ 0`.
* `deriv_eq_zero_of_notMem_Ioo`: a function equal to `c` on `(-∞, a]` and to `c'` on `[b, ∞)`
  has zero derivative outside `(a, b)`.
* `lt_of_forall_le_eq_of_forall_ge_eq`: if moreover `c ≠ c'`, then `a < b`.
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

/-- **A function constant on two half-lines has derivative zero outside the gap.** If `μ` is
equal to `c` on `(-∞, a]` and to `c'` on `[b, ∞)`, then `deriv μ r = 0` for every `r ∉ (a, b)`.
This is `TauCeti.deriv_eq_zero_of_not_mem_Ioo` with the lower value given as `c`. -/
theorem deriv_eq_zero_of_notMem_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : ℝ → F} {a b : ℝ} {c c' : F} (hlow : ∀ r ≤ a, μ r = c) (hhigh : ∀ r, b ≤ r → μ r = c') :
    ∀ r ∉ Set.Ioo a b, deriv μ r = 0 :=
  TauCeti.deriv_eq_zero_of_not_mem_Ioo (fun r hr ↦ (hlow r hr).trans (hlow a le_rfl).symm) hhigh

/-- If `f` is equal to `c` on `(-∞, a]` and to `c'` on `[b, ∞)`, with `c ≠ c'`, then `a < b`. -/
theorem lt_of_forall_le_eq_of_forall_ge_eq {α β : Type*} [LinearOrder α] {f : α → β}
    {a b : α} {c c' : β} (hne : c ≠ c') (hlow : ∀ r ≤ a, f r = c)
    (hhigh : ∀ r, b ≤ r → f r = c') : a < b :=
  not_le.1 fun h ↦ hne ((hlow b h).symm.trans (hhigh b le_rfl))

end
