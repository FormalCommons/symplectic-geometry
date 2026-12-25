/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.ODE.Propagator
public import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Propagator.Dyson
import TauCeti.Analysis.ODE.Propagator.Translate
import SymplecticGeometry.Analysis.ODE.DysonSeries

/-!
# Smooth parameter dependence of the propagator

Tau Ceti's propagator `TauCeti.propagator P t s` of a coefficient `P : ℝ → E →L[ℝ] E` sends the
value at time `s` of a solution of `y' = P y` to its value at time `t`. This file shows that if
the coefficient `g x` depends on a parameter `x`, and `(x, u) ↦ g x u` is `Cⁿ`, then
`(x, t, s) ↦ propagator (g x) t s` is `Cⁿ` jointly in the parameter and both times.

The proof reduces to the left Dyson series: translating time
(`TauCeti.propagator_comp_add_right`) and comparing with the Dyson series
(`TauCeti.propagator_zero_eq_dysonSeriesLeft`) give
`propagator P t s = dysonSeriesLeft (fun u ↦ P (u + s)) (t - s)` for a continuous `P`. The
coefficient `u ↦ g x (u + s)` is then a `Cⁿ` family in the parameter `(x, s)`, to which
`SymplecticGeometry.contDiffOn_parametric_dysonSeriesLeft` applies.

## Main results

* `SymplecticGeometry.propagator_eq_dysonSeriesLeft`: the propagator from `s` to `t` of a
  continuous coefficient is the left Dyson series of the translated coefficient at `t - s`.
* `SymplecticGeometry.contDiffOn_parametric_propagator`,
  `SymplecticGeometry.contDiff_parametric_propagator`: `Cⁿ` dependence of the propagator on a
  parameter, in an open set or in the whole space, and on both times.
* `SymplecticGeometry.contDiffAt_of_hasDerivAt_clm_apply`: a family of solutions of a `Cⁿ`
  family of linear equations, over an open interval of times, is `Cⁿ` jointly in the time and the
  parameter at `(s, t₁)` as soon as its values at one time of the interval are `Cⁿ` in the
  parameter at `t₁`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Chapter 9, for smooth dependence of
  solutions of ordinary differential equations on parameters and initial data.
-/

public section

open Set

namespace SymplecticGeometry

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The propagator from `s` to `t` of a continuous coefficient `P` is the left Dyson series, at
time `t - s`, of the coefficient translated by `s`. -/
theorem propagator_eq_dysonSeriesLeft {P : ℝ → E →L[ℝ] E} (hP : Continuous P) (t s : ℝ) :
    TauCeti.propagator P t s = TauCeti.dysonSeriesLeft (fun u ↦ P (u + s)) (t - s) := by
  have h := TauCeti.propagator_comp_add_right (P := P) (c := s) (s := 0) (t := t - s)
    (a := min s t) (b := max s t) hP.continuousOn.integrableOn_Icc
    ⟨by simp, by simp⟩ ⟨by simp, by simp⟩
  rw [sub_add_cancel, zero_add] at h
  rw [← h]
  exact TauCeti.propagator_zero_eq_dysonSeriesLeft (P := fun u ↦ P (u + s)) (by fun_prop) _

/-- **Smooth dependence of the propagator on a parameter.** If a family of coefficients
`g x : ℝ → E →L[ℝ] E` is `Cⁿ` jointly in a parameter `x` from an open set `U` of a normed space
and the time, then its propagator `propagator (g x) t s` is `Cⁿ` jointly in `x`, `t` and `s`. -/
theorem contDiffOn_parametric_propagator {n : ℕ∞} {U : Set X} (hU : IsOpen U)
    {g : X → ℝ → E →L[ℝ] E} (hg : ContDiffOn ℝ n (Function.uncurry g) (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun q : X × ℝ × ℝ ↦ TauCeti.propagator (g q.1) q.2.1 q.2.2)
      (U ×ˢ univ) := by
  -- The translated coefficients, with the parameter `(x, s)`.
  have hp : ContDiffOn ℝ n (fun q : (X × ℝ) × ℝ ↦ g q.1.1 (q.2 + q.1.2))
      ((U ×ˢ univ) ×ˢ univ) :=
    hg.comp (contDiff_fst.fst.prodMk (contDiff_snd.add contDiff_fst.snd)).contDiffOn
      fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
  have hD : ContDiffOn ℝ n
      (fun q : X × ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (fun u ↦ g q.1 (u + q.2.2)) (q.2.1 - q.2.2))
      (U ×ˢ univ) :=
    (contDiffOn_parametric_dysonSeriesLeft (hU.prod isOpen_univ)
      (p := fun y u ↦ g y.1 (u + y.2)) hp).comp
      ((contDiff_fst.prodMk contDiff_snd.snd).prodMk
        (contDiff_snd.fst.sub contDiff_snd.snd)).contDiffOn
      (by intro q hq; exact ⟨⟨hq.1, mem_univ _⟩, mem_univ _⟩)
  refine hD.congr fun q hq ↦ ?_
  have hgx : Continuous (g q.1) :=
    continuousOn_univ.1 (hg.continuousOn.uncurry_left q.1 hq.1)
  exact propagator_eq_dysonSeriesLeft hgx q.2.1 q.2.2

/-- **Smooth dependence of the propagator on a parameter.** If a family of coefficients
`g x : ℝ → E →L[ℝ] E` is `Cⁿ` jointly in a parameter `x` from a normed space and the time, then
its propagator `propagator (g x) t s` is `Cⁿ` jointly in `x`, `t` and `s`. -/
theorem contDiff_parametric_propagator {n : ℕ∞} {g : X → ℝ → E →L[ℝ] E}
    (hg : ContDiff ℝ n (Function.uncurry g)) :
    ContDiff ℝ n (fun q : X × ℝ × ℝ ↦ TauCeti.propagator (g q.1) q.2.1 q.2.2) := by
  rw [← contDiffOn_univ, ← univ_prod_univ] at hg ⊢
  exact contDiffOn_parametric_propagator isOpen_univ hg

/-- **Smoothness in a parameter spreads along the time.** Let `g : ℝ × X → E →L[ℝ] E` be `Cⁿ`,
let `J ⊆ ℝ` be open and convex and `W ⊆ X` open, and let `y : ℝ × X → E` be such that, for every
`t ∈ W`, the function `y (·, t)` has derivative `g (r, t) (y (r, t))` at every `r ∈ J`. If
`t ↦ y (s', t)` is `Cⁿ` at `t₁ ∈ W` for some `s' ∈ J`, then `y` is `Cⁿ` at `(s, t₁)` for every
`s ∈ J`. -/
theorem contDiffAt_of_hasDerivAt_clm_apply {n : ℕ∞} {g : ℝ × X → E →L[ℝ] E}
    (hg : ContDiff ℝ n g) {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) {W : Set X}
    (hW : IsOpen W) {y : ℝ × X → E}
    (hy : ∀ r ∈ J, ∀ t ∈ W, HasDerivAt (fun q ↦ y (q, t)) (g (r, t) (y (r, t))) r)
    {s' : ℝ} (hs' : s' ∈ J) {t₁ : X} (ht₁ : t₁ ∈ W)
    (hy' : ContDiffAt ℝ n (fun t ↦ y (s', t)) t₁) {s : ℝ} (hs : s ∈ J) :
    ContDiffAt ℝ n y (s, t₁) := by
  -- On `J ×ˢ W`, the value at `(r, t)` is the propagator from `s'` to `r` applied to the value
  -- at `(s', t)`.
  have hprop : ∀ p ∈ J ×ˢ W,
      y p = TauCeti.propagator (fun r ↦ g (r, p.2)) p.1 s' (y (s', p.2)) := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    have hsub : uIcc s' r ⊆ J := hJc.ordConnected.uIcc_subset hs' hr
    refine TauCeti.eq_propagator_apply_of_hasDerivAt (P := fun q ↦ g (q, t))
      (x := fun q ↦ y (q, t))
      (hg.continuous.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
      left_mem_uIcc right_mem_uIcc fun q hq ↦ hy q (hsub ?_) t ht
    rwa [Icc_min_max] at hq
  have hF : ContDiffAt ℝ n
      (fun p : ℝ × X ↦ TauCeti.propagator (fun r ↦ g (r, p.2)) p.1 s' (y (s', p.2))) (s, t₁) :=
    ((contDiff_parametric_propagator (g := fun t r ↦ g (r, t))
      (hg.comp (contDiff_snd.prodMk contDiff_fst))).comp
        (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const))).contDiffAt.clm_apply
      (hy'.comp (f := Prod.snd) (s, t₁) contDiffAt_snd)
  exact hF.congr_of_eventuallyEq
    (Filter.eventually_of_mem ((hJ.prod hW).mem_nhds ⟨hs, ht₁⟩) hprop)

end SymplecticGeometry

end
