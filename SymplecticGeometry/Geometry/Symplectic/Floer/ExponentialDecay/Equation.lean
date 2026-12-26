/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.AlmostComplex
import TauCeti.Geometry.Symplectic.JHolomorphic.Line

/-!
# The Floer equation of a half-cylinder in a vector space

Let `V` be a finite-dimensional real normed space,
`J' : ℝ → V → TauCeti.AlmostComplexStructure V` a family of almost complex structures and
`X' : ℝ × V → V` a time-dependent vector field. A map
`v : ℝ × ℝ → V` on the half-cylinder `s > a` solves Floer's equation when

`∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0`.

This is the form that a Floer cylinder takes near an end after a chart along the limiting orbit
has moved that orbit to `0`. The file proves two facts about such solutions.

## Main results

* `SymplecticGeometry.Floer.eq_zero_of_floer_of_tendsto`: if `v (s, t) → 0` and
  `Dv (s, t) → 0` as `s → ∞`, and `J'(t, ·)` and `X'(t, ·)` are continuous at `0`, then
  `X' (t, 0) = 0`: the constant loop `0` is an orbit of `X'`. The equation tends to
  `J'(t, 0) (-X'(t, 0)) = 0`, and an almost complex structure is injective.
* `SymplecticGeometry.Floer.eq_zero_of_floer_of_norm_add_norm_fderiv_le_exp`: the same for every
  `t`, when `‖v‖ + ‖Dv‖` decays exponentially in `s` and `J'`, `X'` are continuous on
  `univ ×ˢ ball 0 r`.
* `SymplecticGeometry.Floer.fderiv_one_add_eq_of_floer`: read on `ℂ` through
  `Complex.equivRealProdCLM`, the map `w = v ∘ equivRealProdCLM` solves
  `∂ₛw + A z ∂ₜw = f z` at each `z` where `v` solves the equation, with `A z = J'(z.im, w z)` and
  `f z = J'(z.im, w z) X'(z.im, w z)`. This is the form of the equations that
  `TauCeti.fderiv_fderiv_apply_add_eq_of_forall_fderiv_add_eq` differentiates and that the
  interior estimates of `SymplecticGeometry.Analysis.Complex.Wirtinger.PointwiseEstimate` bound.

Tau Ceti's `TauCeti.Geometry.Symplectic.Floer.DerivativeConvergence` brings the equation
`∂ₜu - X i = J (∂ₛu - X 1)` to this form using `J² = -1`; the equation here is already linear in
the derivative, so the coordinate form needs only the chain rule for `Complex.equivRealProdCLM`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix B.4][McDuffSalamon2012]
* [D. Salamon, *Lectures on Floer homology*, Lecture 2][Salamon1999]
-/

public section

open Complex Filter Metric Set Topology TauCeti

namespace SymplecticGeometry.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J' : ℝ → V → AlmostComplexStructure V} {X' : ℝ × V → V} {v : ℝ × ℝ → V} {a : ℝ}

/-- Fix `t`. If a map `v` solves Floer's equation `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` at
`(s, t)` for all large enough `s`, if `v (s, t) → 0` and `Dv (s, t) → 0` as `s → ∞`, and if
`J'(t, ·)` and `X'(t, ·)` are continuous at `0`, then `X' (t, 0) = 0`. -/
theorem eq_zero_of_floer_of_tendsto {t : ℝ}
    (hJ : ContinuousAt (fun x ↦ LinearMap.toContinuousLinearMap (J' t x).toLinearMap) 0)
    (hX : ContinuousAt (fun x ↦ X' (t, x)) 0)
    (heq : ∀ᶠ s in atTop, fderiv ℝ v (s, t) (1, 0) +
      J' t (v (s, t)) (fderiv ℝ v (s, t) (0, 1) - X' (t, v (s, t))) = 0)
    (hv : Tendsto (fun s ↦ v (s, t)) atTop (𝓝 0))
    (hdv : Tendsto (fun s ↦ fderiv ℝ v (s, t)) atTop (𝓝 0)) :
    X' (t, 0) = 0 := by
  have hdv₁ := ((continuous_eval_const ((1, 0) : ℝ × ℝ)).tendsto _).comp hdv
  have hdv₂ := ((continuous_eval_const ((0, 1) : ℝ × ℝ)).tendsto _).comp hdv
  have hlim := hdv₁.add ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
    ((hJ.tendsto.comp hv).prodMk_nhds (hdv₂.sub (hX.tendsto.comp hv))))
  have h0 := tendsto_nhds_unique (hlim.congr' (heq.mono fun s hs ↦ by
    simpa only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap'] using hs))
    tendsto_const_nhds
  simpa using h0

/-- If a solution `v` of Floer's equation `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` on `s > a`
satisfies `‖v (s, t)‖ + ‖Dv (s, t)‖ ≤ C e^{-κ s}` with `κ > 0`, and `J'` and `X'` are continuous
on `univ ×ˢ ball 0 r` with `r > 0`, then `X' (t, 0) = 0` for every `t`. -/
theorem eq_zero_of_floer_of_norm_add_norm_fderiv_le_exp {r κ C : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hJ : ContinuousOn (fun p : ℝ × V ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContinuousOn X' (univ ×ˢ ball 0 r))
    (heq : ∀ s t, a < s → fderiv ℝ v (s, t) (1, 0) +
      J' t (v (s, t)) (fderiv ℝ v (s, t) (0, 1) - X' (t, v (s, t))) = 0)
    (hdecay : ∀ s t, a < s → ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (-(κ * s)))
    (t : ℝ) : X' (t, 0) = 0 := by
  have hmem : univ ×ˢ ball (0 : V) r ∈ 𝓝 (t, 0) :=
    (isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ t, mem_ball_self hr⟩
  have hpair : ContinuousAt (fun x : V ↦ (t, x)) 0 := by fun_prop
  have hexp : Tendsto (fun s ↦ C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  have hbound (f : ℝ → ℝ) (hf : ∀ s, a < s → f s ≤ C * Real.exp (-(κ * s))) :
      ∀ᶠ s in atTop, f s ≤ C * Real.exp (-(κ * s)) :=
    (eventually_gt_atTop a).mono hf
  refine eq_zero_of_floer_of_tendsto (ContinuousAt.comp (f := fun x : V ↦ (t, x))
    (hJ.continuousAt hmem) hpair) ((hX.continuousAt hmem).comp hpair)
    ((eventually_gt_atTop a).mono (heq · t)) ?_ ?_
  · exact squeeze_zero_norm' (hbound _ fun s hs ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hdecay s t hs)) hexp
  · exact squeeze_zero_norm' (hbound _ fun s hs ↦
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hdecay s t hs)) hexp

/-- Floer's equation `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` at the point `(z.re, z.im)`, read
on `ℂ`: the map `w = v ∘ equivRealProdCLM`, that is `w z = v (z.re, z.im)`, satisfies
`∂ₛw + A z ∂ₜw = f z` at `z`, where `A z = J'(z.im, w z)`, as a continuous linear map, and
`f z = J'(z.im, w z) X'(z.im, w z)`. -/
theorem fderiv_one_add_eq_of_floer {z : ℂ}
    (h : fderiv ℝ v (z.re, z.im) (1, 0) + J' z.im (v (z.re, z.im))
      (fderiv ℝ v (z.re, z.im) (0, 1) - X' (z.im, v (z.re, z.im))) = 0) :
    fderiv ℝ (v ∘ equivRealProdCLM) z 1 +
        LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap
          (fderiv ℝ (v ∘ equivRealProdCLM) z I) =
      J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im))) := by
  rw [AlmostComplexStructure.apply_sub, add_sub_assoc', sub_eq_zero] at h
  simpa [fderiv_comp_equivRealProdCLM_one, fderiv_comp_equivRealProdCLM_I, stdComplexLineReal_eq,
    stdComplexLineImag_eq] using h

end SymplecticGeometry.Floer

end
