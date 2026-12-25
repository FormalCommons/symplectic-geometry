/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.AlmostComplex
import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp
import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.FDerivApply
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.DiscEstimate
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.PointwiseDecay
import SymplecticGeometry.Topology.Compactness.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Exponential decay of the second derivative of a Floer half-cylinder

Let `F` be a finite-dimensional complex inner product space,
`J' : ℝ → F → AlmostComplexStructure F` and `X' : ℝ × F → F` of class `C³` on
`univ ×ˢ ball 0 r` and `1`-periodic in `t`, with `J' t 0 = i`. Let `v : ℝ × ℝ → F` be smooth
on the half-cylinder `s > a` and `1`-periodic in `t`, solve Floer's equation
`∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` there, and satisfy
`‖v (s, t)‖ + ‖Dv (s, t)‖ ≤ C e^{-κ s}` with `κ > 0`. This file shows that the second derivative
`D²v (s, t)` decays like `e^{-κ s}` too, for `s ≥ a + 1` and uniformly in `t`.

## Main results

* `SymplecticGeometry.Floer.exists_norm_fderiv_fderiv_apply_I_le_exp_of_floer`: read on `ℂ`
  through `w = v ∘ equivRealProdCLM`, the derivative of `∂ₜw`, whose values are `∂ₛ∂ₜv` and
  `∂ₜ∂ₜv`, is at most `C' e^{-κ z.re}` for large `z.re`.
* `SymplecticGeometry.Floer.exists_norm_fderiv_fderiv_le_exp_of_floer`: there is `C'` with
  `‖D²v (s, t)‖ ≤ C' e^{-κ s}` for all `s ≥ a + 1` and all `t`.

On `ℂ`, `w` solves `∂ₛw + A z ∂ₜw = f z` with `A z = J'(z.im, w z)` and
`f z = J'(z.im, w z) X'(z.im, w z)`; since `A z` squares to `-1`, this gives
`∂ₜw = A (∂ₛw - f)`. The product rule bounds `D(∂ₜw)` by `‖DA‖ (‖∂ₛw‖ + ‖f‖)` and
`‖A‖ (‖D(∂ₛw)‖ + ‖Df‖)`; the bounds of
`SymplecticGeometry.Floer.exists_norm_coefficients_le_ball_of_floer` and the decay of `D(∂ₛw)`,
`SymplecticGeometry.Floer.exists_norm_fderiv_fderiv_apply_one_le_exp_of_floer`, make each of
these at most a multiple of `e^{-κ z.re}`. With
`ContDiffAt.norm_fderiv_fderiv_le_add_fderiv_apply_one_I` this bounds `D²w`, hence `D²v`, for
large `s`. On the remaining compact range of `s` from `a + 1` on, `D²v` is continuous and
`1`-periodic in `t`, hence bounded, and `e^{-κ s}` is bounded below there.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix B.4][McDuffSalamon2012]
* [D. Salamon, *Lectures on Floer homology*, Lecture 2][Salamon1999]
-/

public section

open Complex Filter Metric Set Topology TauCeti
open scoped ContDiff

namespace SymplecticGeometry

namespace Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {J' : ℝ → F → AlmostComplexStructure F} {X' : ℝ × F → F} {v : ℝ × ℝ → F} {a : ℝ}

/-- **Pointwise decay of `∂ₛ∂ₜv` and `∂ₜ∂ₜv` for a Floer half-cylinder, read on `ℂ`.** Let `J'`
and `X'` be of class `C³` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`, with `J' t 0 = i`, and
let `v` be smooth on `Ioi a ×ˢ univ`, solve `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` there and satisfy
`‖v (s, t)‖ + ‖Dv (s, t)‖ ≤ C e^{-κ s}` with `κ > 0`. With `w = v ∘ equivRealProdCLM`, there are
`s₁` and `C'` with `‖D(∂ₜw)(z)‖ ≤ C' e^{-κ z.re}` whenever `s₁ ≤ z.re`. -/
theorem exists_norm_fderiv_fderiv_apply_I_le_exp_of_floer {r κ C : ℝ} (hr : 0 < r)
    (hκ : 0 < κ)
    (hJ : ContDiffOn ℝ 3
      (fun p : ℝ × F ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ 3 X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (hJ0 : ∀ t w, J' t 0 w = I • w)
    (hv : ContDiffOn ℝ ∞ v (Ioi a ×ˢ univ))
    (heq : ∀ s t, a < s → fderiv ℝ v (s, t) (1, 0) +
      J' t (v (s, t)) (fderiv ℝ v (s, t) (0, 1) - X' (t, v (s, t))) = 0)
    (hdecay : ∀ s t, a < s → ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (-(κ * s))) :
    ∃ s₁ C' : ℝ, ∀ z : ℂ, s₁ ≤ z.re →
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (v ∘ equivRealProdCLM) z I) z‖ ≤
        C' * Real.exp (-(κ * z.re)) := by
  set w := v ∘ equivRealProdCLM
  set A : ℂ → F →L[ℝ] F :=
    fun z ↦ LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap
  set f : ℂ → F := fun z ↦ J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))
  obtain ⟨s₁, C₁, h₁⟩ :=
    exists_norm_fderiv_fderiv_apply_one_le_exp_of_floer hr hκ hJ hX hJper hXper hJ0 hv heq hdecay
  obtain ⟨s₂, M, B, hB⟩ := exists_norm_coefficients_le_ball_of_floer hr hκ
    (hJ.of_le (by norm_num)) (hX.of_le (by norm_num)) hJper hXper hJ0 hv heq hdecay one_pos 1
  refine ⟨max s₁ s₂, M * (2 * B) + 2 * (C₁ + B), fun z hz ↦ ?_⟩
  obtain ⟨hw, hA, hf, hfl, hAI, hdA, -, hdwB, hfB, hdfB⟩ := hB z ((le_max_right _ _).trans hz)
  have hDξ := h₁ z ((le_max_left _ _).trans hz)
  set E := Real.exp (-(κ * z.re))
  have hzb : z ∈ ball z 1 := mem_ball_self one_pos
  have hnhds : ball z 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hzb
  -- Since `A z` squares to `-1`, the equation gives `∂ₜw = A (∂ₛw - f)` near `z`.
  have hloc : (fun y ↦ fderiv ℝ w y I) =ᶠ[𝓝 z] fun y ↦ A y (fderiv ℝ w y 1 - f y) :=
    mem_of_superset hnhds fun y hy ↦ by
      have h : fderiv ℝ w y 1 - f y = -A y (fderiv ℝ w y I) := by
        rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero]
        exact hfl y hy
      simp only [mem_ofPred_eq, h, map_neg, A, LinearMap.coe_toContinuousLinearMap',
        AlmostComplexStructure.apply_apply, neg_neg]
  have hdir : ∀ e : ℂ, DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y e) z := fun e ↦
    (((hw.fderiv_of_isOpen isOpen_ball (m := 1) (by simp)).clm_apply
      contDiffOn_const).differentiableOn one_ne_zero).differentiableAt hnhds
  have hAd : DifferentiableAt ℝ A z := (hA.differentiableOn two_ne_zero).differentiableAt hnhds
  have hfd : DifferentiableAt ℝ f z := (hf.differentiableOn two_ne_zero).differentiableAt hnhds
  -- The operator norm of `A z` is at most `2`, since `A z` is within `1` of `i`.
  have hA2 : ‖A z‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w' ↦ by
    have h := hAI z hzb w'
    calc ‖A z w'‖ ≤ ‖A z w' - I • w'‖ + ‖I • w'‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 * ‖w'‖ + ‖w'‖ := add_le_add h (by rw [norm_smul, norm_I, one_mul])
      _ = 2 * ‖w'‖ := by ring
  have hξ : ‖fderiv ℝ w z 1‖ ≤ B * E :=
    ((fderiv ℝ w z).unit_le_opNorm 1 (by simp)).trans (hdwB z hzb)
  have hfz := hfB z hzb
  have hdf := hdfB z hzb
  have hdAz := hdA z hzb
  rw [hloc.fderiv_eq, fderiv_clm_apply hAd
    (show DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y 1 - f y) z from (hdir 1).sub hfd),
    fderiv_fun_sub (hdir 1) hfd]
  have h1 : ‖(fderiv ℝ A z).flip (fderiv ℝ w z 1 - f z)‖ ≤ M * (2 * (B * E)) := by
    refine ((fderiv ℝ A z).flip.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul hdAz ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) M.coe_nonneg
  have h2 : ‖(A z).comp (fderiv ℝ (fun y ↦ fderiv ℝ w y 1) z - fderiv ℝ f z)‖ ≤
      2 * (C₁ * E + B * E) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul hA2 ((norm_sub_le _ _).trans (add_le_add hDξ hdf)) (norm_nonneg _)
      (by norm_num)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * (C₁ * E + B * E) + M * (2 * (B * E)) := add_le_add h2 h1
    _ = _ := by ring

/-- **Exponential decay of the second derivative of a Floer half-cylinder.** Let `F` be a
finite-dimensional complex inner product space, `J'` and `X'` of class `C³` on
`univ ×ˢ ball 0 r` and `1`-periodic in `t`, with `J' t 0 = i`. Let `v` be smooth on
`Ioi a ×ˢ univ` and `1`-periodic in `t`, solve Floer's equation
`∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` on `s > a`, and satisfy
`‖v (s, t)‖ + ‖Dv (s, t)‖ ≤ C e^{-κ s}` there, with `κ > 0`. Then there is `C'` with
`‖D²v (s, t)‖ ≤ C' e^{-κ s}` for all `s ≥ a + 1` and all `t`. -/
theorem exists_norm_fderiv_fderiv_le_exp_of_floer {r κ C : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hJ : ContDiffOn ℝ 3
      (fun p : ℝ × F ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ 3 X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (hJ0 : ∀ t w, J' t 0 w = I • w)
    (hv : ContDiffOn ℝ ∞ v (Ioi a ×ˢ univ)) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (heq : ∀ s t, a < s → fderiv ℝ v (s, t) (1, 0) +
      J' t (v (s, t)) (fderiv ℝ v (s, t) (0, 1) - X' (t, v (s, t))) = 0)
    (hdecay : ∀ s t, a < s → ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (-(κ * s))) :
    ∃ C', ∀ s t, a + 1 ≤ s → ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤ C' * Real.exp (-(κ * s)) := by
  set w := v ∘ equivRealProdCLM
  have hU : IsOpen (Ioi a ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  obtain ⟨s₁, C₁, h₁⟩ :=
    exists_norm_fderiv_fderiv_apply_one_le_exp_of_floer hr hκ hJ hX hJper hXper hJ0 hv heq hdecay
  obtain ⟨s₂, C₂, h₂⟩ :=
    exists_norm_fderiv_fderiv_apply_I_le_exp_of_floer hr hκ hJ hX hJper hXper hJ0 hv heq hdecay
  set s₃ := max (max s₁ s₂) (a + 1)
  -- `D²v` is continuous and `1`-periodic in `t`, hence bounded on `Icc (a + 1) s₃ ×ˢ univ`.
  have hvp : Function.Periodic v ((0 : ℝ), (1 : ℝ)) := fun ⟨s, t⟩ ↦ by simpa using hvper s t
  have hper := (hvp.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (Ioi a ×ˢ univ) :=
    (hv.fderiv_of_isOpen hU (m := 1) (by simp)).continuousOn_fderiv_of_isOpen hU le_rfl
  have hcont' : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ v) (p.2, p.1))
      (univ ×ˢ Icc (a + 1) s₃) :=
    hcont.comp continuous_swap.continuousOn fun p hp ↦ ⟨(lt_add_one a).trans_le hp.2.1, mem_univ _⟩
  obtain ⟨M₀, hM₀0, hM₀⟩ :=
    (isCompact_Icc (a := a + 1) (b := s₃)).exists_forall_norm_le_of_continuousOn_of_periodic
    (E := ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] F) (g := fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ v) (p.2, p.1))
    one_ne_zero hcont' fun t s ↦ by simpa using hper (s, t)
  -- The linear change of coordinates `equivRealProdCLM.symm`.
  set L : (ℝ × ℝ) →L[ℝ] ℂ := ((equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ)
  have hvw : v = w ∘ equivRealProdCLM.symm := funext fun p ↦ by simp [w]
  have hfL : fderiv ℝ (⇑(equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ)) = fun _ ↦ L :=
    funext fun _ ↦ ContinuousLinearEquiv.fderiv _
  refine ⟨max ((C₁ + C₂) * ‖L‖ ^ 2) (M₀ * Real.exp (κ * s₃)), fun s t hs ↦ ?_⟩
  have hE0 : 0 ≤ Real.exp (-(κ * s)) := (Real.exp_pos _).le
  rcases le_or_gt s₃ s with hs₃ | hs₃
  · -- For large `s`, through `w` on `ℂ`.
    set z := equivRealProdCLM.symm (s, t)
    have hzre : z.re = s := by simp [z]
    have hsz : max s₁ s₂ ≤ z.re := hzre ▸ (le_max_left _ _).trans hs₃
    have hwz : ContDiffAt ℝ 2 w z := by
      have h := ContDiffOn.contDiffAt_apply_re_im (hv.of_le (m := 2) (by simp)) hU
        (z := z) (by rw [hzre]; exact ⟨(lt_add_one a).trans_le hs, mem_univ _⟩)
      have hw' : (fun y : ℂ ↦ v (y.re, y.im)) = w := funext fun y ↦ by simp [w]
      rwa [hw'] at h
    have hD2w : ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ (C₁ + C₂) * Real.exp (-(κ * s)) := by
      refine hwz.norm_fderiv_fderiv_le_add_fderiv_apply_one_I.trans ?_
      rw [← hzre, add_mul]
      exact add_le_add (h₁ z ((le_max_left _ _).trans hsz))
        (h₂ z ((le_max_right _ _).trans hsz))
    have h := norm_fderiv_fderiv_comp_le (x := ((s, t) : ℝ × ℝ))
      (f := ⇑(equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ)) hwz
      (equivRealProdCLM.symm.contDiff.contDiffAt)
    simp only [hfL, fderiv_const_apply] at h
    rw [ContinuousLinearMap.opNorm_zero, mul_zero, add_zero, ← hvw] at h
    refine h.trans ((mul_le_mul_of_nonneg_right hD2w (by positivity)).trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hE0
  · -- On the compact range, by periodicity and compactness.
    have hbound := hM₀ t s ⟨hs, hs₃.le⟩
    have hexp : 1 ≤ Real.exp (κ * s₃) * Real.exp (-(κ * s)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤ M₀ := hbound
      _ ≤ M₀ * (Real.exp (κ * s₃) * Real.exp (-(κ * s))) :=
          le_mul_of_one_le_right hM₀0 hexp
      _ = M₀ * Real.exp (κ * s₃) * Real.exp (-(κ * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE0

end Floer

end SymplecticGeometry

end
