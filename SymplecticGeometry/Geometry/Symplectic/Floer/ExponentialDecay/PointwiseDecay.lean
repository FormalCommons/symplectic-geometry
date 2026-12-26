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
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.FDerivApply
import SymplecticGeometry.Analysis.Complex.Wirtinger.PointwiseEstimate
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Coefficients
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.DiscEstimate
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Equation
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Pointwise decay of `∂ₛ∂ₛv` and `∂ₜ∂ₛv` for a Floer half-cylinder

Let `F` be a finite-dimensional complex inner product space,
`J' : ℝ → F → AlmostComplexStructure F` and `X' : ℝ × F → F` of class `C³` on
`univ ×ˢ ball 0 r` and `1`-periodic in `t`, with `J' t 0 = i`. Let `v : ℝ × ℝ → F` be smooth
on the half-cylinder `s > a`, solve Floer's equation `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` there,
and satisfy `‖v (s, t)‖ + ‖Dv (s, t)‖ ≤ C e^{-κ s}` with `κ > 0`. Read on `ℂ`,
`w = v ∘ equivRealProdCLM` solves `∂ₛw + A z ∂ₜw = f z`
(`SymplecticGeometry.Floer.fderiv_one_add_eq_of_floer`). This file shows that the derivative of
`ξ = ∂ₛw`, whose values are `∂ₛ∂ₛv` and `∂ₜ∂ₛv`, decays pointwise like `e^{-κ s}`.

## Main results

* `SymplecticGeometry.Floer.exists_norm_fderiv_fderiv_apply_one_le_exp_of_floer`: there are
  `s₁` and `C'` with `‖D(∂ₛw)(z)‖ ≤ C' e^{-κ z.re}` whenever `s₁ ≤ z.re`.

The map `ξ = ∂ₛw` solves `∂ₛξ + A z ∂ₜξ = g z` with `g = ∂ₛf - (∂ₛA) ∂ₜw`
(`TauCeti.fderiv_fderiv_apply_add_eq_of_forall_fderiv_add_eq`). On the disc `ball c 1` with
`c.re` large, `ξ` and `g` are pointwise at most a multiple of `e^{-κ c.re}` by
`SymplecticGeometry.Floer.exists_norm_coefficients_le_ball_of_floer`. The derivative `Dg` is
at most a multiple of `e^{-κ c.re}` plus a multiple of `‖D²w‖`, by the bounds on `D²A` and `D²f`
of `SymplecticGeometry.Floer.exists_norm_fderiv_fderiv_coefficients_le_of_norm_le_exp`, and the
`L⁴` norm of `D²w` on the disc decays like `e^{-κ c.re}` by
`SymplecticGeometry.Floer.exists_eLpNorm_fderiv_fderiv_apply_le_exp_of_floer`. The pointwise
interior estimate `SymplecticGeometry.exists_enorm_fderiv_le_eLpNorm_preimage_sub`, with `p = 4`
and a constant that does not depend on `c`, then bounds `‖Dξ(c)‖` by these `L⁴` norms.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix B.4][McDuffSalamon2012]
* [D. Salamon, *Lectures on Floer homology*, Lecture 2][Salamon1999]
-/

public section

open Complex Filter MeasureTheory Metric Set Topology TauCeti
open scoped ENNReal NNReal ContDiff

namespace SymplecticGeometry

namespace Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {J' : ℝ → F → AlmostComplexStructure F} {X' : ℝ × F → F} {v : ℝ × ℝ → F} {a : ℝ}

/-- The pointwise bound on the derivative of the right-hand side `g = ∂ₛf - (∂ₛA) ∂ₜw` of the
equation of `∂ₛw`. Under the hypotheses of
`exists_norm_fderiv_fderiv_coefficients_le_of_norm_le_exp`, there are `s₀` and `K ≥ 0` such that
at every `z` with `s₀ ≤ z.re` where `w`, `A` and `f` are `C²`, if `‖v‖` and `‖Dw‖` are at most
`B E` at `z`, with `0 ≤ B` and `E ≤ 1`, and `‖DA z‖ ≤ M`, then
`‖Dg z‖ ≤ K (3 + B + B²) B E + (K (1 + B) + M) ‖D²w z‖`.
It combines the bounds on `D²A` and `D²f` of that lemma with the product rule. -/
private lemma exists_norm_fderiv_fderiv_apply_one_sub_le_of_floer {r κ C : ℝ} (hr : 0 < r)
    (hκ : 0 < κ)
    (hJ : ContDiffOn ℝ 3
      (fun p : ℝ × F ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ 3 X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (hX0 : ∀ t, X' (t, 0) = 0) (hv : ContDiffOn ℝ 2 v (Ioi a ×ˢ univ))
    (hdecay : ∀ s t, a < s → ‖v (s, t)‖ ≤ C * Real.exp (-(κ * s))) :
    ∃ s₀ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, s₀ ≤ z.re → ∀ {B M E : ℝ}, 0 ≤ B → E ≤ 1 →
      ContDiffAt ℝ 2 (v ∘ equivRealProdCLM) z →
      ContDiffAt ℝ 2
        (fun z : ℂ ↦ LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap) z →
      ContDiffAt ℝ 2 (fun z : ℂ ↦ J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))) z →
      ‖v (z.re, z.im)‖ ≤ B * E → ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖ ≤ B * E →
      ‖fderiv ℝ
        (fun z : ℂ ↦ LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap) z‖ ≤
        M →
      ‖fderiv ℝ (fun z ↦
          fderiv ℝ (fun z : ℂ ↦ J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))) z 1 -
          fderiv ℝ (fun z : ℂ ↦
            LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap) z 1
            (fderiv ℝ (v ∘ equivRealProdCLM) z I)) z‖ ≤
        K * (3 + B + B ^ 2) * B * E + (K * (1 + B) + M) *
          ‖fderiv ℝ (fderiv ℝ (v ∘ equivRealProdCLM)) z‖ := by
  obtain ⟨s₀, -, C₃, hC₃⟩ :=
    exists_norm_fderiv_fderiv_coefficients_le_of_norm_le_exp hr hκ hJ hX hJper hXper hX0 hv hdecay
  refine ⟨s₀, max C₃ 0, le_max_right _ _, fun z hz B M E hB0 hE1 hw hA hf hxBE hdBE hdA ↦ ?_⟩
  obtain ⟨hDDA, hDDf⟩ := hC₃ z hz
  set w := v ∘ equivRealProdCLM
  set A : ℂ → F →L[ℝ] F :=
    fun z ↦ LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap
  set f : ℂ → F := fun z ↦ J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))
  set C₃' := max C₃ 0
  have hC₃' : 0 ≤ C₃' := le_max_right _ _
  set d := ‖fderiv ℝ w z‖
  set n := ‖fderiv ℝ (fderiv ℝ w) z‖
  have hd0 : 0 ≤ d := norm_nonneg (fderiv ℝ w z)
  have hn0 : 0 ≤ n := norm_nonneg (fderiv ℝ (fderiv ℝ w) z)
  have hdB : d ≤ B := hdBE.trans (mul_le_of_le_one_right hB0 hE1)
  have hd2 : d ^ 2 ≤ B * (B * E) := by nlinarith
  have hd2' : d ^ 2 ≤ B ^ 2 := by nlinarith
  have hP2f : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C₃' * (B * E + B * E + B * (B * E) + n) :=
    hDDf.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hC₃'))
  have hP2A := mul_le_mul (hDDA.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity)).trans (mul_le_mul_of_nonneg_left
      (show 1 + d ^ 2 + n ≤ 1 + B ^ 2 + n by linarith) hC₃'))) hdBE hd0 (by positivity)
  have hmn : ‖fderiv ℝ A z‖ * n ≤ M * n := mul_le_mul_of_nonneg_right hdA hn0
  -- The norm of `Dg z`, from the product rule. The operator norms of the third-order term
  -- `D²A z` are only reached through lemmas, since their instance is slow to find.
  have hflip {H : Type _} [NormedAddCommGroup H] [NormedSpace ℝ H] (T : ℂ →L[ℝ] ℂ →L[ℝ] H)
      (x : ℂ) : ‖T.flip x‖ ≤ ‖T‖ * ‖x‖ :=
    (T.flip.le_opNorm x).trans_eq (by rw [T.opNorm_flip])
  have hu : ‖fderiv ℝ w z I‖ ≤ d := (fderiv ℝ w z).unit_le_opNorm I (by simp)
  have e1 := hflip (fderiv ℝ (fderiv ℝ f) z) 1
  have e2 : ‖(fderiv ℝ A z 1).comp ((fderiv ℝ (fderiv ℝ w) z).flip I)‖ ≤ ‖fderiv ℝ A z‖ * n :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      ((fderiv ℝ A z).unit_le_opNorm 1 (by simp))
      ((hflip _ I).trans_eq (by rw [norm_I, mul_one])) (norm_nonneg _)
      (ContinuousLinearMap.opNorm_nonneg _))
  have hR1 := hflip (fderiv ℝ (fderiv ℝ A) z) 1
  rw [norm_one, mul_one] at e1 hR1
  have e3 := ((fderiv ℝ (fderiv ℝ A) z).flip 1).flip.le_opNorm (fderiv ℝ w z I)
  rw [ContinuousLinearMap.opNorm_flip] at e3
  have e3' := mul_le_mul hR1 hu (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
  have hD := (norm_sub_le _ _).trans
    (add_le_add e1 ((norm_add_le _ _).trans (add_le_add e2 (e3.trans e3'))))
  rw [← ((hf.hasFDerivAt_fderiv_apply le_rfl 1).fun_sub ((hA.hasFDerivAt_fderiv_apply le_rfl
    1).clm_apply (hw.hasFDerivAt_fderiv_apply le_rfl I))).fderiv] at hD
  have hlast : C₃' * (B * E + B * E + B * (B * E) + n) + (M * n + C₃' * (1 + B ^ 2 + n) *
      (B * E)) ≤ C₃' * (3 + B + B ^ 2) * B * E + (C₃' * (1 + B) + M) * n := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC₃' hB0) hn0) (sub_nonneg.2 hE1)]
  linarith

/-- **Pointwise decay of the derivative of `∂ₛv` for a Floer half-cylinder.** Let `J'` and `X'`
be of class `C³` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`, with `J' t 0 = i`, and let `v`
be smooth on `Ioi a ×ˢ univ`, solve `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` there, and satisfy
`‖v (s, t)‖ + ‖Dv (s, t)‖ ≤ C e^{-κ s}` with `κ > 0`. With `w = v ∘ equivRealProdCLM`, there
are `s₁` and `C'` such that the derivative of `∂ₛw` at `z`, which holds `∂ₛ∂ₛv` and `∂ₜ∂ₛv`,
has norm at most `C' e^{-κ z.re}` whenever `s₁ ≤ z.re`. -/
theorem exists_norm_fderiv_fderiv_apply_one_le_exp_of_floer {r κ C : ℝ} (hr : 0 < r)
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
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (v ∘ equivRealProdCLM) z 1) z‖ ≤
        C' * Real.exp (-(κ * z.re)) := by
  set w := v ∘ equivRealProdCLM
  set A : ℂ → F →L[ℝ] F :=
    fun z ↦ LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap
  set f : ℂ → F := fun z ↦ J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))
  have hJ2 := hJ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hX2 := hX.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  obtain ⟨δ, hδ, hest⟩ :=
    exists_enorm_fderiv_le_eLpNorm_preimage_sub (F := F) (p := 4) (by norm_num)
  obtain ⟨s₁, M, B, hB⟩ := exists_norm_coefficients_le_ball_of_floer hr hκ hJ2 hX2 hJper hXper
    hJ0 hv heq hdecay (NNReal.coe_pos.2 hδ) 1
  obtain ⟨s₂, C₂, hC₂⟩ := exists_eLpNorm_fderiv_fderiv_apply_le_exp_of_floer 1 hr hκ hJ2 hX2
    hJper hXper hJ0 hv heq hdecay
  have hX0 := eq_zero_of_floer_of_norm_add_norm_fderiv_le_exp hr hκ hJ.continuousOn
    hX.continuousOn heq hdecay
  obtain ⟨s₀, K₃, hK₃, hDg⟩ := exists_norm_fderiv_fderiv_apply_one_sub_le_of_floer hr hκ hJ hX
    hJper hXper hX0 (hv.of_le (by simp))
    (fun s t hs ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hdecay s t hs))
  lift K₃ to ℝ≥0 using hK₃
  obtain ⟨K, hK⟩ := hest isOpen_ball (isCompact_singleton (x := (0 : ℂ)))
    (singleton_subset_iff.2 (mem_ball_self one_pos)) M
  set C₂' := max C₂ 0
  have hB0 : (0 : ℝ) ≤ B := B.coe_nonneg
  -- The constants of the bound on `Dg`.
  set K₁ : ℝ := K₃ * (3 + B + B ^ 2) * B
  set K₂ : ℝ := K₃ * (1 + B) + M
  have hK₂ : 0 ≤ K₂ := by positivity
  set V := volume (ball (0 : ℂ) 1) ^ (4 : ℝ≥0∞).toReal⁻¹
  have hV : V ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by simp) MeasureTheory.measure_ball_lt_top.ne
  refine ⟨max (max s₁ s₂) (max (s₀ + 1) 0),
    K * (V.toReal * (B + (1 + M) * B + K₁) + K₂ * (C₂' + C₂')), fun c hc ↦ ?_⟩
  have hc₁ : s₁ ≤ c.re := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc₂ : s₂ ≤ c.re := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc₀ : s₀ + 1 ≤ c.re := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 ≤ c.re := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  set E := Real.exp (-(κ * c.re))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  obtain ⟨hw, hA, hf, hfl, hAI, hdA, hwB, hdwB, -, hdfB⟩ := hB c hc₁
  have hball : (· - c) ⁻¹' ball (0 : ℂ) 1 = ball c 1 := by ext; simp [dist_eq]
  have hzs₀ : ∀ z ∈ ball c 1, s₀ ≤ z.re := fun z hz ↦ by
    have := (abs_re_le_norm (z - c)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [sub_re] at this
    linarith [neg_abs_le (z.re - c.re)]
  -- Regularity on `ball c 1`.
  have hw2 : ContDiffOn ℝ 2 w (ball c 1) := hw.of_le (by simp)
  have hA1 : DifferentiableOn ℝ A (ball c 1) := hA.differentiableOn (by norm_num)
  have hdir : ∀ e : ℂ, ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ w z e) (ball c 1) := fun e ↦
    (hw.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const
  -- The equation of `ξ = ∂ₛw`, with right-hand side `g = ∂ₛf - (∂ₛA) ∂ₜw`.
  set ξ : ℂ → F := fun z ↦ fderiv ℝ w z 1
  set g : ℂ → F := fun z ↦ fderiv ℝ f z 1 - fderiv ℝ A z 1 (fderiv ℝ w z I)
  have heqξ : ∀ z ∈ ball c 1, fderiv ℝ ξ z 1 + A z (fderiv ℝ ξ z I) = g z := fun z hz ↦
    fderiv_fderiv_apply_add_eq_of_forall_fderiv_add_eq isOpen_ball hw2 hA1 hfl hz 1
  -- Pointwise bounds on `ξ`, `g` and `Dg` on `ball c 1`.
  have hξB : ∀ z ∈ ball c 1, ‖ξ z‖ ≤ B * E := fun z hz ↦
    ((fderiv ℝ w z).unit_le_opNorm 1 (by simp)).trans (hdwB z hz)
  have hgB : ∀ z ∈ ball c 1, ‖g z‖ ≤ (1 + M) * B * E := fun z hz ↦ by
    have h1 : ‖fderiv ℝ f z 1‖ ≤ B * E :=
      ((fderiv ℝ f z).unit_le_opNorm 1 (by simp)).trans (hdfB z hz)
    have h2 : ‖fderiv ℝ A z 1 (fderiv ℝ w z I)‖ ≤ M * (B * E) :=
      ((fderiv ℝ A z 1).le_opNorm _).trans (mul_le_mul
        (((fderiv ℝ A z).unit_le_opNorm 1 (by simp)).trans (hdA z hz))
        (((fderiv ℝ w z).unit_le_opNorm I (by simp)).trans (hdwB z hz)) (norm_nonneg _)
        M.coe_nonneg)
    calc ‖g z‖ ≤ B * E + M * (B * E) := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = (1 + M) * B * E := by ring
  have hg1 : ContDiffOn ℝ 1 g (ball c 1) :=
    ((hf.fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply contDiffOn_const).sub
      (((hA.fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply contDiffOn_const).clm_apply
        ((hdir I).of_le (by simp)))
  have hDgB : ∀ z ∈ ball c 1, ‖fderiv ℝ g z‖ ≤ K₁ * E + K₂ * ‖fderiv ℝ (fderiv ℝ w) z‖ :=
    fun z hz ↦ (hDg z (hzs₀ z hz) hB0 hE1 (hw2.contDiffAt (isOpen_ball.mem_nhds hz))
      (hA.contDiffAt (isOpen_ball.mem_nhds hz)) (hf.contDiffAt (isOpen_ball.mem_nhds hz))
      (by simpa using hwB z hz) (hdwB z hz) (hdA z hz)).trans_eq (by ring)
  -- The `L⁴` norms over `ball c 1`.
  set μ := volume.restrict (ball c 1)
  -- A pointwise bound gives an `L⁴` bound, first for real functions, then through their norms
  -- for maps into `F`. A `have` fixes the universe of its codomain, hence the two steps.
  have hLp (h : ℂ → ℝ) (hh : ContinuousOn h (ball c 1)) {D : ℝ}
      (hhB : ∀ z ∈ ball c 1, ‖h z‖ ≤ D) : eLpNorm h 4 μ ≤ ENNReal.ofReal (V.toReal * D) := by
    refine (eLpNorm_le_of_ae_bound (hh.aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball hhB)).trans_eq ?_
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center, ENNReal.ofReal_mul
      ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hV]
  have hLpF (h : ℂ → F) (hh : ContinuousOn h (ball c 1)) {D : ℝ}
      (hhB : ∀ z ∈ ball c 1, ‖h z‖ ≤ D) : eLpNorm h 4 μ ≤ ENNReal.ofReal (V.toReal * D) := by
    rw [← eLpNorm_norm _ (hh.aestronglyMeasurable measurableSet_ball)]
    exact hLp _ hh.norm fun z hz ↦ (norm_norm (h z)).trans_le (hhB z hz)
  have hξ4 := hLpF ξ (hdir 1).continuousOn hξB
  have hg4 := hLpF g hg1.continuousOn hgB
  have hD4 : ∀ e : ℂ, ‖e‖ ≤ 1 →
      eLpNorm (fun z ↦ ‖fderiv ℝ (fun z ↦ fderiv ℝ w z e) z‖) 4 μ ≤ ENNReal.ofReal (C₂' * E) :=
    fun e he ↦ by
      rw [eLpNorm_norm _ (((hdir e).continuousOn_fderiv_of_isOpen isOpen_ball
        (by simp)).aestronglyMeasurable measurableSet_ball)]
      exact ((eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans
        (hC₂ c hc₂ e he)).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0))
  have hDg4 : eLpNorm (fderiv ℝ g) 4 μ ≤
      ENNReal.ofReal (V.toReal * (K₁ * E) + K₂ * (C₂' * E + C₂' * E)) := by
    calc eLpNorm (fderiv ℝ g) 4 μ
        ≤ eLpNorm ((fun _ ↦ K₁ * E) + K₂ • ((fun z ↦ ‖fderiv ℝ (fun z ↦ fderiv ℝ w z 1) z‖) +
            (fun z ↦ ‖fderiv ℝ (fun z ↦ fderiv ℝ w z I) z‖))) 4 μ := by
          refine eLpNorm_mono_ae_real ((hg1.continuousOn_fderiv_of_isOpen isOpen_ball
            le_rfl).aestronglyMeasurable measurableSet_ball)
            (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact (hDgB z hz).trans (by
            gcongr
            exact (hw2.contDiffAt
              (isOpen_ball.mem_nhds hz)).norm_fderiv_fderiv_le_add_fderiv_apply_one_I)
      _ ≤ eLpNorm (fun _ ↦ K₁ * E) 4 μ + ‖K₂‖ₑ *
            (eLpNorm (fun z ↦ ‖fderiv ℝ (fun z ↦ fderiv ℝ w z 1) z‖) 4 μ +
              eLpNorm (fun z ↦ ‖fderiv ℝ (fun z ↦ fderiv ℝ w z I) z‖) 4 μ) := by
          refine (eLpNorm_add_le (by norm_num)).trans ?_
          rw [eLpNorm_const_smul]
          gcongr
          exact eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal (V.toReal * (K₁ * E)) + ENNReal.ofReal K₂ *
            (ENNReal.ofReal (C₂' * E) + ENNReal.ofReal (C₂' * E)) := by
          gcongr
          · exact hLp (fun _ : ℂ ↦ K₁ * E) continuousOn_const fun _ _ ↦
              (Real.norm_of_nonneg (show 0 ≤ K₁ * E by positivity)).le
          · rw [Real.eNorm_eq_ofReal hK₂]
          · exact hD4 1 (by simp)
          · exact hD4 I (by simp)
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK₂,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- The pointwise interior estimate at `c`.
  have hmain := hK c ξ g A (by rw [hball]; exact hdir 1) (by rwa [hball]) (by rwa [hball])
    (by rwa [hball]) (by rwa [hball]) c (by simp)
  rw [hball, show ((4 : ℝ≥0) : ℝ≥0∞) = 4 by norm_num] at hmain
  have htot : ‖fderiv ℝ ξ c‖ₑ ≤ (K : ℝ≥0∞) * (ENNReal.ofReal (V.toReal * (B * E)) +
      ENNReal.ofReal (V.toReal * ((1 + M) * B * E)) +
      ENNReal.ofReal (V.toReal * (K₁ * E) + K₂ * (C₂' * E + C₂' * E))) :=
    hmain.trans (by gcongr)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at htot
  refine htot.trans_eq ?_
  ring

end Floer

end SymplecticGeometry

end
