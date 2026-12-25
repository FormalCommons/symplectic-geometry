/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Geometry.Symplectic.AlmostComplex
import SymplecticGeometry.Analysis.Complex.Wirtinger.PointwiseEstimate
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Coefficients
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Equation

/-!
# `L⁴` decay of the second derivatives of a Floer half-cylinder on discs

Let `F` be a finite-dimensional complex inner product space, `J' : ℝ → F → AlmostComplexStructure F`
and `X' : ℝ × F → F` of class `C²` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`, with
`J' t 0 = i`. Let `v : ℝ × ℝ → F` be smooth on the half-cylinder `s > a`, solve Floer's equation
`∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` there, and satisfy
`‖v (s, t)‖ + ‖Dv (s, t)‖ ≤ C e^{-κ s}` with `κ > 0`. Read on `ℂ`, `w = v ∘ equivRealProdCLM`
solves `∂ₛw + A z ∂ₜw = f z` (`SymplecticGeometry.Floer.fderiv_one_add_eq_of_floer`). This file
shows that the `L⁴` norm of the derivative of each `∂ₑw`, `‖e‖ ≤ 1`, on a closed disc of fixed
radius about `c` decays like `e^{-κ c.re}`.

## Main results

* `SymplecticGeometry.Floer.exists_eLpNorm_fderiv_fderiv_apply_le_exp_of_floer`: for every
  radius `ρ` there are `s₁` and `C'` with
  `‖D(∂ₑw)‖_{L⁴(closedBall c ρ)} ≤ C' e^{-κ c.re}` whenever `s₁ ≤ c.re` and `‖e‖ ≤ 1`.

The proof applies the interior estimate
`SymplecticGeometry.exists_eLpNorm_fderiv_fderiv_apply_closedBall_le_eLpNorm_ball`, with `p = 4`,
on the discs `closedBall c ρ ⊆ ball c (ρ + 1)`, whose constant does not depend on `c`. For `c.re`
large, the pointwise bounds of `SymplecticGeometry.Floer.exists_norm_coefficients_le_of_norm_le_exp`
put `A` within the `δ` of that estimate of `i` and bound `DA` uniformly, and they bound `w`, `f`
and `Df` on `ball c (ρ + 1)` by a multiple of `e^{-κ c.re}`, hence their `L⁴` norms there. The
hypothesis `X' (t, 0) = 0` of those bounds comes from
`SymplecticGeometry.Floer.eq_zero_of_floer_of_norm_add_norm_fderiv_le_exp`.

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

/-- **`L⁴` decay of the second derivatives of a Floer half-cylinder on discs.** Let `J'` and
`X'` be of class `C²` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`, with `J' t 0 = i`, and let
`v` be smooth on `Ioi a ×ˢ univ`, solve `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` there, and satisfy
`‖v (s, t)‖ + ‖Dv (s, t)‖ ≤ C e^{-κ s}` with `κ > 0`. With `w = v ∘ equivRealProdCLM`, for every
`ρ` there are `s₁` and `C'` such that for every `c` with `s₁ ≤ c.re` and every `e` with
`‖e‖ ≤ 1`, the `L⁴` norm of the derivative of `∂ₑw` on `closedBall c ρ` is at most
`C' e^{-κ c.re}`. -/
theorem exists_eLpNorm_fderiv_fderiv_apply_le_exp_of_floer {r κ C : ℝ} (ρ : ℝ) (hr : 0 < r)
    (hκ : 0 < κ)
    (hJ : ContDiffOn ℝ 2
      (fun p : ℝ × F ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ 2 X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (hJ0 : ∀ t w, J' t 0 w = I • w)
    (hv : ContDiffOn ℝ ∞ v (Ioi a ×ˢ univ))
    (heq : ∀ s t, a < s → fderiv ℝ v (s, t) (1, 0) +
      J' t (v (s, t)) (fderiv ℝ v (s, t) (0, 1) - X' (t, v (s, t))) = 0)
    (hdecay : ∀ s t, a < s → ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (-(κ * s))) :
    ∃ s₁ C' : ℝ, ∀ c : ℂ, s₁ ≤ c.re → ∀ e : ℂ, ‖e‖ ≤ 1 →
      eLpNorm (fderiv ℝ (fun z ↦ fderiv ℝ (v ∘ equivRealProdCLM) z e)) 4
          (volume.restrict (closedBall c ρ)) ≤
        ENNReal.ofReal (C' * Real.exp (-(κ * c.re))) := by
  set U : Set (ℝ × F) := univ ×ˢ ball 0 r
  set A : ℂ → F →L[ℝ] F :=
    fun z ↦ LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap
  set f : ℂ → F := fun z ↦ J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))
  have hw_eq : (fun z : ℂ ↦ v (z.re, z.im)) = v ∘ equivRealProdCLM := funext fun z ↦ by simp
  have hX0 := eq_zero_of_floer_of_norm_add_norm_fderiv_le_exp hr hκ hJ.continuousOn
    hX.continuousOn heq hdecay
  have hvdecay : ∀ s t, a < s → ‖v (s, t)‖ ≤ C * Real.exp (-(κ * s)) := fun s t hs ↦
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hdecay s t hs)
  have hdvdecay : ∀ s t, a < s → ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (-(κ * s)) := fun s t hs ↦
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hdecay s t hs)
  obtain ⟨s₀, has₀, C₁, hC₁⟩ := exists_norm_coefficients_le_of_norm_le_exp hr hκ hJ hX hJper
    hXper hJ0 hX0 (hv.differentiableOn (by simp)) hvdecay
  set C₀ := max C₁ 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  obtain ⟨δ, hδ, hest⟩ :=
    exists_eLpNorm_fderiv_fderiv_apply_closedBall_le_eLpNorm_ball (F := F) (p := 4)
      (by norm_num) (by simp)
  -- Choice of `s₄`: beyond it, `A` is within `δ` of `i` and `v` stays in `ball 0 r`.
  have hexp : Tendsto (fun s ↦ C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 (((hexp.const_mul C₀).eventually
    (ge_mem_nhds (show C₀ * 0 < δ by simpa using hδ))))
  obtain ⟨s₃, hs₃⟩ := eventually_atTop.1 (hexp.eventually (gt_mem_nhds hr))
  set s₄ := max s₀ (max s₂ s₃)
  set L := ‖(equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖
  have hL : 0 ≤ L := norm_nonneg _
  set M : ℝ≥0 := Real.toNNReal (C₀ * (1 + L * (|C| * Real.exp (-(κ * s₄)))))
  set R := ρ + 1
  obtain ⟨K, hK⟩ := hest (lt_add_one ρ) M
  -- Smoothness on the half-plane `W` beyond `s₄`.
  set W : Set ℂ := {z | s₄ < z.re}
  have hWo : IsOpen W := isOpen_lt continuous_const continuous_re
  have hWa : ∀ z ∈ W, a < z.re := fun z hz ↦
    has₀.trans_le ((le_max_left _ _).trans (le_of_lt hz))
  have hWv : ∀ z ∈ W, ‖v (z.re, z.im)‖ ≤ C * Real.exp (-(κ * z.re)) := fun z hz ↦
    hvdecay _ _ (hWa z hz)
  have hWr : ∀ z ∈ W, (z.im, v (z.re, z.im)) ∈ U := fun z hz ↦
    ⟨mem_univ _, mem_ball_zero_iff.2 ((hWv z hz).trans_lt
      (hs₃ _ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_of_lt hz))))⟩
  have hwW : ContDiffOn ℝ ∞ (fun z : ℂ ↦ v (z.re, z.im)) W := by
    rw [hw_eq]
    exact hv.comp equivRealProdCLM.contDiff.contDiffOn fun z hz ↦ by
      simpa using hWa z hz
  have hpair : ContDiffOn ℝ 2 (fun z : ℂ ↦ (z.im, v (z.re, z.im))) W :=
    (imCLM.contDiff.contDiffOn.prodMk hwW).of_le (by simp)
  have hAW : ContDiffOn ℝ 2 A W := hJ.comp hpair hWr
  have hG : ContDiffOn ℝ 2 (fun p : ℝ × F ↦ J' p.1 p.2 (X' p)) U :=
    (hJ.clm_apply hX).congr fun p _ ↦ by simp
  have hfW : ContDiffOn ℝ 2 f W := hG.comp hpair hWr
  have hdfW : ContinuousOn (fderiv ℝ f) W :=
    hfW.continuousOn_fderiv_of_isOpen hWo (by norm_num)
  -- The bound on `Dw`.
  have hdw : ∀ z ∈ W, ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖ ≤
      L * (C * Real.exp (-(κ * z.re))) := fun z hz ↦ by
    rw [ContinuousLinearEquiv.comp_right_fderiv, mul_comm]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ hL)
    simpa using hdvdecay _ _ (hWa z hz)
  refine ⟨s₄ + R, K * 3 * (volume (ball (0 : ℂ) R) ^ (4 : ℝ≥0∞).toReal⁻¹).toReal *
    ((1 + C₀) * (1 + L) * (|C| * Real.exp (κ * R))), fun c hc e he ↦ ?_⟩
  have hre : ∀ z ∈ ball c R, c.re - R < z.re := fun z hz ↦ by
    have := (abs_re_le_norm (z - c)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [sub_re] at this
    linarith [neg_abs_le (z.re - c.re)]
  have hballW : ball c R ⊆ W := fun z hz ↦ by
    change s₄ < z.re
    linarith [hre z hz]
  -- Pointwise bounds on `ball c R`.
  set P := |C| * Real.exp (κ * R) * Real.exp (-(κ * c.re))
  have hP0 : 0 ≤ P := by positivity
  have hCP : ∀ z ∈ ball c R, C * Real.exp (-(κ * z.re)) ≤ P := fun z hz ↦ by
    have h1 : Real.exp (-(κ * z.re)) ≤ Real.exp (κ * R) * Real.exp (-(κ * c.re)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [hre z hz]
    calc C * Real.exp (-(κ * z.re)) ≤ |C| * Real.exp (-(κ * z.re)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * (Real.exp (κ * R) * Real.exp (-(κ * c.re))) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
      _ = P := by ring
  set B := (1 + C₀) * (1 + L) * P
  have hPB : P ≤ B := le_mul_of_one_le_left hP0 (by nlinarith)
  have hC₀P : C₀ * P ≤ B := by
    have : C₀ ≤ (1 + C₀) * (1 + L) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hP0
  have hcoef : ∀ z ∈ ball c R, _ := fun z hz ↦
    hC₁ z ((le_max_left _ _).trans (le_of_lt (hballW hz)))
  have hwB : ∀ z ∈ ball c R, ‖(v ∘ equivRealProdCLM) z‖ ≤ B := fun z hz ↦ by
    simpa using ((hWv z (hballW hz)).trans (hCP z hz)).trans hPB
  have hfB : ∀ z ∈ ball c R, ‖f z‖ ≤ B := fun z hz ↦ by
    refine ((hcoef z hz).2.2.1.trans ?_).trans hC₀P
    exact mul_le_mul (le_max_left _ _) ((hWv z (hballW hz)).trans (hCP z hz)) (norm_nonneg _)
      hC₀
  have hdfB : ∀ z ∈ ball c R, ‖fderiv ℝ f z‖ ≤ B := fun z hz ↦ by
    have h1 := (hcoef z hz).2.2.2
    have h2 := (hWv z (hballW hz)).trans (hCP z hz)
    have h3 := (hdw z (hballW hz)).trans (mul_le_mul_of_nonneg_left (hCP z hz) hL)
    calc ‖fderiv ℝ f z‖ ≤ C₀ * (P + L * P) := h1.trans (mul_le_mul (le_max_left _ _)
          (add_le_add h2 h3) (by positivity) hC₀)
      _ = (C₀ * (1 + L)) * P := by ring
      _ ≤ B := mul_le_mul_of_nonneg_right (by nlinarith) hP0
  -- The interior estimate.
  have hmain := hK c (v ∘ equivRealProdCLM) f A (by rw [← hw_eq]; exact hwW.mono hballW)
    ((hAW.differentiableOn (by norm_num)).mono hballW)
    (fun z hz w' ↦ by
      have hz' := hballW hz
      refine ((hcoef z hz).1 w').trans ?_
      have h1 : C₁ * ‖v (z.re, z.im)‖ ≤ C₀ * (C * Real.exp (-(κ * z.re))) :=
        mul_le_mul (le_max_left _ _) (hWv z hz') (norm_nonneg _) hC₀
      have h2 : C₀ * (C * Real.exp (-(κ * z.re))) ≤ δ :=
        hs₂ _ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_of_lt hz'))
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _))
    (fun z hz ↦ by
      have hz' := hballW hz
      refine (hcoef z hz).2.1.trans ?_
      refine le_trans ?_ (Real.le_coe_toNNReal _)
      refine mul_le_mul (le_max_left _ _) ?_ (by positivity) hC₀
      gcongr
      refine (hdw z hz').trans (mul_le_mul_of_nonneg_left ?_ hL)
      calc C * Real.exp (-(κ * z.re)) ≤ |C| * Real.exp (-(κ * z.re)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * Real.exp (-(κ * s₄)) := by
            gcongr
            exact le_of_lt hz')
    (fun z hz ↦ fderiv_one_add_eq_of_floer (heq _ _ (hWa z (hballW hz)))) e he
  -- The `L⁴` norms over `ball c R`.
  set V := volume (ball (0 : ℂ) R) ^ (4 : ℝ≥0∞).toReal⁻¹
  have hV : V ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by simp) MeasureTheory.measure_ball_lt_top.ne
  have hLp {E : Type _} [NormedAddCommGroup E] (g : ℂ → E) (hg : ContinuousOn g (ball c R))
      (hgB : ∀ z ∈ ball c R, ‖g z‖ ≤ B) :
      eLpNorm g 4 (volume.restrict (ball c R)) ≤ V * ENNReal.ofReal B := by
    refine (eLpNorm_le_of_ae_bound (hg.aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball hgB)).trans_eq ?_
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
  have hw := hLp _ (by rw [← hw_eq]; exact (hwW.continuousOn).mono hballW) hwB
  have hf' := hLp _ (hfW.continuousOn.mono hballW) hfB
  have hdf := hLp _ (hdfW.mono hballW) hdfB
  calc _ ≤ (K : ℝ≥0∞) * (V * ENNReal.ofReal B + V * ENNReal.ofReal B +
        V * ENNReal.ofReal B) := hmain.trans (by gcongr)
    _ = ENNReal.ofReal (K * (3 * (V.toReal * B))) := by
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        congr 1
        rw [show 3 * (V.toReal * B) = V.toReal * B + V.toReal * B + V.toReal * B by ring,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hV]
    _ = _ := by
        congr 1
        simp only [B, P]
        ring

end Floer

end SymplecticGeometry

end
