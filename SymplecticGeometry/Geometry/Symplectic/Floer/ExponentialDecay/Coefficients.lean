/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.AlmostComplex
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.FDeriv.Prod.Basic
import SymplecticGeometry.Analysis.Calculus.MeanValue
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Pointwise bounds on the coefficients of Floer's equation of a half-cylinder

Let `F` be a finite-dimensional complex normed space, `J' : ℝ → F → AlmostComplexStructure F`
and `X' : ℝ × F → F` of class `C²` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`, with
`J' t 0 = i` and `X' (t, 0) = 0`. A map `v : ℝ × ℝ → F` that solves Floer's equation
`∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` reads on `ℂ`, through `Complex.equivRealProdCLM`, as
`∂ₛw + A z ∂ₜw = f z` with `w z = v (z.re, z.im)`, `A z = J'(z.im, w z)` and
`f z = J'(z.im, w z) X'(z.im, w z)` (`SymplecticGeometry.Floer.fderiv_one_add_eq_of_floer`).
This file bounds `A` and `f` and their first and second derivatives by `w`, `Dw` and `D²w`,
uniformly in `z` for large `z.re`, once `v (s, t)` decays exponentially in `s`.

## Main results

* `SymplecticGeometry.Floer.exists_norm_coefficients_le_of_norm_le_exp`: for `z.re` large,
  `‖A z w' - i w'‖ ≤ C ‖w z‖ ‖w'‖`, `‖DA z‖ ≤ C (1 + ‖Dw z‖)`, `‖f z‖ ≤ C ‖w z‖` and
  `‖Df z‖ ≤ C (‖w z‖ + ‖Dw z‖)`. These are the bounds that the interior estimates of
  `SymplecticGeometry.Analysis.Complex.Wirtinger.PointwiseEstimate` need, applied to the
  equation and to its derivative in `s`. The last bound uses `X' (t, 0) = 0`, which
  `SymplecticGeometry.Floer.eq_zero_of_floer_of_norm_add_norm_fderiv_le_exp` derives from the
  equation: then `f` vanishes for `w = 0`, and so does its derivative in `t`.
* `SymplecticGeometry.Floer.exists_norm_fderiv_fderiv_coefficients_le_of_norm_le_exp`: for
  `J'` and `X'` of class `C³` and `v` of class `C²`, the second derivatives are bounded too:
  `‖D²A z‖ ≤ C (1 + ‖Dw z‖² + ‖D²w z‖)` and
  `‖D²f z‖ ≤ C (‖w z‖ + ‖Dw z‖ + ‖Dw z‖² + ‖D²w z‖)`. These come from the second-order chain
  rule `Complex.fderiv_fderiv_comp_im_prod_apply`. In the second, the term `∂ₜ∂ₜ G` of the
  second derivative of `G (t, x) = J'(t, x) X'(t, x)` vanishes at `x = 0`, so that it is at most
  a constant times `‖x‖` once `G` is `C³`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix B.4][McDuffSalamon2012]
* [D. Salamon, *Lectures on Floer homology*, Lecture 2][Salamon1999]
-/

public section

open Complex Filter Metric Set Topology TauCeti

namespace SymplecticGeometry

namespace Floer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {J' : ℝ → F → AlmostComplexStructure F} {X' : ℝ × F → F} {v : ℝ × ℝ → F} {a : ℝ}

/-- **Pointwise bounds on the coefficients of Floer's equation read on `ℂ`.** Let `J'` and
`X'` be of class `C²` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`, with `J' t 0 = i` and
`X' (t, 0) = 0`, and let `v` be differentiable on `Ioi a ×ˢ univ` with
`‖v (s, t)‖ ≤ C e^{-κ s}`, `κ > 0`. With `w z = v (z.re, z.im)`, `A z = J'(z.im, w z)` and
`f z = J'(z.im, w z) X'(z.im, w z)`, there are `s₀ > a` and `C'` such that at every `z` with
`s₀ ≤ z.re`: `‖A z w' - i w'‖ ≤ C' ‖w z‖ ‖w'‖` for all `w'`, `‖DA z‖ ≤ C' (1 + ‖Dw z‖)`,
`‖f z‖ ≤ C' ‖w z‖` and `‖Df z‖ ≤ C' (‖w z‖ + ‖Dw z‖)`. -/
theorem exists_norm_coefficients_le_of_norm_le_exp {r κ C : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hJ : ContDiffOn ℝ 2
      (fun p : ℝ × F ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ 2 X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (hJ0 : ∀ t w, J' t 0 w = I • w) (hX0 : ∀ t, X' (t, 0) = 0)
    (hv : DifferentiableOn ℝ v (Ioi a ×ˢ univ))
    (hdecay : ∀ s t, a < s → ‖v (s, t)‖ ≤ C * Real.exp (-(κ * s))) :
    ∃ s₀, a < s₀ ∧ ∃ C', ∀ z : ℂ, s₀ ≤ z.re →
      (∀ w', ‖LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap w' - I • w'‖
          ≤ C' * ‖v (z.re, z.im)‖ * ‖w'‖) ∧
      ‖fderiv ℝ (fun z : ℂ ↦
          LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap) z‖ ≤
        C' * (1 + ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖) ∧
      ‖J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))‖ ≤ C' * ‖v (z.re, z.im)‖ ∧
      ‖fderiv ℝ (fun z : ℂ ↦ J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))) z‖ ≤
        C' * (‖v (z.re, z.im)‖ + ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖) := by
  set U : Set (ℝ × F) := univ ×ˢ ball 0 r
  set Ĵ : ℝ × F → F →L[ℝ] F :=
    fun p ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap with hĴ
  set G : ℝ × F → F := fun p ↦ J' p.1 p.2 (X' p) with hGdef
  set G₁ : ℝ × F → F := fun p ↦ fderiv ℝ G p (1, 0) with hG₁def
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  have hG : ContDiffOn ℝ 2 G U :=
    (hJ.clm_apply hX).congr fun p _ ↦ by simp [hĴ, hGdef]
  have hG₁ : ContDiffOn ℝ 1 G₁ U :=
    (hG.fderiv_of_isOpen (m := 1) hU (by norm_num)).clm_apply contDiffOn_const
  have hr' : r / 2 < r := half_lt_self hr
  have hsub : ∀ t, ∀ x ∈ closedBall (0 : F) (r / 2), (t, x) ∈ U :=
    fun t x hx ↦ ⟨mem_univ _, closedBall_subset_ball hr' hx⟩
  have hdiff {E' : Type _} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : WithTop ℕ∞}
      {g : ℝ × F → E'} (hg : ContDiffOn ℝ n g U) (hn : n ≠ 0) (t : ℝ) (x : F)
      (hx : x ∈ closedBall (0 : F) (r / 2)) : DifferentiableAt ℝ g (t, x) :=
    (hg.differentiableOn hn).differentiableAt (hU.mem_nhds (hsub t x hx))
  -- Periodicity in `t`.
  have hĴper : ∀ t x, Ĵ (t + 1, x) = Ĵ (t, x) := fun t x ↦ by simp [hĴ, hJper]
  have hGper : ∀ t x, G (t + 1, x) = G (t, x) := fun t x ↦ by simp [hGdef, hJper, hXper]
  have hG₁per : ∀ t x, G₁ (t + 1, x) = G₁ (t, x) := fun t x ↦ by
    have h : ∀ p, G (p + (1, 0)) = G p + 0 := fun ⟨s, y⟩ ↦ by
      simpa [Prod.mk_add_mk] using hGper s y
    simp only [hG₁def, fderiv_add_fst_of_apply_add_eq_add h]
  -- `G` vanishes along `t ↦ (t, 0)`, hence so does its derivative in `t`.
  have hG0 : ∀ t, G (t, 0) = 0 := fun t ↦ by simp [hGdef, hX0]
  have hG₁0 : ∀ t, G₁ (t, 0) = 0 := fun t ↦ by
    simp [hG₁def, fderiv_apply_mk_one_zero
      (hdiff hG two_ne_zero t 0 (mem_closedBall_self (by positivity))), hG0]
  -- Uniform bounds on the derivatives.
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_norm_fderiv_le_and_norm_sub_apply_zero_le hr' one_ne_zero
      (hJ.of_le (by norm_num)) hĴper
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_norm_fderiv_le_and_norm_sub_apply_zero_le hr' one_ne_zero
      (hG.of_le (by norm_num)) hGper
  obtain ⟨M₃, hM₃0, hM₃⟩ :=
    exists_norm_fderiv_le_and_norm_sub_apply_zero_le hr' one_ne_zero hG₁ hG₁per
  -- Choice of `s₀`: beyond it, `v` stays in `closedBall 0 (r / 2)`.
  have hexp : Tendsto (fun s ↦ C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hexp.eventually (ge_mem_nhds (half_pos hr)))
  refine ⟨max s₁ (a + 1), lt_max_of_lt_right (lt_add_one a), M₁ + M₂ + M₃, fun z hz ↦ ?_⟩
  have ha : a < z.re := (lt_add_one a).trans_le ((le_max_right _ _).trans hz)
  have hx : v (z.re, z.im) ∈ closedBall (0 : F) (r / 2) := mem_closedBall_zero_iff.2
    ((hdecay _ _ ha).trans (hs₁ _ ((le_max_left _ _).trans hz)))
  have hwdef : (fun z : ℂ ↦ v (z.re, z.im)) = v ∘ equivRealProdCLM := funext fun z ↦ by simp
  have hw : DifferentiableAt ℝ (fun z : ℂ ↦ v (z.re, z.im)) z := by
    have hvz : DifferentiableAt ℝ v (equivRealProdCLM z) := by
      simpa using hv.differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (z.re, z.im) ∈ Ioi a ×ˢ univ from ⟨ha, mem_univ _⟩))
    rw [hwdef]
    exact hvz.comp z equivRealProdCLM.differentiableAt
  set x := v (z.re, z.im)
  obtain ⟨hD₁, hlip₁⟩ := hM₁ z.im x hx
  obtain ⟨hD₂, hlip₂⟩ := hM₂ z.im x hx
  have hlip₃ := (hM₃ z.im x hx).2
  rw [hG0, sub_zero] at hlip₂
  rw [hG₁0, sub_zero] at hlip₃
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hdw0 : 0 ≤ ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖ := norm_nonneg _
  refine ⟨fun w' ↦ ?_, ?_, ?_, ?_⟩
  · have h : Ĵ (z.im, x) w' - I • w' = (Ĵ (z.im, x) - Ĵ (z.im, 0)) w' := by
      simp [hĴ, hJ0]
    calc _ = ‖(Ĵ (z.im, x) - Ĵ (z.im, 0)) w'‖ := congrArg norm h
      _ ≤ ‖Ĵ (z.im, x) - Ĵ (z.im, 0)‖ * ‖w'‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₁ + M₂ + M₃) * ‖x‖ * ‖w'‖ := by gcongr; nlinarith
  · have h := norm_fderiv_comp_im_prod_le (g := Ĵ) (hdiff hJ two_ne_zero z.im x hx) hw
    rw [hwdef] at h
    refine h.trans ?_
    gcongr
    linarith
  · calc ‖G (z.im, x)‖ ≤ M₂ * ‖x‖ := hlip₂
      _ ≤ (M₁ + M₂ + M₃) * ‖x‖ := by gcongr; linarith
  · have h := norm_fderiv_comp_im_prod_le_of_norm_fderiv_apply_le (g := G)
      (hdiff hG two_ne_zero z.im x hx) hw hlip₃
    rw [hwdef] at h
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hD₂ hdw0]


/-- **Pointwise bounds on the second derivatives of the coefficients of Floer's equation read on
`ℂ`.** Let `J'` and `X'` be of class `C³` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`, with
`X' (t, 0) = 0`, and let `v` be of class `C²` on `Ioi a ×ˢ univ` with `‖v (s, t)‖ ≤ C e^{-κ s}`,
`κ > 0`. With `w = v ∘ equivRealProdCLM`, `A z = J'(z.im, w z)` and
`f z = J'(z.im, w z) X'(z.im, w z)`, there are `s₀ > a` and `C'` such that at every `z` with
`s₀ ≤ z.re`: `‖D²A z‖ ≤ C' (1 + ‖Dw z‖² + ‖D²w z‖)` and
`‖D²f z‖ ≤ C' (‖w z‖ + ‖Dw z‖ + ‖Dw z‖² + ‖D²w z‖)`. -/
theorem exists_norm_fderiv_fderiv_coefficients_le_of_norm_le_exp {r κ C : ℝ} (hr : 0 < r)
    (hκ : 0 < κ)
    (hJ : ContDiffOn ℝ 3
      (fun p : ℝ × F ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ 3 X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (hX0 : ∀ t, X' (t, 0) = 0) (hv : ContDiffOn ℝ 2 v (Ioi a ×ˢ univ))
    (hdecay : ∀ s t, a < s → ‖v (s, t)‖ ≤ C * Real.exp (-(κ * s))) :
    ∃ s₀, a < s₀ ∧ ∃ C', ∀ z : ℂ, s₀ ≤ z.re →
      ‖fderiv ℝ (fderiv ℝ fun z : ℂ ↦
          LinearMap.toContinuousLinearMap (J' z.im (v (z.re, z.im))).toLinearMap) z‖ ≤
        C' * (1 + ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖ ^ 2 +
          ‖fderiv ℝ (fderiv ℝ (v ∘ equivRealProdCLM)) z‖) ∧
      ‖fderiv ℝ (fderiv ℝ fun z : ℂ ↦ J' z.im (v (z.re, z.im)) (X' (z.im, v (z.re, z.im)))) z‖ ≤
        C' * (‖v (z.re, z.im)‖ + ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖ +
          ‖fderiv ℝ (v ∘ equivRealProdCLM) z‖ ^ 2 +
          ‖fderiv ℝ (fderiv ℝ (v ∘ equivRealProdCLM)) z‖) := by
  set U : Set (ℝ × F) := univ ×ˢ ball 0 r
  set Ĵ : ℝ × F → F →L[ℝ] F :=
    fun p ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap with hĴ
  set G : ℝ × F → F := fun p ↦ J' p.1 p.2 (X' p) with hGdef
  set G₂ : ℝ × F → F := fun p ↦ fderiv ℝ (fderiv ℝ G) p (1, 0) (1, 0) with hG₂def
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  have hG : ContDiffOn ℝ 3 G U :=
    (hJ.clm_apply hX).congr fun p _ ↦ by simp [hĴ, hGdef]
  have hG₂ : ContDiffOn ℝ 1 G₂ U :=
    (((hG.fderiv_of_isOpen (m := 2) hU (by norm_num)).fderiv_of_isOpen (m := 1) hU
      (by norm_num)).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hr' : r / 2 < r := half_lt_self hr
  have hsub : ∀ t, ∀ x ∈ closedBall (0 : F) (r / 2), (t, x) ∈ U :=
    fun t x hx ↦ ⟨mem_univ _, closedBall_subset_ball hr' hx⟩
  have hper' {g : ℝ × F → F} (hg : ∀ t x, g (t + 1, x) = g (t, x)) (t : ℝ) (x : F) :
      fderiv ℝ g (t + 1, x) = fderiv ℝ g (t, x) :=
    fderiv_add_fst_of_apply_add_eq_add (d := 0) (fun ⟨s, y⟩ ↦ by
      simpa [Prod.mk_add_mk] using hg s y) t x
  have hĴper : ∀ t x, Ĵ (t + 1, x) = Ĵ (t, x) := fun t x ↦ by simp [hĴ, hJper]
  have hGper : ∀ t x, G (t + 1, x) = G (t, x) := fun t x ↦ by simp [hGdef, hJper, hXper]
  have hG₂per : ∀ t x, G₂ (t + 1, x) = G₂ (t, x) := fun t x ↦ by
    simp only [hG₂def]
    rw [fderiv_add_fst_of_apply_add_eq_add (d := 0) (fun ⟨s, y⟩ ↦ by
      simpa [Prod.mk_add_mk] using hper' hGper s y) t x]
  -- `G` vanishes along `t ↦ (t, 0)`, hence so does its second derivative in `t`.
  have hG₂0 : ∀ t, G₂ (t, 0) = 0 := fun t ↦ by
    have h0 : ∀ s, ((s, 0) : ℝ × F) ∈ U := fun s ↦ hsub s 0 (mem_closedBall_self (by positivity))
    exact fderiv_fderiv_apply_one_zero_one_zero_eq_zero_of_forall_apply_mk_eq_zero
      (fun s ↦ (hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (h0 s)))
      (((hG.fderiv_of_isOpen (m := 1) hU (by norm_num)).differentiableOn
        (by norm_num)).differentiableAt (hU.mem_nhds (h0 t)))
      (fun s ↦ by simp [hGdef, hX0])
  -- Uniform bounds on the derivatives.
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_fderiv_le_and_norm_fderiv_fderiv_le hr' one_ne_zero
    (hJ.of_le (by norm_num)) hĴper
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_norm_fderiv_le_and_norm_fderiv_fderiv_le hr' one_ne_zero
    (hG.of_le (by norm_num)) hGper
  obtain ⟨M₃, hM₃0, hM₃⟩ :=
    exists_norm_fderiv_le_and_norm_sub_apply_zero_le hr' one_ne_zero hG₂ hG₂per
  -- Choice of `s₀`: beyond it, `v` stays in `closedBall 0 (r / 2)`.
  have hexp : Tendsto (fun s ↦ C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hexp.eventually (ge_mem_nhds (half_pos hr)))
  refine ⟨max s₁ (a + 1), lt_max_of_lt_right (lt_add_one a), 2 * (M₁ + M₂ + M₃),
    fun z hz ↦ ?_⟩
  have ha : a < z.re := (lt_add_one a).trans_le ((le_max_right _ _).trans hz)
  have hx : v (z.re, z.im) ∈ closedBall (0 : F) (r / 2) := mem_closedBall_zero_iff.2
    ((hdecay _ _ ha).trans (hs₁ _ ((le_max_left _ _).trans hz)))
  have hwdef : (fun z : ℂ ↦ v (z.re, z.im)) = v ∘ equivRealProdCLM := funext fun z ↦ by simp
  have hw : ContDiffAt ℝ 2 (fun z : ℂ ↦ v (z.re, z.im)) z := by
    have hvz : ContDiffAt ℝ 2 v (equivRealProdCLM z) := by
      simpa using hv.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (z.re, z.im) ∈ Ioi a ×ˢ univ from ⟨ha, mem_univ _⟩))
    rw [hwdef]
    exact hvz.comp z equivRealProdCLM.contDiff.contDiffAt
  set x := v (z.re, z.im)
  have hcd {E' : Type _} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {g : ℝ × F → E'}
      (hg : ContDiffOn ℝ 3 g U) : ContDiffAt ℝ 2 g (z.im, x) :=
    (hg.contDiffAt (hU.mem_nhds (hsub z.im x hx))).of_le (by norm_num)
  obtain ⟨hD₁, hDD₁⟩ := hM₁ z.im x hx
  obtain ⟨hD₂, hDD₂⟩ := hM₂ z.im x hx
  have hlip₃ := (hM₃ z.im x hx).2
  rw [hG₂0, sub_zero] at hlip₃
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  set w := v ∘ equivRealProdCLM
  have hd0 := norm_nonneg (fderiv ℝ w z)
  have hdd0 := norm_nonneg (fderiv ℝ (fderiv ℝ w) z)
  constructor
  · have h := Complex.norm_fderiv_fderiv_comp_im_prod_le (g := Ĵ) (hcd hJ) hw
    rw [hwdef] at h
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hDD₁ (sq_nonneg (1 + ‖fderiv ℝ w z‖)),
      mul_le_mul_of_nonneg_right hD₁ hdd0, sq_nonneg (1 - ‖fderiv ℝ w z‖)]
  · have h := Complex.norm_fderiv_fderiv_comp_im_prod_le_of_norm_fderiv_fderiv_apply_le
      (g := G) (hcd hG) hw hlip₃
    rw [hwdef] at h
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hDD₂
        (by positivity : 0 ≤ 2 * ‖fderiv ℝ w z‖ + ‖fderiv ℝ w z‖ ^ 2),
      mul_le_mul_of_nonneg_right hD₂ hdd0]

end Floer

end SymplecticGeometry

end
