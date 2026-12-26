/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.Basic
public import TauCeti.Analysis.Sobolev.Cylinder.Periodization
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import SymplecticGeometry.Analysis.Sobolev.Strip.Jet

/-!
# `C¹` weak annihilators solve the reflected adjoint equation

Let `F` be a finite-dimensional complex inner product space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
a continuous coefficient field on jets with principal part `b + i c`, so that its operator is
`D = ∂ₛ + i ∂ₜ + B` with `B z = a z ∘ inl`. If a `C¹` map `η : ℝ × ℝ → F` annihilates `D ξ` for
the pairing `∫ Re ⟪·, ·⟫` over the plane, for every compactly supported smooth `ξ`, then `η` is
a classical solution of the formal adjoint equation `-∂ₛ η + i ∂ₜ η + Bᵀ η = 0`, with `ᵀ` the
adjoint `ContinuousLinearMap.realAdjoint` for `Re ⟪·, ·⟫`. After the reflection
`ρ (s, t) = (-s, t)` this says that `η ∘ ρ` solves the equation of the reflected adjoint field
`SymplecticGeometry.Floer.reflectedAdjointCoeff a`.

## Main results

* `SymplecticGeometry.Floer.neg_fderiv_add_I_smul_fderiv_add_realAdjoint_eq_zero`: the formal
  adjoint equation `-∂ₛ η + i ∂ₜ η + Bᵀ η = 0` holds at every point.
* `SymplecticGeometry.Floer.reflectedAdjointCoeff_jet_comp_neg_fst_eq_zero`: the reflected form,
  `a† z (jet (η ∘ ρ) z) = 0` for every `z`.
* `SymplecticGeometry.Floer.reflectedAdjointCoeff_jet_comp_neg_fst_eq_zero_of_forall_testSection`:
  the same for `a` and `η` of period one in `t`, when `η` annihilates `D ξ` over the strip for
  every test section `ξ` of the cylinder.

## Proof

Testing with `ξ = g • w`, for a smooth compactly supported function `g` and a vector `w`, and
integrating by parts with Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` shows
that `∫ g Re ⟪w, D* η⟫ = 0`, with `D* η = -∂ₛ η + i ∂ₜ η + Bᵀ η` continuous; here multiplication
by `i` is skew for `Re ⟪·, ·⟫`. Mathlib's `ae_eq_zero_of_integral_contDiff_smul_eq_zero` and
continuity then give `Re ⟪w, D* η⟫ = 0` everywhere, and `w = D* η` gives the equation. The
periodic version reduces to the plane with Tau Ceti's
`TauCeti.CylinderSobolev.integral_inner_jet_eq_zero_of_forall_testSection`.

The argument is the standard passage from weak to classical solutions and follows no particular
published source; the formal adjoint is that of Appendix C.1 of McDuff–Salamon, which
`SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.Basic` cites.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix C.1][McDuffSalamon2012]
-/

public section

open Complex MeasureTheory TauCeti TauCeti.StripSobolev
open scoped ContDiff
open ContinuousLinearMap (inl realAdjoint re_inner_apply_realAdjoint)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

namespace SymplecticGeometry.Floer

variable {a : ℝ × ℝ → F × F × F →L[ℝ] F} {η : ℝ × ℝ → F}

/-- Integrating the derivative of `g f` along `v` gives zero, for `f` of class `C¹` and `g`
smooth with compact support. -/
private theorem integral_fderiv_mul_add_mul_fderiv_eq_zero {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (v : ℝ × ℝ) :
    ∫ x, (fderiv ℝ g x v * f x + g x * fderiv ℝ f x v) = 0 := by
  have hf' : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : Continuous fun x ↦ fderiv ℝ g x v :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgc' : HasCompactSupport fun x ↦ fderiv ℝ g x v := hgc.fderiv_apply (𝕜 := ℝ) v
  have h1 : Integrable fun x ↦ fderiv ℝ g x v * f x :=
    (hg'.mul hf.continuous).integrable_of_hasCompactSupport hgc'.mul_right
  have h2 : Integrable fun x ↦ g x * fderiv ℝ f x v :=
    (hg.continuous.mul hf').integrable_of_hasCompactSupport hgc.mul_right
  -- Lebesgue measure on `ℝ × ℝ` is the product measure, whose Haar instance is not found.
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := g)
    (v := v) ((hf'.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    ((hf.continuous.mul hg').integrable_of_hasCompactSupport hgc'.mul_left)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    (fun x _ ↦ hf.differentiable one_ne_zero x) (fun x _ ↦ hg.differentiable (by simp) x)
  rw [integral_add h1 h2]
  simp only [mul_comm (f _), mul_comm (fderiv ℝ f _ v)] at h
  rw [h, neg_add_cancel]

omit [FiniteDimensional ℂ F] in
/-- The pairing of a coefficient field with principal part `b + i c`, applied to the jet of
`g • w`, written out: the jet is `(g w, ∂ₛ g w, ∂ₜ g w)`. -/
private theorem re_inner_apply_jet_smul_const (hab : ∀ z b c, a z (0, b, c) = b + I • c)
    {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (w x : F) (z : ℝ × ℝ) :
    (inner ℂ x (a z (jet (fun y ↦ g y • w) z))).re =
      fderiv ℝ g z (1, 0) * (inner ℂ w x).re + fderiv ℝ g z (0, 1) * (inner ℂ (I • w) x).re +
        g z * (inner ℂ x (a z (w, 0, 0))).re := by
  have hjet : jet (fun y ↦ g y • w) z =
      g z • (w, 0, 0) + (0, fderiv ℝ g z (1, 0) • w, fderiv ℝ g z (0, 1) • w) := by
    simp [jet_apply, fderiv_smul_const (hg z)]
  rw [hjet, map_add, map_smul, hab]
  simp only [inner_add_right, inner_smul_right, ← Complex.coe_smul]
  rw [inner_smul_left, ← inner_conj_symm x w]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, conj_re, conj_im, I_re, I_im, mul_im]
  ring

/-- The left side `-∂ₛ η + i ∂ₜ η + Bᵀ η` of the formal adjoint equation is continuous. -/
private theorem continuous_neg_fderiv_add_I_smul_fderiv_add_realAdjoint (ha : Continuous a)
    (hη : ContDiff ℝ 1 η) :
    Continuous fun z ↦ -fderiv ℝ η z (1, 0) + I • fderiv ℝ η z (0, 1) +
      realAdjoint ((a z).comp (inl ℝ F (F × F))) (η z) := by
  have hη' := hη.continuous_fderiv one_ne_zero
  exact ((hη'.clm_apply continuous_const).neg.add
    ((hη'.clm_apply continuous_const).const_smul I)).add
    ((ContinuousLinearMap.realAdjoint (E := F) (G := F)).continuous.comp
      (ha.clm_comp continuous_const) |>.clm_apply hη.continuous)

/-- Integrated against `g`, the pairing of `w` with `-∂ₛ η + i ∂ₜ η + Bᵀ η` is the pairing of
`η` with `a` applied to the jet of `g • w`. -/
private theorem integral_mul_re_inner_eq_integral_re_inner_apply_jet
    (hab : ∀ z b c, a z (0, b, c) = b + I • c) (ha : Continuous a) (hη : ContDiff ℝ 1 η)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (w : F) :
    ∫ z, g z * (inner ℂ w (-fderiv ℝ η z (1, 0) + I • fderiv ℝ η z (0, 1) +
      realAdjoint ((a z).comp (inl ℝ F (F × F))) (η z))).re =
    ∫ z, (inner ℂ (η z) (a z (jet (fun y ↦ g y • w) z))).re := by
  set f : F → ℝ × ℝ → ℝ := fun v z ↦ (inner ℂ v (η z)).re with hf_def
  have hfL (v : F) : f v = reCLM.comp ((innerSL ℂ v).restrictScalars ℝ) ∘ η := by
    ext z
    simp [hf_def]
  have hf (v : F) : ContDiff ℝ 1 (f v) := by
    rw [hfL]
    exact (ContinuousLinearMap.contDiff _).comp hη
  have hfd (v : F) (z u : ℝ × ℝ) :
      fderiv ℝ (f v) z u = (inner ℂ v (fderiv ℝ η z u)).re := by
    rw [hfL, ((ContinuousLinearMap.hasFDerivAt _).comp z
      ((hη.differentiable one_ne_zero) z).hasFDerivAt).fderiv]
    simp
  have hpt (z : ℝ × ℝ) : (inner ℂ (η z) (a z (jet (fun y ↦ g y • w) z))).re =
      (fderiv ℝ g z (1, 0) * f w z + g z * fderiv ℝ (f w) z (1, 0)) +
      (fderiv ℝ g z (0, 1) * f (I • w) z + g z * fderiv ℝ (f (I • w)) z (0, 1)) +
      g z * (inner ℂ w (-fderiv ℝ η z (1, 0) + I • fderiv ℝ η z (0, 1) +
        realAdjoint ((a z).comp (inl ℝ F (F × F))) (η z))).re := by
    rw [re_inner_apply_jet_smul_const hab (hg.differentiable (by simp)) w (η z) z, hfd, hfd]
    simp only [hf_def, inner_add_right, inner_neg_right, re_inner_apply_realAdjoint,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, inner_smul_left,
      inner_smul_right, add_re, neg_re, mul_re, conj_re, conj_im, I_re, I_im, Prod.mk_zero_zero]
    rw [← inner_conj_symm (a z (w, 0)) (η z), conj_re]
    ring
  have hcont (v : F) (u : ℝ × ℝ) : Continuous fun z ↦ fderiv ℝ (f v) z u :=
    ((hf v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpiece (v : F) (u : ℝ × ℝ) :
      Integrable fun z ↦ fderiv ℝ g z u * f v z + g z * fderiv ℝ (f v) z u :=
    ((((hg.continuous_fderiv (by simp)).clm_apply continuous_const).mul (hf v).continuous).add
      (hg.continuous.mul (hcont v u))).integrable_of_hasCompactSupport
      ((hgc.fderiv_apply (𝕜 := ℝ) u).mul_right.add hgc.mul_right)
  have hD : Continuous fun z ↦ (inner ℂ w (-fderiv ℝ η z (1, 0) + I • fderiv ℝ η z (0, 1) +
      realAdjoint ((a z).comp (inl ℝ F (F × F))) (η z))).re :=
    continuous_re.comp (continuous_const.inner
      (continuous_neg_fderiv_add_I_smul_fderiv_add_realAdjoint ha hη))
  have h3 : Integrable fun z ↦ g z * (inner ℂ w (-fderiv ℝ η z (1, 0) +
      I • fderiv ℝ η z (0, 1) + realAdjoint ((a z).comp (inl ℝ F (F × F))) (η z))).re :=
    (hg.continuous.mul hD).integrable_of_hasCompactSupport hgc.mul_right
  have h12 : Integrable fun z ↦
      (fderiv ℝ g z (1, 0) * f w z + g z * fderiv ℝ (f w) z (1, 0)) +
      (fderiv ℝ g z (0, 1) * f (I • w) z + g z * fderiv ℝ (f (I • w)) z (0, 1)) :=
    (hpiece w (1, 0)).add (hpiece (I • w) (0, 1))
  simp_rw [hpt]
  rw [integral_add h12 h3,
    integral_add (hpiece w (1, 0)) (hpiece (I • w) (0, 1)),
    integral_fderiv_mul_add_mul_fderiv_eq_zero (hf w) hg hgc,
    integral_fderiv_mul_add_mul_fderiv_eq_zero (hf (I • w)) hg hgc, zero_add, zero_add]

/-- **`C¹` weak annihilators solve the formal adjoint equation.** Let `a` be a continuous
coefficient field on jets with principal part `b + i c`, so that its operator is
`∂ₛ + i ∂ₜ + B` with `B z = a z ∘ inl`, and let `η` be a `C¹` map with
`∫ Re ⟪η, a (jet ξ)⟫ = 0` over the plane for every smooth compactly supported `ξ`. Then
`-∂ₛ η + i ∂ₜ η + Bᵀ η = 0` at every point, where `ᵀ` is the adjoint for `Re ⟪·, ·⟫`. -/
theorem neg_fderiv_add_I_smul_fderiv_add_realAdjoint_eq_zero
    (hab : ∀ z b c, a z (0, b, c) = b + I • c) (ha : Continuous a) (hη : ContDiff ℝ 1 η)
    (h : ∀ ξ : ℝ × ℝ → F, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ z, (inner ℂ (η z) (a z (jet ξ z))).re = 0) (z : ℝ × ℝ) :
    -fderiv ℝ η z (1, 0) + I • fderiv ℝ η z (0, 1) +
      realAdjoint ((a z).comp (inl ℝ F (F × F))) (η z) = 0 := by
  set D : ℝ × ℝ → F := fun z ↦ -fderiv ℝ η z (1, 0) + I • fderiv ℝ η z (0, 1) +
    realAdjoint ((a z).comp (inl ℝ F (F × F))) (η z) with hD
  have hDc : Continuous D := continuous_neg_fderiv_add_I_smul_fderiv_add_realAdjoint ha hη
  have hw (w : F) : (fun z ↦ (inner ℂ w (D z)).re) = 0 := by
    have hc : Continuous fun z ↦ (inner ℂ w (D z)).re :=
      continuous_re.comp (continuous_const.inner hDc)
    refine (hc.ae_eq_iff_eq volume continuous_const).1 ?_
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable fun g hg hgc ↦ ?_
    simp only [smul_eq_mul, hD]
    rw [integral_mul_re_inner_eq_integral_re_inner_apply_jet hab ha hη hg hgc]
    exact h _ (hg.smul contDiff_const) (hgc.smul_right)
  have h0 := congrFun (hw (D z)) z
  simp only [Pi.zero_apply] at h0
  have h1 : ‖D z‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
    exact h0
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

/-- **`C¹` weak annihilators solve the reflected adjoint equation.** Let `a` be a continuous
coefficient field on jets with principal part `b + i c`, and let `η` be a `C¹` map with
`∫ Re ⟪η, a (jet ξ)⟫ = 0` over the plane for every smooth compactly supported `ξ`. Then `η ∘ ρ`,
for `ρ (s, t) = (-s, t)`, solves the equation of the reflected adjoint field `a†` of `a`:
`a† z (jet (η ∘ ρ) z) = 0` for every `z`. -/
theorem reflectedAdjointCoeff_jet_comp_neg_fst_eq_zero
    (hab : ∀ z b c, a z (0, b, c) = b + I • c) (ha : Continuous a) (hη : ContDiff ℝ 1 η)
    (h : ∀ ξ : ℝ × ℝ → F, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ z, (inner ℂ (η z) (a z (jet ξ z))).re = 0) (z : ℝ × ℝ) :
    reflectedAdjointCoeff a z (jet (fun w ↦ η (-w.1, w.2)) z) = 0 := by
  rw [reflectedAdjointCoeff_apply, jet_comp_neg_fst]
  exact neg_fderiv_add_I_smul_fderiv_add_realAdjoint_eq_zero hab ha hη h (-z.1, z.2)

/-- **`C¹` weak annihilators on the cylinder solve the reflected adjoint equation.** Let `a` be a
continuous coefficient field on jets with principal part `b + i c` and of period one in `t`, and
let `η` be a `C¹` map of period one in `t` with `∫ Re ⟪η, a (jet ξ)⟫ = 0` over the strip
`ℝ × [0, 1]` for every test section `ξ` of the cylinder. Then `η ∘ ρ`, for `ρ (s, t) = (-s, t)`,
solves the equation of the reflected adjoint field `a†` of `a`: `a† z (jet (η ∘ ρ) z) = 0` for
every `z`. -/
theorem reflectedAdjointCoeff_jet_comp_neg_fst_eq_zero_of_forall_testSection
    (hab : ∀ z b c, a z (0, b, c) = b + I • c) (ha : Continuous a)
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) (hη : ContDiff ℝ 1 η)
    (hηper : ∀ s t, η (s, t + 1) = η (s, t))
    (h : ∀ ξ ∈ CylinderSobolev.testSection F,
      ∫ z, (inner ℂ (η z) (a z (jet ξ z))).re ∂stripMeasure = 0) (z : ℝ × ℝ) :
    reflectedAdjointCoeff a z (jet (fun w ↦ η (-w.1, w.2)) z) = 0 := by
  let : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  refine reflectedAdjointCoeff_jet_comp_neg_fst_eq_zero hab ha hη (fun ξ hξ hξc ↦ ?_) z
  have h' := CylinderSobolev.integral_inner_jet_eq_zero_of_forall_testSection ha hper
    hη.continuous.locallyIntegrable hηper
    (fun ξ hξ' ↦ by simpa only [real_inner_eq_re_inner, RCLike.re_to_complex] using h ξ hξ')
    (hξ.of_le (by simp)) hξc
  simpa only [real_inner_eq_re_inner, RCLike.re_to_complex] using h'

end SymplecticGeometry.Floer

end
