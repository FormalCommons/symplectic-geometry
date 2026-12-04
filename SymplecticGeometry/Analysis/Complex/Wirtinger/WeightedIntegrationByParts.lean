/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.IntegrationByParts
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted integration by parts for `(0,1)`-forms

TODO
-/

public section

open Complex ComplexConjugate MeasureTheory

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

section Commutator

/-- The Wirtinger derivative of `exp ∘ g`. -/
private theorem wirtingerDeriv_cexp_apply {g : V → ℂ} {z : V} (hg : DifferentiableAt ℝ g z)
    (v : V) :
    wirtingerDeriv (fun y ↦ cexp (g y)) z v = cexp (g z) * wirtingerDeriv g z v := by
  simp only [wirtingerDeriv_apply, hg.hasFDerivAt.cexp.fderiv,
    smul_apply, smul_eq_mul]
  ring

/-- **The commutator of `∂̄` with the weighted derivative.** Write
`δᵥ w = ∂ᵥ w - (∂ᵥ φ) w` for the derivative along `v` twisted by a real weight `φ`, so that
`δᵥ w = e^{φ} ∂ᵥ (e^{-φ} w)`. For `w` and `φ` of class `C²` at `z`,
`δᵥ (∂̄ₑ w) - ∂̄ₑ (δᵥ w) = (∂ᵥ ∂̄ₑ φ) w`, and the mixed second derivative `∂ᵥ ∂̄ₑ φ` is the Levi
form `leviForm φ z e v`. -/
theorem wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_weighted {w : V → ℂ}
    {φ : V → ℝ} {z : V} (hw : ContDiffAt ℝ 2 w z) (hφ : ContDiffAt ℝ 2 φ z) (e v : V) :
    (wirtingerDeriv (fun y ↦ conjWirtingerDeriv w y e) z v -
        wirtingerDeriv (fun y ↦ (φ y : ℂ)) z v * conjWirtingerDeriv w z e) -
      conjWirtingerDeriv
        (fun y ↦ wirtingerDeriv w y v - wirtingerDeriv (fun y ↦ (φ y : ℂ)) y v * w y) z e =
      leviForm φ z e v * w z := by
  have hφc : ContDiffAt ℝ 2 (fun y ↦ (φ y : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hφ
  have hdw : DifferentiableAt ℝ (fun y ↦ wirtingerDeriv w y v) z :=
    (hw.wirtingerDeriv_apply (m := 1) (by norm_num) v).differentiableAt one_ne_zero
  have hdφ : DifferentiableAt ℝ (fun y ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) y v) z :=
    (hφc.wirtingerDeriv_apply (m := 1) (by norm_num) v).differentiableAt one_ne_zero
  have hw1 : DifferentiableAt ℝ w z := hw.differentiableAt (by norm_num)
  rw [conjWirtingerDeriv_fun_sub (g₂ := fun y ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) y v * w y)
    hdw (hdφ.mul hw1), sub_apply]
  have hm := conjWirtingerDeriv_smul_apply hdφ hw1 e
  simp only [smul_eq_mul] at hm
  rw [hm, conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hφ, wirtingerDeriv_conjWirtingerDeriv_comm hw]
  ring

end Commutator

section IntegrationByParts

variable [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  [μ.IsAddHaarMeasure]

/-- **Integration by parts for the Wirtinger derivative against a conjugate.** For `C¹`
functions `g` and `w`, one of them compactly supported, `∫ ∂ₑg * conj w = -∫ g * conj (∂̄ₑw)`. -/
theorem integral_wirtingerDeriv_apply_mul_conj_eq_neg {g w : V → ℂ} (hg : ContDiff ℝ 1 g)
    (hw : ContDiff ℝ 1 w) (h : HasCompactSupport g ∨ HasCompactSupport w) (e : V) :
    ∫ z, wirtingerDeriv g z e * conj (w z) ∂μ =
      -∫ z, g z * conj (conjWirtingerDeriv w z e) ∂μ := by
  have hcg : ContDiff ℝ 1 (fun y ↦ conj (g y)) := conjCLE.contDiff.comp hg
  have key : ∫ z, w z * conjWirtingerDeriv (fun y ↦ conj (g y)) z e ∂μ =
      -∫ z, conj (g z) * conjWirtingerDeriv w z e ∂μ := by
    rcases h with hgc | hwc
    · exact integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul
        (fun x _ ↦ hw.contDiffAt) hcg (hgc.comp_left (map_zero _)) e
    · rw [integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul
        (fun x _ ↦ hcg.contDiffAt) hw hwc e, neg_neg]
  calc ∫ z, wirtingerDeriv g z e * conj (w z) ∂μ
      = ∫ z, conj (w z * conjWirtingerDeriv (fun y ↦ conj (g y)) z e) ∂μ := by
        congr 1; ext z; simp [conjWirtingerDeriv_conj_comp_apply, mul_comm]
    _ = -∫ z, g z * conj (conjWirtingerDeriv w z e) ∂μ := by
        rw [integral_conj, key, map_neg, ← integral_conj]; simp

/-- **Weighted integration by parts.** For a real `C¹` weight `φ` and `C¹` functions `u`, `w`,
one of them compactly supported, the twisted derivative `δₑu = ∂ₑu - (∂ₑφ) u` is minus the
formal adjoint of `∂̄ₑ` in `L²(e^{-φ} μ)`:
`∫ δₑu * conj w * e^{-φ} = -∫ u * conj (∂̄ₑw) * e^{-φ}`. -/
theorem integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg {u w : V → ℂ} {φ : V → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (h : HasCompactSupport u ∨ HasCompactSupport w) (e : V) :
    ∫ z, (wirtingerDeriv u z e - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z e * u z) * conj (w z) *
        (Real.exp (-φ z) : ℂ) ∂μ =
      -∫ z, u z * conj (conjWirtingerDeriv w z e) * (Real.exp (-φ z) : ℂ) ∂μ := by
  have hφc : ContDiff ℝ 1 (fun y ↦ -(φ y : ℂ)) := (ofRealCLM.contDiff.comp hφ).neg
  have hE : ContDiff ℝ 1 (fun y ↦ cexp (-(φ y : ℂ))) := hφc.cexp
  have hg : ContDiff ℝ 1 (fun y ↦ cexp (-(φ y : ℂ)) * u y) := hE.mul hu
  have h' : HasCompactSupport (fun y ↦ cexp (-(φ y : ℂ)) * u y) ∨ HasCompactSupport w :=
    h.imp_left fun hu ↦ hu.mul_left
  have hneg : ∀ z, wirtingerDeriv (fun y ↦ -(φ y : ℂ)) z e =
      -wirtingerDeriv (fun y ↦ (φ y : ℂ)) z e := fun z ↦ by
    simp only [wirtingerDeriv_apply, fderiv_fun_neg, neg_apply]; ring
  have h₁ : (fun z ↦ (wirtingerDeriv u z e - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z e * u z) *
      conj (w z) * (Real.exp (-φ z) : ℂ)) =
      fun z ↦ wirtingerDeriv (fun y ↦ cexp (-(φ y : ℂ)) * u y) z e * conj (w z) := by
    ext z
    have hd := wirtingerDeriv_smul_apply (V := V) (W := ℂ)
      (hE.differentiable one_ne_zero z) (hu.differentiable one_ne_zero z) e
    simp only [smul_eq_mul] at hd
    rw [hd, wirtingerDeriv_cexp_apply (hφc.differentiable one_ne_zero z), hneg, ofReal_exp,
      ofReal_neg]
    ring
  have h₂ : (fun z ↦ u z * conj (conjWirtingerDeriv w z e) * (Real.exp (-φ z) : ℂ)) =
      fun z ↦ cexp (-(φ z : ℂ)) * u z * conj (conjWirtingerDeriv w z e) := by
    ext z; rw [ofReal_exp, ofReal_neg]; ring
  rw [h₁, h₂]
  exact integral_wirtingerDeriv_apply_mul_conj_eq_neg hg hw h' e

end IntegrationByParts

end TauCeti

end
