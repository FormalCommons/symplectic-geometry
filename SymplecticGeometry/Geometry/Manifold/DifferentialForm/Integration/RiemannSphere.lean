/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Integrating functions against the Fubini–Study form

On the Riemann sphere `OnePoint ℂ` with its complex orientation
(`SymplecticGeometry.complexCurveOrientation ℂ (OnePoint ℂ)`), the integral of `f ω_FS` for a
continuous function `f` is the planar integral of `f` against the Fubini–Study density
`ρ(z) = 1 / (π (1 + |z|²)²)` in the affine coordinate:

`∫ f ω_FS = ∫_ℂ f(z) ρ(z) dz`

(`OnePoint.integralTopForm_smul_fubiniStudyForm`). The case `f = 1` is Tau Ceti's
`OnePoint.integralTopForm_fubiniStudyForm`, and the proof follows its proof: the sphere is compact,
so `f ω_FS` is an integrable top form; Tau Ceti's `OnePoint.integralTopForm_eq_integral_apply_coe`
turns its integral into a planar one; and on the tangent vectors `(1, i)` the form `ω_FS` is `ρ`.

The same value on `(1, i)` shows that `ω_FS` is positive for the complex orientation
(`OnePoint.isPositive_fubiniStudyForm`).

## Main results

* `OnePoint.integralTopForm_smul_fubiniStudyForm`: the integral of `f ω_FS` over the sphere is
  the planar integral of `f ρ`.
* `OnePoint.isPositive_fubiniStudyForm`: the Fubini–Study form is positive for the complex
  orientation.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 16 (integration of top forms over parametrizations).
-/

public section

noncomputable section

open TauCeti SymplecticGeometry
open scoped Manifold TauCeti.ComplexManifold

namespace OnePoint

/-- **Integrating against the Fubini–Study form in the affine coordinate.** Over the Riemann sphere
with its complex orientation, the integral of `f ω_FS` for a continuous function `f` is the planar
integral of `f` times the Fubini–Study density `ρ(z) = 1 / (π (1 + |z|²)²)`. -/
theorem integralTopForm_smul_fubiniStudyForm {f : OnePoint ℂ → ℝ} (hf : Continuous f) :
    integralTopForm (complexCurveOrientation ℂ (OnePoint ℂ))
      (fun x ↦ f x • fubiniStudyForm.val x) = ∫ z : ℂ, f z * fubiniStudyDensity z := by
  have hc : IsCompact (_root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) fubiniStudyForm.val) :=
    (isClosed_tsupport _).isCompact
  have hφ := (fubiniStudyForm.isSmoothForm.integrableTopForm hc Complex.basisOneI).fun_smul hf
  rw [complexCurveOrientation_def, integralTopForm_eq_integral_apply_coe hφ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  -- On the tangent vectors `(1, i)` the form is the Fubini–Study density.
  have h := (SmoothBundleForm.eval₂_apply fubiniStudyForm (z : OnePoint ℂ) (1 : ℂ)
    Complex.I).symm.trans (eval₂_fubiniStudyForm_coe z 1 Complex.I)
  simp only [map_one, one_mul, Complex.I_im, mul_one] at h
  beta_reduce
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, h]

/-- **The Fubini–Study form is positive for the complex orientation** of the Riemann sphere: on
the tangent vectors `(1, i)` at any point it is the Fubini–Study density read in the chart at
that point, which is positive. -/
theorem isPositive_fubiniStudyForm :
    (complexCurveOrientation ℂ (OnePoint ℂ)).IsPositive fubiniStudyForm.val := by
  refine Manifold.Orientation.isPositive_iff.2 fun x ↦
    isPositiveAt_complexCurveOrientation_of_apply_pos (Module.finrank_self ℂ) one_ne_zero ?_
  have h := (SmoothBundleForm.eval₂_apply fubiniStudyForm x (1 : ℂ) Complex.I).symm.trans
    (eval₂_fubiniStudyForm x 1 Complex.I)
  simp only [map_one, one_mul, Complex.I_im, mul_one, smul_eq_mul] at h ⊢
  rw [h]
  exact fubiniStudyDensity_pos _

end OnePoint

end
