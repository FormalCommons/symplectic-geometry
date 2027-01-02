/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
public import TauCeti.LinearAlgebra.Complex.LeviForm

/-!
# The complex-bilinear part of a real bilinear form

For a continuous real bilinear form `B` on a complex normed space `V`,
`ContinuousLinearMap.complexBilinearPart B` is its complex-bilinear part
`(B v w - B (I • v) (I • w) - I * (B (I • v) w + B v (I • w))) / 4`, the `(2, 0)` part of `B`. It
is obtained by taking Tau Ceti's complex-linear part `ContinuousLinearMap.complexLinearPart` of
`B`, read with complex values, first in the second variable and then in the first.

On the diagonal, the real part of the complex-bilinear part and the real part of Tau Ceti's Levi
form `LinearMap.BilinForm.leviForm` of `B` add up to `B v v / 2`
(`ContinuousLinearMap.re_complexBilinearPart_apply_self_add_re_leviForm_apply_self`): the real
quadratic form `v ↦ B v v / 2` splits into the real part of a complex quadratic form and a
Hermitian one. For `B` the second derivative of a function at a point, this is the splitting of
its second-order Taylor term into a pluriharmonic part and the Levi form.
-/

public section

open Complex

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The **complex-bilinear part** of a continuous real bilinear form `B` on a complex normed
space: the complex bilinear form
`(B v w - B (I • v) (I • w) - I * (B (I • v) w + B v (I • w))) / 4`
(`ContinuousLinearMap.complexBilinearPart_apply`). -/
noncomputable def complexBilinearPart (B : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℂ] V →L[ℂ] ℂ :=
  (complexLinearPartL.comp ((compL ℝ V ℝ ℂ ofRealCLM).comp B)).complexLinearPart

theorem complexBilinearPart_def (B : V →L[ℝ] V →L[ℝ] ℝ) :
    complexBilinearPart B =
      (complexLinearPartL.comp ((compL ℝ V ℝ ℂ ofRealCLM).comp B)).complexLinearPart :=
  (rfl)

/-- The values of the complex-bilinear part of a real bilinear form. -/
theorem complexBilinearPart_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    complexBilinearPart B v w =
      ((B v w - B (I • v) (I • w) : ℝ) - I * (B (I • v) w + B v (I • w) : ℝ)) / 4 := by
  simp [complexBilinearPart_def]
  linear_combination ((B (I • v) (I • w) : ℂ) / 4) * I_sq

/-- The real part of the complex-bilinear part of a real bilinear form. -/
@[simp]
theorem re_complexBilinearPart_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    (complexBilinearPart B v w).re = (B v w - B (I • v) (I • w)) / 4 := by
  rw [complexBilinearPart_apply]
  simp

/-- The imaginary part of the complex-bilinear part of a real bilinear form. -/
@[simp]
theorem im_complexBilinearPart_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    (complexBilinearPart B v w).im = -(B (I • v) w + B v (I • w)) / 4 := by
  rw [complexBilinearPart_apply]
  simp

/-- A real quadratic form `v ↦ B v v / 2` on a complex space is the sum of the real part of the
complex quadratic form of the complex-bilinear part of `B` and the diagonal of the Levi form of
`B`, which is Hermitian. -/
theorem re_complexBilinearPart_apply_self_add_re_leviForm_apply_self
    (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    (complexBilinearPart B v v).re + (B.toBilinForm.leviForm v v).re = B v v / 2 := by
  rw [re_complexBilinearPart_apply, LinearMap.BilinForm.re_leviForm_apply]
  simp only [toBilinForm_apply]
  ring

end ContinuousLinearMap

end
