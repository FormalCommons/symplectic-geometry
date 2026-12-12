/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Complexification

/-!
# Real and imaginary parts of complex smooth forms

Tau Ceti identifies complex smooth forms with the base change to `ℂ` of real ones
(`TauCeti.SmoothForm.complexificationEquiv`), complexifies real-linear maps of forms
(`TauCeti.SmoothForm.complexifyLinearMap`), and shows that two complex forms with the same real
and imaginary parts are equal (`TauCeti.SmoothForm.ext_mapCoeff_reCLM_imCLM`). This file adds
the real and imaginary parts of a real form read as a complex form and of a complex multiple of
a complex form, and states that extensionality as an equivalence.

## Main results

* `TauCeti.SmoothForm.mapCoeff_reCLM_mapCoeff_ofRealCLM` and
  `TauCeti.SmoothForm.mapCoeff_imCLM_mapCoeff_ofRealCLM`: the real and imaginary parts of a real
  form.
* `TauCeti.SmoothForm.mapCoeff_reCLM_smul`, `TauCeti.SmoothForm.mapCoeff_imCLM_smul`: the real
  and imaginary parts of `c • φ`, for `c : ℂ`.
* `TauCeti.SmoothForm.ext_iff_realPart_imaginaryPart`: a complex form is determined by its real
  and imaginary parts; `TauCeti.SmoothForm.eq_zero_iff_realPart_imaginaryPart` is the case of
  zero.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

/-- The real part of a real form, viewed as a complex form, is the form itself. -/
@[simp]
theorem mapCoeff_reCLM_mapCoeff_ofRealCLM (α : SmoothForm I M ℝ k) :
    mapCoeff Complex.reCLM (mapCoeff Complex.ofRealCLM α) = α := by
  simpa using realPart_ofReal_add_I_smul_ofReal α 0

/-- The imaginary part of a real form, viewed as a complex form, is zero. -/
@[simp]
theorem mapCoeff_imCLM_mapCoeff_ofRealCLM (α : SmoothForm I M ℝ k) :
    mapCoeff Complex.imCLM (mapCoeff Complex.ofRealCLM α) = 0 := by
  simpa using imaginaryPart_ofReal_add_I_smul_ofReal α 0

/-- The real part of `c • φ`, for a complex scalar `c` and a complex form `φ`, is
`c.re • Re φ - c.im • Im φ`. -/
@[simp]
theorem mapCoeff_reCLM_smul (c : ℂ) (φ : SmoothForm I M ℂ k) :
    mapCoeff Complex.reCLM (c • φ) =
      c.re • mapCoeff Complex.reCLM φ - c.im • mapCoeff Complex.imCLM φ := by
  ext x v
  simp [RoughForm.mapCoeff_apply]

/-- The imaginary part of `c • φ`, for a complex scalar `c` and a complex form `φ`, is
`c.re • Im φ + c.im • Re φ`. -/
@[simp]
theorem mapCoeff_imCLM_smul (c : ℂ) (φ : SmoothForm I M ℂ k) :
    mapCoeff Complex.imCLM (c • φ) =
      c.re • mapCoeff Complex.imCLM φ + c.im • mapCoeff Complex.reCLM φ := by
  ext x v
  simp [RoughForm.mapCoeff_apply]

/-- A complex form is determined by its real and imaginary parts. -/
theorem ext_iff_realPart_imaginaryPart (φ ψ : SmoothForm I M ℂ k) :
    φ = ψ ↔ mapCoeff Complex.reCLM φ = mapCoeff Complex.reCLM ψ ∧
      mapCoeff Complex.imCLM φ = mapCoeff Complex.imCLM ψ :=
  ⟨fun h ↦ by simp [h], fun ⟨hre, him⟩ ↦ ext_mapCoeff_reCLM_imCLM hre him⟩

/-- A complex form vanishes exactly when its real and imaginary parts vanish. -/
theorem eq_zero_iff_realPart_imaginaryPart (ω : SmoothForm I M ℂ k) :
    ω = 0 ↔ mapCoeff Complex.reCLM ω = 0 ∧ mapCoeff Complex.imCLM ω = 0 := by
  rw [ext_iff_realPart_imaginaryPart, map_zero, map_zero]

end TauCeti.SmoothForm

end

end
