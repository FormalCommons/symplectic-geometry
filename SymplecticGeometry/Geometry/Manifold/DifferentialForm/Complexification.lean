/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Complexification
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.MapCoeff

/-!
# Complexification of real-linear maps of smooth forms

Through `TauCeti.SmoothForm.complexificationEquiv`, complex forms are the base change to `ℂ` of
real forms. A real-linear map `f` from real `k`-forms to real `l`-forms therefore extends to a
complex-linear map `TauCeti.SmoothForm.complexifyₗ f` of complex forms, the base change of `f`.
This file shows that it applies `f` to the real and imaginary parts of a complex form, that it
extends `f` from real forms, and that it respects identities and composition. Tau Ceti proves
the first two facts for the exterior derivative and for pullback,
`TauCeti.SmoothForm.complexificationEquiv_baseChange_mextDerivₗ` and
`TauCeti.SmoothForm.complexificationEquiv_baseChange_mpullback`; here they hold for an arbitrary
real-linear map.

It also records that a complex form is determined by its real and imaginary parts, and gives the
real and imaginary parts of a complex multiple of a complex form.

## Main definitions

* `TauCeti.SmoothForm.complexifyₗ`: the complex-linear extension of a real-linear map of real
  forms to complex forms.

## Main results

* `TauCeti.SmoothForm.complexifyₗ_apply`: `complexifyₗ f φ = f (Re φ) + i f (Im φ)`.
* `TauCeti.SmoothForm.mapCoeff_reCLM_complexifyₗ` and
  `TauCeti.SmoothForm.mapCoeff_imCLM_complexifyₗ`: its real and imaginary parts.
* `TauCeti.SmoothForm.complexifyₗ_mapCoeff_ofRealCLM`: on real forms it is `f`.
* `TauCeti.SmoothForm.complexifyₗ_id` and `TauCeti.SmoothForm.complexifyₗ_comp`.
* `TauCeti.SmoothForm.eq_complexifyₗ_iff`: a complex-linear map is `complexifyₗ f` exactly when
  it agrees with `f` on real forms.
* `TauCeti.SmoothForm.ext_iff_realPart_imaginaryPart`: a complex form is determined by its real
  and imaginary parts; `TauCeti.SmoothForm.eq_zero_iff_realPart_imaginaryPart` is the case of
  zero.
* `TauCeti.SmoothForm.mapCoeff_reCLM_smul`, `TauCeti.SmoothForm.mapCoeff_imCLM_smul`: the real
  and imaginary parts of `c • φ`, for `c : ℂ`.
-/

public section

noncomputable section

open scoped Manifold TensorProduct

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k l n : ℕ}

/-! ### Real and imaginary parts of real forms -/

/-- The real part of a real form, viewed as a complex form, is the form itself. The left side is
the simp normal form of `mapCoeff Complex.reCLM (mapCoeff Complex.ofRealCLM α)`. -/
@[simp]
theorem mapCoeff_reCLM_comp_ofRealCLM (α : SmoothForm I M ℝ k) :
    mapCoeff (Complex.reCLM.comp Complex.ofRealCLM) α = α := by
  simpa [← mapCoeff_mapCoeff] using realPart_ofReal_add_I_smul_ofReal α 0

/-- The imaginary part of a real form, viewed as a complex form, is zero. The left side is the
simp normal form of `mapCoeff Complex.imCLM (mapCoeff Complex.ofRealCLM α)`. -/
@[simp]
theorem mapCoeff_imCLM_comp_ofRealCLM (α : SmoothForm I M ℝ k) :
    mapCoeff (Complex.imCLM.comp Complex.ofRealCLM) α = 0 := by
  simpa [← mapCoeff_mapCoeff] using imaginaryPart_ofReal_add_I_smul_ofReal α 0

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
      mapCoeff Complex.imCLM φ = mapCoeff Complex.imCLM ψ := by
  refine ⟨fun h ↦ by simp [h], fun ⟨hre, him⟩ ↦ ?_⟩
  rw [← ofReal_realPart_add_I_smul_ofReal_imaginaryPart φ,
    ← ofReal_realPart_add_I_smul_ofReal_imaginaryPart ψ, hre, him]

/-- A complex form vanishes exactly when its real and imaginary parts vanish. -/
theorem eq_zero_iff_realPart_imaginaryPart (ω : SmoothForm I M ℂ k) :
    ω = 0 ↔ mapCoeff Complex.reCLM ω = 0 ∧ mapCoeff Complex.imCLM ω = 0 := by
  rw [ext_iff_realPart_imaginaryPart, map_zero, map_zero]

/-! ### The complexification of a real-linear map -/

/-- The complexification of a real-linear map `f` of real forms: the complex-linear map of
complex forms that is the base change of `f` to `ℂ`, read through `complexificationEquiv`. -/
def complexifyₗ (f : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l) :
    SmoothForm I M ℂ k →ₗ[ℂ] SmoothForm I M ℂ l :=
  complexificationEquiv.arrowCongr complexificationEquiv (f.baseChange ℂ)

/-- The complexification of `f` is its base change, read through `complexificationEquiv`. -/
theorem complexifyₗ_def (f : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l) :
    complexifyₗ f = complexificationEquiv.arrowCongr complexificationEquiv (f.baseChange ℂ) :=
  (rfl)

/-- Read through `complexificationEquiv`, the complexification of `f` is the base change of `f`. -/
theorem complexifyₗ_complexificationEquiv (f : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l)
    (u : ℂ ⊗[ℝ] SmoothForm I M ℝ k) :
    complexifyₗ f (complexificationEquiv u) = complexificationEquiv (f.baseChange ℂ u) := by
  simp [complexifyₗ_def]

/-- The complexification of `f` sends `φ` to `f (Re φ) + i f (Im φ)`. -/
theorem complexifyₗ_apply (f : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l)
    (φ : SmoothForm I M ℂ k) :
    complexifyₗ f φ =
      mapCoeff Complex.ofRealCLM (f (mapCoeff Complex.reCLM φ)) +
        Complex.I • mapCoeff Complex.ofRealCLM (f (mapCoeff Complex.imCLM φ)) := by
  simp [complexifyₗ_def]

/-- The real part of the complexification of `f` is `f` of the real part. -/
@[simp]
theorem mapCoeff_reCLM_complexifyₗ (f : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l)
    (φ : SmoothForm I M ℂ k) :
    mapCoeff Complex.reCLM (complexifyₗ f φ) = f (mapCoeff Complex.reCLM φ) := by
  rw [complexifyₗ_apply, realPart_ofReal_add_I_smul_ofReal]

/-- The imaginary part of the complexification of `f` is `f` of the imaginary part. -/
@[simp]
theorem mapCoeff_imCLM_complexifyₗ (f : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l)
    (φ : SmoothForm I M ℂ k) :
    mapCoeff Complex.imCLM (complexifyₗ f φ) = f (mapCoeff Complex.imCLM φ) := by
  rw [complexifyₗ_apply, imaginaryPart_ofReal_add_I_smul_ofReal]

/-- On real forms, the complexification of `f` is `f`. -/
@[simp]
theorem complexifyₗ_mapCoeff_ofRealCLM (f : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l)
    (α : SmoothForm I M ℝ k) :
    complexifyₗ f (mapCoeff Complex.ofRealCLM α) = mapCoeff Complex.ofRealCLM (f α) := by
  simp [complexifyₗ_apply]

/-- The complexification of the identity is the identity. -/
@[simp]
theorem complexifyₗ_id : complexifyₗ (LinearMap.id : SmoothForm I M ℝ k →ₗ[ℝ] _) =
    LinearMap.id :=
  LinearMap.ext fun φ ↦ by simp [complexifyₗ_def, LinearMap.baseChange_id, -mapCoeff_mapCoeff]

/-- Complexification respects composition. -/
theorem complexifyₗ_comp (g : SmoothForm I M ℝ l →ₗ[ℝ] SmoothForm I M ℝ n)
    (f : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l) :
    complexifyₗ (g ∘ₗ f) = complexifyₗ g ∘ₗ complexifyₗ f := by
  simp only [complexifyₗ_def]
  rw [LinearMap.baseChange_comp,
    LinearEquiv.arrowCongr_comp _ complexificationEquiv]

/-- The universal property of the complexification: a complex-linear map of complex forms is the
complexification of `f` exactly when it agrees with `f` on real forms. -/
theorem eq_complexifyₗ_iff (f : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l)
    (g : SmoothForm I M ℂ k →ₗ[ℂ] SmoothForm I M ℂ l) :
    g = complexifyₗ f ↔
      ∀ α, g (mapCoeff Complex.ofRealCLM α) = mapCoeff Complex.ofRealCLM (f α) := by
  refine ⟨fun h α ↦ by simp [h], fun h ↦ LinearMap.ext fun φ ↦ ?_⟩
  rw [← ofReal_realPart_add_I_smul_ofReal_imaginaryPart φ, map_add, map_smul, h, h, map_add,
    map_smul, complexifyₗ_mapCoeff_ofRealCLM, complexifyₗ_mapCoeff_ofRealCLM]

end TauCeti.SmoothForm

end

end
