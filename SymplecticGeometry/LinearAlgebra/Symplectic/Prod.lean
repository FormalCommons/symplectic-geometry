/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport

/-!
# Products of linear symplectomorphisms

Tau Ceti's `TauCeti.SymplecticForm.prod` puts the direct-sum symplectic form
`(ω₁ ⊕ ω₂)((v₁, w₁), (v₂, w₂)) = ω₁(v₁, v₂) + ω₂(w₁, w₂)` on `V × W`. This file shows that it
is functorial in linear symplectomorphisms, and that its pull-back along a shear
`(a, w) ↦ (a, w + N a)` is nondegenerate.

## Main results

* `TauCeti.SymplecticForm.IsSymplectomorphism.prodCongr`: if `e₁` is a symplectomorphism from
  `ω₁` to `ω₁'` and `e₂` one from `ω₂` to `ω₂'`, then `e₁.prodCongr e₂`, acting factorwise, is a
  symplectomorphism from `ω₁.prod ω₂` to `ω₁'.prod ω₂'`.
* `TauCeti.SymplecticForm.isSymplectomorphism_trans_skewProd`: for symplectic forms `β` on `U`,
  `σ` on `W` and a linear map `N : U → W`, if a linear equivalence `D : V ≃ U × W` carries a
  symplectic form `ω` on `V` to the form `((a, w), (a', w')) ↦ β a a' + σ (w + N a) (w' + N a')`,
  then `D` followed by the shear `(a, w) ↦ (a, w + N a)`, which is
  `(LinearEquiv.refl ℝ U).skewProd (LinearEquiv.refl ℝ W) N`, is a symplectomorphism from `ω`
  to `β.prod σ`.
* `TauCeti.SymplecticForm.nondegenerate_of_apply_symm_eq_prod_shear`: a bilinear form that such
  a `D` carries to that form is nondegenerate, being a pull-back of `β.prod σ`;
  `TauCeti.SymplecticForm.nondegenerate_of_apply_eq_prod_shear` is the case of a form on `U × W`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

namespace TauCeti.SymplecticForm

variable {V W V' W' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
  {ω₁ : SymplecticForm V} {ω₂ : SymplecticForm W} {ω₁' : SymplecticForm V'}
  {ω₂' : SymplecticForm W'}

/-- The product `e₁ × e₂` of two linear symplectomorphisms is a symplectomorphism between the
direct-sum symplectic forms. -/
theorem IsSymplectomorphism.prodCongr {e₁ : V ≃ₗ[ℝ] V'} {e₂ : W ≃ₗ[ℝ] W'}
    (h₁ : IsSymplectomorphism ω₁ ω₁' e₁) (h₂ : IsSymplectomorphism ω₂ ω₂' e₂) :
    IsSymplectomorphism (ω₁.prod ω₂) (ω₁'.prod ω₂') (e₁.prodCongr e₂) :=
  isSymplectomorphism_iff.2 fun p q ↦ by
    rw [LinearEquiv.prodCongr_apply, LinearEquiv.prodCongr_apply, prod_apply, prod_apply,
      h₁.apply, h₂.apply]

section Shear

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Let `β` and `σ` be symplectic forms on `U` and `W`, and `N : U → W` a linear map. If a linear
equivalence `D : V ≃ U × W` carries a symplectic form `ω` on `V` to the form
`((a, w), (a', w')) ↦ β a a' + σ (w + N a) (w' + N a')`, then `D` followed by the shear
`(a, w) ↦ (a, w + N a)` is a symplectomorphism from `ω` to `β.prod σ`. -/
theorem isSymplectomorphism_trans_skewProd (β : SymplecticForm U) (σ : SymplecticForm W)
    (N : U →ₗ[ℝ] W) (D : V ≃ₗ[ℝ] U × W) (ω : SymplecticForm V)
    (hω : ∀ x y, ω (D.symm x) (D.symm y) = β x.1 y.1 + σ (x.2 + N x.1) (y.2 + N y.1)) :
    IsSymplectomorphism ω (β.prod σ)
      (D.trans ((LinearEquiv.refl ℝ U).skewProd (LinearEquiv.refl ℝ W) N)) :=
  isSymplectomorphism_iff.2 fun v w ↦ by simpa [prod_apply, add_comm] using (hω (D v) (D w)).symm

/-- Let `β` and `σ` be symplectic forms on `U` and `W`, and `N : U → W` a linear map. If a linear
equivalence `D : V ≃ U × W` carries a bilinear form `τ` on `V` to the form
`((a, w), (a', w')) ↦ β a a' + σ (w + N a) (w' + N a')`, then `τ` is nondegenerate. -/
theorem nondegenerate_of_apply_symm_eq_prod_shear (β : SymplecticForm U) (σ : SymplecticForm W)
    (N : U →ₗ[ℝ] W) (D : V ≃ₗ[ℝ] U × W) {τ : LinearMap.BilinForm ℝ V}
    (hτ : ∀ x y, τ (D.symm x) (D.symm y) = β x.1 y.1 + σ (x.2 + N x.1) (y.2 + N y.1)) :
    τ.Nondegenerate := by
  -- `τ` is the pull-back of `β.prod σ` along `D` followed by the shear `(a, w) ↦ (a, w + N a)`.
  convert (β.prod σ).nondegenerate.congr
    (D.trans ((LinearEquiv.refl ℝ U).skewProd (LinearEquiv.refl ℝ W) N)).symm using 1
  ext v w
  simpa [LinearMap.BilinForm.congr_apply, prod_apply, add_comm] using hτ (D v) (D w)

/-- Let `β` and `σ` be symplectic forms on `U` and `W`, and `N : U → W` a linear map. A bilinear
form `((a, w), (a', w')) ↦ β a a' + σ (w + N a) (w' + N a')` on `U × W` is nondegenerate. -/
theorem nondegenerate_of_apply_eq_prod_shear (β : SymplecticForm U) (σ : SymplecticForm W)
    (N : U →ₗ[ℝ] W) {τ : LinearMap.BilinForm ℝ (U × W)}
    (hτ : ∀ x y, τ x y = β x.1 y.1 + σ (x.2 + N x.1) (y.2 + N y.1)) :
    τ.Nondegenerate :=
  nondegenerate_of_apply_symm_eq_prod_shear β σ N (LinearEquiv.refl ℝ _) (by simpa using hτ)

end Shear

end TauCeti.SymplecticForm

end
