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
is functorial in linear symplectomorphisms.

## Main results

* `TauCeti.SymplecticForm.IsSymplectomorphism.prodCongr`: if `e₁` is a symplectomorphism from
  `ω₁` to `ω₁'` and `e₂` one from `ω₂` to `ω₂'`, then `e₁.prodCongr e₂`, acting factorwise, is a
  symplectomorphism from `ω₁.prod ω₂` to `ω₁'.prod ω₂'`.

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

end TauCeti.SymplecticForm

end
