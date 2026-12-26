/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator

/-!
# Coefficient fields of first-order operators on jets

Tau Ceti's `TauCeti.firstOrderJetCoeff A C` is the map `(v, b, c) ↦ b + A c + C v` on jets
`(v, b, c)` (value, `∂ₛ`, `∂ₜ`), the coefficient of the operator `∂ₛ + A ∂ₜ + C`. This file shows
that every linear map on jets whose principal part `(0, b, c) ↦ b + A c` is that of
`∂ₛ + A ∂ₜ` is of this form, with `C` its restriction to the slot of the value
(`TauCeti.eq_firstOrderJetCoeff_comp_inl`). Consequently a family of such maps is continuous
as soon as its zero-order part is (`TauCeti.continuous_of_continuous_comp_inl`).

The statement is elementary linear algebra and follows no particular published source.
-/

public section

open ContinuousLinearMap (inl)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A linear map `x` on jets `(v, b, c)` with principal part `x (0, b, c) = b + A c` is the
coefficient of `∂ₛ + A ∂ₜ + C` for its zero-order part `C = x ∘ inl`. -/
theorem eq_firstOrderJetCoeff_comp_inl {A : V →L[ℝ] V} {x : V × V × V →L[ℝ] V}
    (hx : ∀ b c, x (0, b, c) = b + A c) :
    x = firstOrderJetCoeff A (x.comp (inl ℝ V (V × V))) := by
  refine ContinuousLinearMap.ext fun ⟨v, b, c⟩ ↦ ?_
  have hv : ((v, b, c) : V × V × V) = (v, 0, 0) + (0, b, c) := by simp
  rw [hv, map_add, hx]
  simp [add_comm, Prod.mk_zero_zero]

/-- A family `a` of linear maps on jets `(v, b, c)` with fixed principal part
`a z (0, b, c) = b + A c` is continuous if its zero-order part `z ↦ a z ∘ inl` is. -/
theorem continuous_of_continuous_comp_inl {X : Type*} [TopologicalSpace X] {A : V →L[ℝ] V}
    {a : X → V × V × V →L[ℝ] V} (ha : ∀ z b c, a z (0, b, c) = b + A c)
    (hB : Continuous fun z ↦ (a z).comp (inl ℝ V (V × V))) : Continuous a := by
  rw [funext fun z ↦ eq_firstOrderJetCoeff_comp_inl (ha z)]
  exact continuous_iff_continuousAt.2 fun z ↦
    continuousAt_firstOrderJetCoeff continuousAt_const hB.continuousAt

end TauCeti

end
