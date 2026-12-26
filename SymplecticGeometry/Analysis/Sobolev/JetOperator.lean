/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coefficient fields of first-order operators on jets

Tau Ceti's `TauCeti.firstOrderJetCoeff A C` is the map `(v, b, c) ↦ b + A c + C v` on jets
`(v, b, c)` (value, `∂ₛ`, `∂ₜ`), the coefficient of the operator `∂ₛ + A ∂ₜ + C`. This file shows
that every linear map on jets whose principal part `(0, b, c) ↦ b + A c` is that of
`∂ₛ + A ∂ₜ` is of this form, with `C` its restriction to the slot of the value
(`TauCeti.eq_firstOrderJetCoeff_comp_inl`), and that the field is `C^n` in a parameter when `A`
and `C` are (`TauCeti.contDiff_firstOrderJetCoeff`). The proof of the latter is that of Tau
Ceti's `TauCeti.continuousAt_firstOrderJetCoeff`, one degree up: the field is a constant plus
`A` and `C` composed with fixed projections.

The statements are elementary linear algebra and calculus and follow no particular published
source.

## Main results

* `TauCeti.eq_firstOrderJetCoeff_comp_inl`: a linear map on jets with the principal part of
  `∂ₛ + A ∂ₜ` is `firstOrderJetCoeff A C` for its zero-order part `C`.
* `TauCeti.contDiff_firstOrderJetCoeff`: if `A` and `C` are `C^n`, so is
  `x ↦ firstOrderJetCoeff (A x) (C x)`.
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

/-- The coefficient field of `∂s + A ∂t + C` on jets depends `C^n` on `A` and `C`. -/
theorem contDiff_firstOrderJetCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {A C : X → V →L[ℝ] V} (hA : ContDiff ℝ n A) (hC : ContDiff ℝ n C) :
    ContDiff ℝ n fun x ↦ firstOrderJetCoeff (A x) (C x) := by
  have h : (fun x ↦ firstOrderJetCoeff (A x) (C x)) = fun x ↦ firstOrderJetCoeff 0 0 +
      (A x).comp ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
        (C x).comp (ContinuousLinearMap.fst ℝ V (V × V)) := by
    refine funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
    simp [firstOrderJetCoeff_apply]
  rw [h]
  exact (contDiff_const.add (hA.clm_comp contDiff_const)).add (hC.clm_comp contDiff_const)

end TauCeti

end
