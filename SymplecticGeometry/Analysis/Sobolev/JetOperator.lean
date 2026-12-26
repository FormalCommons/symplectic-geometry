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
(`TauCeti.eq_firstOrderJetCoeff_comp_inl`). Consequently a family of such maps is continuous
as soon as its zero-order part is (`TauCeti.continuous_of_continuous_comp_inl`, and
`TauCeti.continuous_of_continuous_comp_inl_I_smul` for the principal part `b + i c` of
`∂ₛ + i ∂ₜ` on a complex space). It also shows
that the field is `C^n` in a parameter when `A`
and `C` are (`TauCeti.contDiff_firstOrderJetCoeff`). The proof of the latter is that of Tau
Ceti's `TauCeti.continuousAt_firstOrderJetCoeff`, one degree up: the field is a constant plus
`A` and `C` composed with fixed projections. It also shows that the first-order operator
`TauCeti.jetOperator` of a field sends the class of an `Lᵖ` jet on which the field
vanishes almost everywhere to `0` (`TauCeti.jetOperator_toLp_eq_zero`).

The statements are elementary linear algebra and calculus and follow no particular published
source.

## Main results

* `TauCeti.eq_firstOrderJetCoeff_comp_inl`: a linear map on jets with the principal part of
  `∂ₛ + A ∂ₜ` is `firstOrderJetCoeff A C` for its zero-order part `C`.
* `TauCeti.continuous_of_continuous_comp_inl`: a family of such maps is continuous when its
  zero-order part is.
* `TauCeti.continuous_of_continuous_comp_inl_I_smul`: the same for the principal part `b + i c`.
* `TauCeti.contDiff_firstOrderJetCoeff`: if `A` and `C` are `C^n`, so is
  `x ↦ firstOrderJetCoeff (A x) (C x)`.
* `TauCeti.jetOperator_toLp_eq_zero`: `jetOperator p μ M` vanishes on the class of a jet `f`
  with `M z (f z) = 0` almost everywhere.
-/

public section

open ContinuousLinearMap (inl)
open MeasureTheory
open scoped ENNReal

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

/-- A family `a` of real-linear maps on jets `(v, b, c)` of a complex normed space, with principal
part `a z (0, b, c) = b + i c` (that of `∂ₛ + i ∂ₜ`), is continuous if its zero-order part
`z ↦ a z ∘ inl` is. -/
theorem continuous_of_continuous_comp_inl_I_smul {X : Type*} [TopologicalSpace X] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {a : X → F × F × F →L[ℝ] F}
    (ha : ∀ z b c, a z (0, b, c) = b + Complex.I • c)
    (hB : Continuous fun z ↦ (a z).comp (inl ℝ F (F × F))) : Continuous a :=
  continuous_of_continuous_comp_inl (A := Complex.I • ContinuousLinearMap.id ℝ F)
    (fun z b c ↦ by simpa using ha z b c) hB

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

/-- The first-order operator of a coefficient field `M` sends the class of an `Lᵖ` jet `f`
to `0` when `M z (f z) = 0` for almost every `z`. -/
theorem jetOperator_toLp_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    {f : ℝ × ℝ → V × V × V} (hf : MemLp f p μ) (h : ∀ᵐ z ∂μ, M z (f z) = 0) :
    jetOperator p μ M (hf.toLp f) = 0 := by
  by_cases hM : MemLp M ∞ μ
  swap
  · simp [jetOperator_of_not_memLp hM]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [coeFn_jetOperator hM (hf.toLp f), hf.coeFn_toLp, h] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, Pi.zero_apply]

end TauCeti

end
