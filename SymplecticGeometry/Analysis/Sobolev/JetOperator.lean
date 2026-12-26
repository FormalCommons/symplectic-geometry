/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Sobolev.JetOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coefficient fields of first-order operators on jets

Tau Ceti's `TauCeti.firstOrderJetCoeff A C` is the map `(v, b, c) ↦ b + A c + C v` on jets
`(v, b, c)` (value, `∂ₛ`, `∂ₜ`), the coefficient of the operator `∂ₛ + A ∂ₜ + C`. This file shows
that every linear map on jets whose principal part `(0, b, c) ↦ b + A c` is that of
`∂ₛ + A ∂ₜ` is of this form, with `C` its restriction to the slot of the value
(`TauCeti.eq_firstOrderJetCoeff_comp_inl`).

Tau Ceti shows that the field depends continuously on `A` and `C`
(`TauCeti.continuousAt_firstOrderJetCoeff`). This file gives the `C^n` counterpart: the field is
affine in `A` and in `C`, so it is `C^n` in a parameter where `A` and `C` are.

## Main results

* `TauCeti.eq_firstOrderJetCoeff_comp_inl`: a linear map on jets with the principal part of
  `∂ₛ + A ∂ₜ` is `firstOrderJetCoeff A C` for its zero-order part `C`.
* `TauCeti.contDiffWithinAt_firstOrderJetCoeff`, `TauCeti.contDiffAt_firstOrderJetCoeff`,
  `TauCeti.contDiffOn_firstOrderJetCoeff`, `TauCeti.contDiff_firstOrderJetCoeff`: if `A` and `C`
  are `C^n` functions of a parameter, within a set at a point, at a point, on a set or everywhere,
  so is `x ↦ firstOrderJetCoeff (A x) (C x)`.

The statements are elementary and follow no particular published source.
-/

public section

open ContinuousLinearMap (inl)

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

/-- A linear map `x` on jets `(v, b, c)` with principal part `x (0, b, c) = b + A c` is the
coefficient of `∂ₛ + A ∂ₜ + C` for its zero-order part `C = x ∘ inl`. -/
theorem eq_firstOrderJetCoeff_comp_inl {A : V →L[ℝ] V} {x : V × V × V →L[ℝ] V}
    (hx : ∀ b c, x (0, b, c) = b + A c) :
    x = firstOrderJetCoeff A (x.comp (inl ℝ V (V × V))) := by
  refine ContinuousLinearMap.ext fun ⟨v, b, c⟩ ↦ ?_
  have hv : ((v, b, c) : V × V × V) = (v, 0, 0) + (0, b, c) := by simp
  rw [hv, map_add, hx]
  simp [add_comm, Prod.mk_zero_zero]

/-- The coefficient field of `∂s + A ∂t + C` on jets is `C^n` within a set at a point where `A`
and `C` are. -/
theorem contDiffWithinAt_firstOrderJetCoeff {A C : X → V →L[ℝ] V} {s : Set X} {x₀ : X}
    (hA : ContDiffWithinAt ℝ n A s x₀) (hC : ContDiffWithinAt ℝ n C s x₀) :
    ContDiffWithinAt ℝ n (fun x ↦ firstOrderJetCoeff (A x) (C x)) s x₀ := by
  have h : (fun x ↦ firstOrderJetCoeff (A x) (C x)) = fun x ↦
      (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) +
        (A x).comp ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
          (C x).comp (ContinuousLinearMap.fst ℝ V (V × V)) := by
    ext x v <;> simp
  rw [h]
  exact (contDiffWithinAt_const.add (hA.clm_comp contDiffWithinAt_const)).add
    (hC.clm_comp contDiffWithinAt_const)

/-- The coefficient field of `∂s + A ∂t + C` on jets is `C^n` at a point where `A` and `C`
are. -/
theorem contDiffAt_firstOrderJetCoeff {A C : X → V →L[ℝ] V} {x₀ : X}
    (hA : ContDiffAt ℝ n A x₀) (hC : ContDiffAt ℝ n C x₀) :
    ContDiffAt ℝ n (fun x ↦ firstOrderJetCoeff (A x) (C x)) x₀ := by
  rw [← contDiffWithinAt_univ] at *
  exact contDiffWithinAt_firstOrderJetCoeff hA hC

/-- The coefficient field of `∂s + A ∂t + C` on jets is `C^n` on a set where `A` and `C` are. -/
theorem contDiffOn_firstOrderJetCoeff {A C : X → V →L[ℝ] V} {s : Set X}
    (hA : ContDiffOn ℝ n A s) (hC : ContDiffOn ℝ n C s) :
    ContDiffOn ℝ n (fun x ↦ firstOrderJetCoeff (A x) (C x)) s := fun x hx ↦
  contDiffWithinAt_firstOrderJetCoeff (hA x hx) (hC x hx)

/-- The coefficient field of `∂s + A ∂t + C` on jets is `C^n` in a parameter where `A` and `C`
are. -/
theorem contDiff_firstOrderJetCoeff {A C : X → V →L[ℝ] V} (hA : ContDiff ℝ n A)
    (hC : ContDiff ℝ n C) :
    ContDiff ℝ n fun x ↦ firstOrderJetCoeff (A x) (C x) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_firstOrderJetCoeff hA.contDiffAt hC.contDiffAt

end TauCeti

end
