/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth dependence of first-order coefficient fields on their coefficients

Tau Ceti's `TauCeti.firstOrderJetCoeff A C` is the coefficient field on jets `(a, b, c)` of the
operator `∂s + A ∂t + C`. This file shows that it is `C^n` in a parameter when `A` and `C` are.
The proof is that of Tau Ceti's `TauCeti.continuousAt_firstOrderJetCoeff`, one degree up: the
field is a constant plus `A` and `C` composed with fixed projections.

## Main results

* `TauCeti.contDiff_firstOrderJetCoeff`: if `A` and `C` are `C^n`, so is
  `x ↦ firstOrderJetCoeff (A x) (C x)`.
-/

public section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The coefficient field of `∂s + A ∂t + C` on jets depends `C^n` on `A` and `C`. -/
theorem contDiff_firstOrderJetCoeff {n : WithTop ℕ∞} {A C : X → V →L[ℝ] V}
    (hA : ContDiff ℝ n A) (hC : ContDiff ℝ n C) :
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
