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
# Smoothness of the coefficient field of a first-order operator on jets

Tau Ceti's `TauCeti.firstOrderJetCoeff A C` is the coefficient field `(a, b, c) ↦ b + A c + C a`
of the operator `∂s + A ∂t + C` on jets, and Tau Ceti shows that it depends continuously on `A`
and `C` (`TauCeti.continuousAt_firstOrderJetCoeff`). This file gives the `C^n` counterpart: the
field is affine in `A` and in `C`, so it is `C^n` in a parameter where `A` and `C` are.

## Main results

* `TauCeti.contDiff_firstOrderJetCoeff`: if `A` and `C` are `C^n` functions of a parameter, so is
  `x ↦ firstOrderJetCoeff (A x) (C x)`.
-/

public section

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

/-- The coefficient field of `∂s + A ∂t + C` on jets is `C^n` in a parameter where `A` and `C`
are. -/
theorem contDiff_firstOrderJetCoeff {A C : X → V →L[ℝ] V} (hA : ContDiff ℝ n A)
    (hC : ContDiff ℝ n C) :
    ContDiff ℝ n fun x ↦ firstOrderJetCoeff (A x) (C x) := by
  have h : (fun x ↦ firstOrderJetCoeff (A x) (C x)) = fun x ↦
      (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) +
        (A x).comp ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
          (C x).comp (ContinuousLinearMap.fst ℝ V (V × V)) := by
    ext x v <;> simp
  rw [h]
  exact (contDiff_const.add (hA.clm_comp contDiff_const)).add (hC.clm_comp contDiff_const)

end TauCeti

end
