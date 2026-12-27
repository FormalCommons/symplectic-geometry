/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import all TauCeti.Analysis.Sobolev.Cylinder.W1p
import SymplecticGeometry.Analysis.Normed.Operator.Extend

/-!
# The continuous representative on the cylinder has period one for every exponent

Tau Ceti's `TauCeti.CylinderSobolev.continuousValue p` is the extension, by
`LinearMap.extendOfNorm`, of the inclusion of test sections of the cylinder into the bounded
continuous functions on `ℝ × ℝ` along their jets in `W^{1,p}(ℝ × S¹, V)`. Tau Ceti proves that
its values have period one in `t` for `2 < p < ∞`
(`TauCeti.CylinderSobolev.continuousValue_add_one`). This file proves the same for every
`1 ≤ p ≤ ∞`: where the inclusion is bounded, the values are limits of test sections, which have
period one; where it is not, the extension is `0` (`LinearMap.extendOfNorm_eq_zero`).

The bounded case follows the proof of `TauCeti.CylinderSobolev.continuousValue_add_one`, by
density of the jets of test sections (`TauCeti.StripSobolev.jetClosure_induction`).

## Main results

* `TauCeti.CylinderSobolev.continuousValue_periodic`: for every `p` with `1 ≤ p` and every
  `x ∈ W^{1,p}`, the map `t ↦ continuousValue p x (s, t)` has period `1`.
-/

public section

open scoped ENNReal

namespace TauCeti.CylinderSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]


/-- **The image of the Sobolev embedding is a section of the cylinder, for every exponent.** For
every `1 ≤ p ≤ ∞`, every `x ∈ W^{1,p}(ℝ × S¹, V)` and every `s`, the map
`t ↦ continuousValue p x (s, t)` has period `1`. For `2 < p < ∞` this is
`TauCeti.CylinderSobolev.continuousValue_add_one`. Where the inclusion of test sections is not
bounded, `continuousValue p` is `0` by the convention of `LinearMap.extendOfNorm`. -/
theorem continuousValue_periodic (x : W1p V p) (s : ℝ) :
    Function.Periodic (fun t ↦ continuousValue p x (s, t)) 1 := by
  intro t
  by_cases h : ∃ C : ℝ, ∀ ξ : testSection V, ‖testSectionToBCF ξ‖ ≤ C * ‖toW1p p ξ‖
  · have hd : DenseRange (toW1p (V := V) p) := StripSobolev.denseRange_toJetClosure p _
    -- `continuousValue` is `testSectionToBCF.extendOfNorm (toW1p p)` by definition.
    have he (ξ : testSection V) : ⇑(continuousValue p (toW1p p ξ)) = (ξ : ℝ × ℝ → V) := by
      have h' : continuousValue p (toW1p p ξ) = testSectionToBCF ξ :=
        LinearMap.extendOfNorm_eq hd h ξ
      rw [h', coe_testSectionToBCF]
    refine StripSobolev.jetClosure_induction (isClosed_eq
      (continuous_eval_const_continuousValue _) (continuous_eval_const_continuousValue _))
      (fun ξ ↦ ?_) x
    simp only [he]
    exact (mem_testSection_iff.1 ξ.property).2.1 s t
  · have h0 : continuousValue p (V := V) = 0 := LinearMap.extendOfNorm_eq_zero h
    simp [h0]

end TauCeti.CylinderSobolev

end
