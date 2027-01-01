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

The two cases are public lemmas, so that only this file needs to see the definition of
`continuousValue`.

## Main results

* `TauCeti.CylinderSobolev.continuousValue_toW1p_of_bound`: where the inclusion of test sections
  is bounded, `continuousValue p` sends the jet of a test section to the test section.
* `TauCeti.CylinderSobolev.continuousValue_eq_zero_of_not_bound`: where it is not,
  `continuousValue p = 0`.
* `TauCeti.CylinderSobolev.continuousValue_apply_add_one`: for every `p` with `1 ≤ p`, every
  `x ∈ W^{1,p}` and all `s t`, `continuousValue p x (s, t + 1) = continuousValue p x (s, t)`.
* `TauCeti.CylinderSobolev.continuousValue_periodic`: the same, as `Function.Periodic`.
* `TauCeti.CylinderSobolev.norm_continuousValue_apply_le`: the value of the continuous
  representative at any point is at most the norm of `continuousValue p` times the `W^{1,p}` norm.
-/

public section

open scoped ENNReal

namespace TauCeti.CylinderSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]


/-- **The Sobolev embedding on test sections, for every exponent.** If the supremum norm of every
test section is bounded by a constant times the `W^{1,p}` norm of its jet, then
`continuousValue p` sends the jet of a test section to the test section, as a bounded continuous
function. For `2 < p < ∞` the bound holds
(`TauCeti.CylinderSobolev.exists_norm_testSectionToBCF_le`) and this is
`TauCeti.CylinderSobolev.continuousValue_toW1p`. -/
theorem continuousValue_toW1p_of_bound
    (h : ∃ C : ℝ, ∀ ξ : testSection V, ‖testSectionToBCF ξ‖ ≤ C * ‖toW1p p ξ‖)
    (ξ : testSection V) : continuousValue p (toW1p p ξ) = testSectionToBCF ξ :=
  -- `continuousValue` is `testSectionToBCF.extendOfNorm (toW1p p)` by definition.
  LinearMap.extendOfNorm_eq (StripSobolev.denseRange_toJetClosure p _) h ξ

/-- If the supremum norm of every test section is bounded by a constant times the `W^{1,p}` norm
of its jet, then `continuousValue p` sends the jet of a test section to the test section. -/
theorem coe_continuousValue_toW1p_of_bound
    (h : ∃ C : ℝ, ∀ ξ : testSection V, ‖testSectionToBCF ξ‖ ≤ C * ‖toW1p p ξ‖)
    (ξ : testSection V) : ⇑(continuousValue p (toW1p p ξ)) = (ξ : ℝ × ℝ → V) := by
  rw [continuousValue_toW1p_of_bound h, coe_testSectionToBCF]

/-- If no constant bounds the supremum norm of every test section by a multiple of the `W^{1,p}`
norm of its jet, then `continuousValue p` is `0`, by the convention of
`LinearMap.extendOfNorm`. -/
theorem continuousValue_eq_zero_of_not_bound
    (h : ¬ ∃ C : ℝ, ∀ ξ : testSection V, ‖testSectionToBCF ξ‖ ≤ C * ‖toW1p p ξ‖) :
    continuousValue p (V := V) = 0 :=
  -- `continuousValue` is `testSectionToBCF.extendOfNorm (toW1p p)` by definition.
  LinearMap.extendOfNorm_eq_zero h

/-- **The image of the Sobolev embedding is a section of the cylinder, for every exponent.** For
every `1 ≤ p ≤ ∞`, every `x ∈ W^{1,p}(ℝ × S¹, V)` and all `s t`,
`continuousValue p x (s, t + 1) = continuousValue p x (s, t)`. For `2 < p < ∞` this is
`TauCeti.CylinderSobolev.continuousValue_add_one`. Where the inclusion of test sections is not
bounded, `continuousValue p` is `0` by the convention of `LinearMap.extendOfNorm`. -/
@[simp]
theorem continuousValue_apply_add_one (x : W1p V p) (s t : ℝ) :
    continuousValue p x (s, t + 1) = continuousValue p x (s, t) := by
  by_cases h : ∃ C : ℝ, ∀ ξ : testSection V, ‖testSectionToBCF ξ‖ ≤ C * ‖toW1p p ξ‖
  · refine StripSobolev.jetClosure_induction (isClosed_eq
      (continuous_eval_const_continuousValue _) (continuous_eval_const_continuousValue _))
      (fun ξ ↦ ?_) x
    simp only [coe_continuousValue_toW1p_of_bound h]
    exact (mem_testSection_iff.1 ξ.property).2.1 s t
  · simp [continuousValue_eq_zero_of_not_bound h]

/-- For every `1 ≤ p ≤ ∞`, every `x ∈ W^{1,p}(ℝ × S¹, V)` and every `s`, the map
`t ↦ continuousValue p x (s, t)` has period `1`
(`TauCeti.CylinderSobolev.continuousValue_apply_add_one`). -/
theorem continuousValue_periodic (x : W1p V p) (s : ℝ) :
    Function.Periodic (fun t ↦ continuousValue p x (s, t)) 1 :=
  continuousValue_apply_add_one x s

/-- **The pointwise bound of the continuous representative.** For every `x ∈ W^{1,p}` and every
point `z`, `‖continuousValue p x z‖ ≤ ‖continuousValue p‖ * ‖x‖`. -/
theorem norm_continuousValue_apply_le (x : W1p V p) (z : ℝ × ℝ) :
    ‖continuousValue p x z‖ ≤ ‖continuousValue p (V := V)‖ * ‖x‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm _ z).trans ((continuousValue p).le_opNorm x)

end TauCeti.CylinderSobolev

end
