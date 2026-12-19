/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv

/-!
# The flat Lie derivative of forms: linearity in the field

Facts about Tau Ceti's Lie derivative of differential forms on a normed space,
`TauCeti.lieDerivFormWithin` and `TauCeti.lieDerivForm`.

It completes their linearity in the vector field. Tau Ceti proves additivity
(`TauCeti.lieDerivFormWithin_add_left`, `TauCeti.lieDerivForm_add_left`); here the Lie
derivative along the zero field vanishes, and a constant multiple of the field gives that
multiple of the Lie derivative, `L_{c V} ω = c L_V ω`. Neither statement asks for any
differentiability, since the derivative of a constant multiple of a field is that multiple of its
derivative (`fderivWithin_const_smul_field`). These proofs follow Tau Ceti's
`VectorField.mlieBracket_const_smul_left_field`.

## Main results

* `TauCeti.lieDerivFormWithin_zero_left`, `TauCeti.lieDerivForm_zero_left`: the Lie derivative
  along the zero field vanishes.
* `TauCeti.lieDerivFormWithin_const_smul_left`, `TauCeti.lieDerivForm_const_smul_left`:
  homogeneity in the field.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Chapter 14
-/

public section

open Set

namespace TauCeti

section LinearInField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {s : Set E} {x : E}

/-- The Lie derivative within a set of a form along the zero vector field vanishes. -/
@[simp]
theorem lieDerivFormWithin_zero_left (ω : E → E [⋀^Fin k]→L[𝕜] F) (s : Set E) (x : E) :
    lieDerivFormWithin 0 ω s x = 0 := by
  simp [lieDerivFormWithin_def, fderivWithin_zero]

/-- The Lie derivative of a form along the zero vector field vanishes. -/
@[simp]
theorem lieDerivForm_zero_left (ω : E → E [⋀^Fin k]→L[𝕜] F) :
    lieDerivForm 0 ω = 0 := by
  rw [← lieDerivFormWithin_univ]
  exact funext (lieDerivFormWithin_zero_left ω univ)

/-- The Lie derivative within a set commutes with constant multiples of the vector field, where
derivatives within the set are unique. -/
@[simp]
theorem lieDerivFormWithin_const_smul_left (c : 𝕜) (V : E → E) (ω : E → E [⋀^Fin k]→L[𝕜] F)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    lieDerivFormWithin (c • V) ω s x = c • lieDerivFormWithin V ω s x := by
  simp only [lieDerivFormWithin_def, fderivWithin_const_smul_field c hs, Pi.smul_apply, map_smul,
    smul_add]

/-- The Lie derivative commutes with constant multiples of the vector field:
`L_{c V} ω = c L_V ω`. -/
@[simp]
theorem lieDerivForm_const_smul_left (c : 𝕜) (V : E → E) (ω : E → E [⋀^Fin k]→L[𝕜] F) :
    lieDerivForm (c • V) ω = c • lieDerivForm V ω := by
  ext x : 1
  simpa only [lieDerivFormWithin_univ, Pi.smul_apply] using
    lieDerivFormWithin_const_smul_left c V ω (uniqueDiffWithinAt_univ (x := x))

end LinearInField

end TauCeti

end
