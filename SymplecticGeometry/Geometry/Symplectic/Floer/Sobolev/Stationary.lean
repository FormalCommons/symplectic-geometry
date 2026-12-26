/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI

/-!
# The stationary cylinder operator for multiplication by `i`

Tau Ceti's `TauCeti.Floer.stationaryJetCoeff J S` is the coefficient field of the stationary
cylinder operator `∂ₛ + J_t (∂ₜ - S_t)`. This file writes it, for the almost complex structure of
a complex space, `J_t = i` (`TauCeti.AlmostComplexStructure.ofComplexModule`), as the field
`TauCeti.firstOrderJetCoeff` of `∂ₛ + i ∂ₜ - i • S_t`, with the multiplication by `i` written as
`Complex.I • ContinuousLinearMap.id ℝ F`. It also writes the operator
`TauCeti.Floer.stationaryCylinderOperator` itself for `J_t = i`.

## Main results

* `TauCeti.Floer.stationaryJetCoeff_ofComplexModule`: the stationary field for `J = i`.
* `TauCeti.Floer.stationaryCylinderOperator_ofComplexModule`: for `J = i` the stationary cylinder
  operator is `∂ₛζ + i (∂ₜζ - S_t ζ)`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the operator
  `∂ₛ + J (∂ₜ - S_t)` of a stationary cylinder).
-/

public section

namespace TauCeti.Floer

/-- Tau Ceti's field of the stationary operator `∂ₛ + J (∂ₜ - S_t)` for multiplication by `i` on a
complex space, `J = i`, is the field of `∂ₛ + i ∂ₜ + C` for the term of order zero
`C = -(i • S_t)`. -/
theorem stationaryJetCoeff_ofComplexModule {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ F] (S : ℝ → F →L[ℝ] F) (z : ℝ × ℝ) :
    stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S z =
      firstOrderJetCoeff (Complex.I • ContinuousLinearMap.id ℝ F)
        (-(Complex.I • ContinuousLinearMap.id ℝ F) ∘L S z.2) := by
  rw [stationaryJetCoeff_eq_firstOrderJetCoeff,
    Complex.toContinuousLinearMap_ofComplexModule_eq_I_smul_id]

/-- For the standard structure `J_t = i` of a complex space, the stationary cylinder operator is
`∂ₛζ + i (∂ₜζ - S_t ζ)`. -/
theorem stationaryCylinderOperator_ofComplexModule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (S : ℝ → E →L[ℝ] E) (ζ : ℝ × ℝ → E) (z : ℝ × ℝ) :
    stationaryCylinderOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule E) S ζ z =
      fderiv ℝ ζ z (1, 0) + Complex.I • (fderiv ℝ ζ z (0, 1) - S z.2 (ζ z)) := by
  rw [stationaryCylinderOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
    AlmostComplexStructure.ofComplexModule_apply]

end TauCeti.Floer

end
