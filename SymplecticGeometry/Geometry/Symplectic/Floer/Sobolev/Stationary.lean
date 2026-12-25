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
`Complex.I • ContinuousLinearMap.id ℝ F`.

## Main results

* `TauCeti.Floer.stationaryJetCoeff_ofComplexModule`: the stationary field for `J = i`.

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

end TauCeti.Floer

end
