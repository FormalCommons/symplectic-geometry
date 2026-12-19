/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Theorem

/-!
# The de Rham homomorphism on constant classes

In degree zero, the de Rham homomorphism `TauCeti.deRhamHom I M 0 : H⁰_dR(M) → H⁰(M; ℝ)` sends
the class `TauCeti.deRhamCohomology.const I M r` of the constant function `r` to `r` times the
unit class `TopCat.singularCohomologyZeroOne` (`TauCeti.deRhamHom_const`); in particular the class
of the constant function `1` goes to the unit (`TauCeti.deRhamHom_const_one`).

## Proof

A degree-zero singular class is determined by its values at points
(`TauCeti.singularCohomologyZero_ext`). The de Rham homomorphism preserves these values
(`TauCeti.singularCohomologyZeroEval_deRhamHom`), the constant class takes the value `r`
everywhere (`TauCeti.deRhamCohomology.deRhamCohomologyZeroEquiv_const`), and the unit takes the
value `1` (`TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne`).

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Chapter 18.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

/-- The de Rham homomorphism sends the degree-zero class of the constant function `r` to `r`
times the unit class of `H⁰(M; ℝ)`. -/
@[simp]
theorem deRhamHom_const (r : ℝ) :
    deRhamHom I M 0 (deRhamCohomology.const I M r) =
      r • TopCat.singularCohomologyZeroOne (TopCat.of M) :=
  singularCohomologyZero_ext fun x ↦ by
    rw [singularCohomologyZeroEval_deRhamHom, deRhamCohomology.deRhamCohomologyZeroEquiv_const,
      map_smul, singularCohomologyZeroEval_singularCohomologyZeroOne, smul_eq_mul, mul_one,
      LocallyConstant.coe_const, Function.const_apply]

/-- The de Rham homomorphism sends the degree-zero class of the constant function `1` to the
unit class of `H⁰(M; ℝ)`. -/
theorem deRhamHom_const_one :
    deRhamHom I M 0 (deRhamCohomology.const I M 1) =
      TopCat.singularCohomologyZeroOne (TopCat.of M) := by
  rw [deRhamHom_const, one_smul]

end TauCeti

end
