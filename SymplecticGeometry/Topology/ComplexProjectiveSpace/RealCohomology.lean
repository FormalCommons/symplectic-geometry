/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Mathlib.Analysis.Complex.Basic
public import SymplecticGeometry.Topology.Algebra.Projectivization
import TauCeti.Algebra.Category.ModuleCat.Injective.Divisible
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralChains
import SymplecticGeometry.Topology.ComplexProjectiveSpace.SecondHomology
import TauCeti.AlgebraicTopology.Cohomology.IntegralCup

/-!
# Linear embeddings of complex projective spaces on real second cohomology

Let `f : V →ₗ[ℂ] W` be an injective linear map of finite-dimensional complex normed spaces with
`finrank ℂ V ≥ 2`, and let `g : ℙ ℂ V → ℙ ℂ W` be the induced map. This file shows that `g`
induces an injection on second cohomology with real coefficients. For `finrank ℂ V = 2` this
says that restricting to a projective line is injective on `H²(ℙ ℂ W; ℝ)`.

## Main results

* `Projectivization.injective_singularCohomologyMap_map_real`: `g^*` is injective on
  `H²(-; ℝ)`, the cohomology of real chains with real values.

## Proof

The map `g` is a bijection on integral second homology
(`Projectivization.bijective_singularHomologyMap_map_two`), hence also on homology with the
coefficients `ULift ℤ` of integral chains, through Tau Ceti's `TauCeti.integralCoeffIso`. As
`ℝ` is a divisible, hence injective, abelian group (Tau Ceti's
`ModuleCat.injective_of_isDivisibleBy`), a map that is onto integral homology in some degree is
injective on real cohomology in that degree (`TopCat.injective_singularCohomologyMap_of_surjective`,
from the universal coefficient theorem).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (the cellular homology
  of complex projective space) and Section 3.1 (the universal coefficient theorem).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Module
open scoped LinearAlgebra.Projectivization MonoidalCategory

namespace Projectivization

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {n : ℕ}

/-- An injective linear map `f : V →ₗ[ℂ] W` with `finrank ℂ V = n + 1` and `n ≠ 0` induces an
injective map `H²(ℙ ℂ W; ℝ) → H²(ℙ ℂ V; ℝ)` on second singular cohomology with real
coefficients. For `finrank ℂ V = 2`, restriction to a projective line is injective on
`H²(-; ℝ)`. -/
theorem injective_singularCohomologyMap_map_real (f : V →ₗ[ℂ] W) (hf : Function.Injective f)
    (hV : finrank ℂ V = n + 1) (hn : n ≠ 0) :
    Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
      (M := ModuleCat.of ℝ ℝ) (TopCat.ofHom (mapContinuousMap f hf)) 2) := by
  refine TopCat.injective_singularCohomologyMap_of_surjective ℝ _ 2 ?_
  -- Homology with the coefficients `ULift ℤ` of integral chains is homology with coefficients
  -- `ℤ`, naturally in the space, so the map is onto it too.
  let E := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso TauCeti.integralCoeffIso
  have h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (mapContinuousMap f hf)) =
        (E.app _).hom ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom (mapContinuousMap f hf)) ≫ (E.app _).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact E.hom.naturality _
  rw [h]
  exact ((ConcreteCategory.bijective_of_isIso (E.app _).inv).2.comp
    (bijective_singularHomologyMap_map_two f hf hV hn).2).comp
      (ConcreteCategory.bijective_of_isIso (E.app _).hom).2

end Projectivization
