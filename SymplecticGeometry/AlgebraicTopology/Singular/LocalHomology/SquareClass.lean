/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.CoordinateClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients

/-!
# The triangulated square in the local homology of `ℂ` at the origin

This file defines the map of pairs `SymplecticGeometry.squareToComplZero` from `(I², ∂I²)` to
`(ℂ, ℂ ∖ {0})`, `y ↦ (2 y₀ - 1) + (2 y₁ - 1) i`: Tau Ceti's affine map
`TauCeti.cubeBoundaryPairToComplZero 2` of the square onto `[-1, 1]²`, followed by the reading
`x ↦ x₀ + x₁ i` of the Euclidean plane as `ℂ` (`TauCeti.euclideanULiftComplexEquiv`). It computes
the image under this map of the coordinate cube class `TauCeti.coordinateCubeClass k 1`, the class
of the positive ordered triangulation `TauCeti.SingularCube.orderedChain` of the identity square:
it is the **negative** of the generator of `H₂(ℂ, ℂ ∖ {0}; k)` selected by `Complex.orientation`.

The map preserves orientation, so classically the image would be `+` the generator. The minus
sign is Tau Ceti's orientation convention: in the plane, the local orientation it selects is minus
the class of the positively oriented standard simplex
(`TopPair.relClass_fullSimplex_eq_neg_euclideanSpace`; `ERRATA.md`, *Real first Chern classes are
Chern–Weil de Rham classes*). In the proof it shows up as the factor `(-1) ^ 3` between the
coordinate cube class of `I²` and the selected generator of `H₂(I², ∂I²; k)`
(`TauCeti.singularHomologyCubeBoundaryPairIso_inv_apply_one`); the affine map carries that
generator to the standard generator of the Euclidean plane
(`singularHomologyCubeBoundaryPairIso_inv_comp_singularHomologyMap_cubeBoundaryPairToComplZero`),
which is the generator of `Complex.orientation` read in `ℂ`
(`TauCeti.localHomologyIso_complexOrientation_inv`). The pointwise description of the map follows
the private lemma `ofSubsetMap_squareAffine` of Tau Ceti's
`TauCeti.Geometry.Manifold.Instances.OnePoint.FundamentalClass`, and the change of coefficients
from `ULift ℤ` to `ℤ` follows the private lemma
`uliftIntSingularHomologyIso_hom_complexHomologicalOrientation_zero` of the same file.

## Main definitions

* `SymplecticGeometry.squareToComplZero`: the map of pairs `y ↦ (2 y₀ - 1) + (2 y₁ - 1) i` from
  `(I², ∂I²)` to `(ℂ, ℂ ∖ {0})`.

## Main results

* `SymplecticGeometry.squareToComplZero_fst_apply`: its value at a point of the square.
* `SymplecticGeometry.singularHomologyMap_squareToComplZero_coordinateCubeClass`: over any ring
  `k`, it carries the coordinate cube class to minus the generator of `H₂(ℂ, ℂ ∖ {0}; k)`
  selected by `Complex.orientation`.
* `SymplecticGeometry.singularHomologyMap_squareToComplZero_coordinateCubeClass_int`: with integer
  coefficients, the image is minus the local orientation
  `Complex.orientation.localOrientation`, read with coefficients `ℤ`; this is the local
  orientation `TauCeti.complexHomologicalOrientation ℂ 0` of `ℂ` as a complex manifold
  (`TauCeti.complexHomologicalOrientation_complex_zero`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3: local orientations of
  a manifold.
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SymplecticGeometry

/-- The map of pairs `(I², ∂I²) ⟶ (ℂ, ℂ ∖ {0})`, `y ↦ (2 y₀ - 1) + (2 y₁ - 1) i`
(`SymplecticGeometry.squareToComplZero_fst_apply`): the affine map
`TauCeti.cubeBoundaryPairToComplZero 2` of the square onto `[-1, 1]²`, read in `ℂ` through
`x ↦ x₀ + x₁ i`. -/
def squareToComplZero : cubeBoundaryPair.{0} 2 ⟶ TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)) :=
  cubeBoundaryPairToComplZero.{0} 2 ≫ euclideanULiftComplexEquiv.{0}.complZeroPairIso.hom

theorem squareToComplZero_def :
    squareToComplZero =
      cubeBoundaryPairToComplZero.{0} 2 ≫ euclideanULiftComplexEquiv.{0}.complZeroPairIso.hom :=
  (rfl)

/-- `SymplecticGeometry.squareToComplZero` sends `y` to `(2 y₀ - 1) + (2 y₁ - 1) i`. -/
theorem squareToComplZero_fst_apply (y : (cubeBoundaryPair.{0} 2).fst) :
    (TopPair.Hom.fst squareToComplZero y : ℂ) =
      ((2 * (y.down 0 : ℝ) - 1 : ℝ) : ℂ) + ((2 * (y.down 1 : ℝ) - 1 : ℝ) : ℂ) * Complex.I := by
  simp only [squareToComplZero_def, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  -- The point of `[-1, 1]²` is typed in the ambient space of the pair, which is the Euclidean
  -- plane only after unfolding `TopPair.ofSubset`; `rw` does not match through this unfolding.
  erw [ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply, euclideanULiftComplexEquiv_apply,
    cubeBoundaryPairToComplZero_fst_apply_ofLp, cubeBoundaryPairToComplZero_fst_apply_ofLp]

/-- **The triangulated square at the centre is minus the complex orientation.** Over any ring `k`,
the map of pairs `y ↦ (2 y₀ - 1) + (2 y₁ - 1) i` from `(I², ∂I²)` to `(ℂ, ℂ ∖ {0})` carries the
coordinate cube class `TauCeti.coordinateCubeClass k 1`, the class of the positive ordered
triangulation of the identity square, to the negative of the generator of `H₂(ℂ, ℂ ∖ {0}; k)`
selected by `Complex.orientation`. The map preserves orientation; the minus sign is Tau Ceti's
orientation convention, under which the local orientation of the plane is minus the class of the
positively oriented standard simplex (`TopPair.relClass_fullSimplex_eq_neg_euclideanSpace`; see
`ERRATA.md`, *Real first Chern classes are Chern–Weil de Rham classes*). -/
theorem singularHomologyMap_squareToComplZero_coordinateCubeClass (k : Type) [Ring k] :
    TopPair.singularHomologyMap squareToComplZero (ModuleCat.of k k) 2 (coordinateCubeClass k 1) =
      -(Complex.orientation.localHomologyIso (ModuleCat.of k k) Complex.finrank_real_complex).inv
        (1 : k) := by
  -- The selected generator of `H₂(I², ∂I²; k)` is `(-1) ^ 3` times the coordinate cube class.
  have hgen := singularHomologyCubeBoundaryPairIso_inv_apply_one k 1
  norm_num at hgen
  rw [localHomologyIso_complexOrientation_inv,
    ← singularHomologyCubeBoundaryPairIso_inv_comp_singularHomologyMap_cubeBoundaryPairToComplZero,
    Category.assoc, ← TopPair.singularHomologyMap_comp, ← squareToComplZero_def,
    ConcreteCategory.comp_apply, hgen, map_neg, neg_neg]

/-- **The triangulated square at the centre, with integer coefficients.** The map of pairs
`y ↦ (2 y₀ - 1) + (2 y₁ - 1) i` from `(I², ∂I²)` to `(ℂ, ℂ ∖ {0})` carries the integral
coordinate cube class `TauCeti.coordinateCubeClass ℤ 1` to the negative of the local orientation
of `ℂ` at `0` selected by `Complex.orientation`, read with coefficients `ℤ`. By
`TauCeti.complexHomologicalOrientation_complex_zero`, that local orientation is the one of `ℂ` as
a complex manifold. -/
theorem singularHomologyMap_squareToComplZero_coordinateCubeClass_int :
    TopPair.singularHomologyMap squareToComplZero (ModuleCat.of ℤ ℤ) 2 (coordinateCubeClass ℤ 1) =
      (TopPair.uliftIntSingularHomologyIso _ 2).hom
        (-(Complex.orientation.localOrientation Complex.finrank_real_complex).val) := by
  rw [singularHomologyMap_squareToComplZero_coordinateCubeClass, map_neg,
    ← Orientation.localHomologyIso_inv_one, TopPair.uliftIntSingularHomologyIso_hom,
    ← ConcreteCategory.comp_apply, Orientation.localHomologyIso_inv_coefficient_naturality,
    ConcreteCategory.comp_apply, uliftIntIso_hom_apply, ULift.one_down]

end SymplecticGeometry

end
