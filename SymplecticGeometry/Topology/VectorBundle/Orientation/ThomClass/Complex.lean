/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Complex.Basic
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass.Basic

/-!
# The Thom generator of `ℂ` on local homology

The generator `Complex.orientation.modelThomGenerator Complex.finrank_real_complex` of
`H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the standard orientation of `ℂ` pairs with a class `x` of
`H₂(ℂ, ℂ ∖ {0}; ℤ)` to the integer `k` that the connecting morphism of `(ℂ, ℂ ∖ {0})`, followed
by radial projection onto `Circle` and `Circle.singularHomologyOneIso`, gives `x`. Indeed `x` is
`k` times the local orientation selected by `Complex.orientation`
(`SymplecticGeometry.eq_zsmul_localOrientation_complexOrientation`), and the generator is
Tau Ceti's `Orientation.localCohomologyClass`
(`Orientation.modelThomGenerator_eq_localCohomologyClass`),
which pairs to `c` with `c` times that local orientation
(`Orientation.kronecker_localCohomologyClass_zsmul`).

## Main results

* `SymplecticGeometry.singularKronecker_modelThomGenerator_complexOrientation`: the Kronecker
  pairing of the Thom generator of `ℂ` with a class of `H₂(ℂ, ℂ ∖ {0}; ℤ)` is the integer that the
  connecting morphism and radial projection give that class.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3: local orientations of
  a manifold.
-/

public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology

namespace SymplecticGeometry

/-- **The Thom generator of `ℂ` pairs with a local class to its degree.** Let `x` be a class of
`H₂(ℂ, ℂ ∖ {0}; ℤ)` that the connecting morphism of the pair `(ℂ, ℂ ∖ {0})`, followed by radial
projection onto `Circle` and `Circle.singularHomologyOneIso`, sends to `k`. Then the generator of
`H²(ℂ, ℂ ∖ {0}; ℤ)` selected by `Complex.orientation` pairs with `x` to `k`. -/
theorem singularKronecker_modelThomGenerator_complexOrientation
    (x : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 : ModuleCat.{0} ℤ)) (k : ℤ)
    (hx : ((Circle.singularHomologyOneIso (ModuleCat.of ℤ (ULift.{0} ℤ))).hom
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom Circle.radialProjection)
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 1 rfl x))).down = k) :
    (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker ℤ 2
      (Complex.orientation.modelThomGenerator Complex.finrank_real_complex)).hom x).down = k := by
  rw [eq_zsmul_localOrientation_complexOrientation x k hx,
    Orientation.modelThomGenerator_eq_localCohomologyClass]
  exact Complex.orientation.kronecker_localCohomologyClass_zsmul Complex.finrank_real_complex k

end SymplecticGeometry
