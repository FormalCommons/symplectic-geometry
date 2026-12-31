/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Complex.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Complex.ULift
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

The same holds for the complex line lifted to an arbitrary universe, `ULift.{u} ℂ`, oriented by
`Complex.orientation` carried along `ContinuousLinearEquiv.ulift`, with radial projection onto
`ULift Circle` and `Circle.uliftSingularHomologyOneIso` in place of radial projection onto `Circle`
and `Circle.singularHomologyOneIso`
(`SymplecticGeometry.eq_zsmul_localOrientation_ulift_complexOrientation`).

## Main results

* `SymplecticGeometry.singularKronecker_modelThomGenerator_complexOrientation`: the Kronecker
  pairing of the Thom generator of `ℂ` with a class of `H₂(ℂ, ℂ ∖ {0}; ℤ)` is the integer that the
  connecting morphism and radial projection give that class.
* `SymplecticGeometry.singularKronecker_modelThomGenerator_ulift_complexOrientation`: the same
  for `ULift.{u} ℂ`.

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

universe u

/-- **The Thom generator of `ULift ℂ` pairs with a local class to its degree.** Orient
`ULift.{u} ℂ` by `Complex.orientation` carried along `ContinuousLinearEquiv.ulift`, and let `x` be
a class of `H₂(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` that the connecting morphism of the pair, followed by
radial projection `z ↦ ⟨Circle.radialProjection z.down⟩` onto `ULift Circle` and
`Circle.uliftSingularHomologyOneIso`, sends to `k`. Then the generator of
`H²(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` selected by this orientation pairs with `x` to `k`. -/
theorem singularKronecker_modelThomGenerator_ulift_complexOrientation
    (x : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 : ModuleCat.{u} ℤ)) (k : ℤ)
    (hx : ((Circle.uliftSingularHomologyOneIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ))).hom
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ⟨fun z ↦ ⟨Circle.radialProjection
            ⟨z.val.down, fun h ↦ z.property (ULift.ext h)⟩⟩, by fun_prop⟩ :
          (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).snd ⟶
            TopCat.of (ULift.{u} Circle))
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 1 rfl x))).down = k) :
    (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularKronecker ℤ 2
      ((Complex.orientation.map (Fin 2)
        (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv).modelThomGenerator
          (finrank_ulift.trans Complex.finrank_real_complex))).hom x).down = k := by
  rw [eq_zsmul_localOrientation_ulift_complexOrientation x k hx,
    Orientation.modelThomGenerator_eq_localCohomologyClass]
  exact Orientation.kronecker_localCohomologyClass_zsmul _
    (finrank_ulift.trans Complex.finrank_real_complex) k

end SymplecticGeometry
