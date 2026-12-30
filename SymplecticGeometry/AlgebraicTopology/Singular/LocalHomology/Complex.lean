/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import SymplecticGeometry.Analysis.Complex.RadialProjection
public import TauCeti.AlgebraicTopology.Singular.Circle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Plane

/-!
# The local homology of `ℂ` at the origin

The connecting morphism of the pair `(ℂ, ℂ ∖ {0})` followed by radial projection
(`Circle.radialProjection`) sends the local orientation of `ℂ` at `0` that `Complex.orientation`
selects, a generator of `H₂(ℂ, ℂ ∖ {0}; ℤ)`, to the generator of `Circle.singularHomologyOneIso`.
This is the case `p = 0`, `φ = id` of the description of the oriented local homology isomorphism
of a plane through `Circle`
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_radialProjection`). Tau
Ceti's `TauCeti.complexHomologicalOrientation_complex_zero` identifies this local orientation with
the one of `ℂ` as a complex manifold, `TauCeti.complexHomologicalOrientation ℂ 0`.

## Main results

* `SymplecticGeometry.singularHomologyOneIso_singularHomologyδ_localOrientation_complexOrientation`:
  the connecting morphism of `(ℂ, ℂ ∖ {0})`, followed by radial projection onto `Circle`, sends the
  local orientation selected by `Complex.orientation` to `1` in `H₁(Circle; ℤ) ≅ ℤ`.
* `SymplecticGeometry.eq_zsmul_localOrientation_complexOrientation`: since that composite is
  the oriented local homology isomorphism `H₂(ℂ, ℂ ∖ {0}; ℤ) ≅ ℤ` of the identity chart, a class
  that it sends to `k` is `k` times this local orientation.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3: local orientations of
  a manifold.
-/

public section

noncomputable section

open CategoryTheory Metric TauCeti AlgebraicTopology

namespace SymplecticGeometry

/-- **The local orientation of `ℂ` generates `H₁(S¹)`.** The connecting morphism of the pair
`(ℂ, ℂ ∖ {0})`, followed by radial projection `z ↦ z / |z|` onto `Circle`
(`Circle.radialProjection`), sends the local orientation of `ℂ` at the origin selected by
`Complex.orientation` to the class that is `1` in `H₁(Circle; ℤ) ≅ ℤ`
(`Circle.singularHomologyOneIso`). -/
theorem singularHomologyOneIso_singularHomologyδ_localOrientation_complexOrientation :
    (Circle.singularHomologyOneIso (ModuleCat.of ℤ (ULift.{0} ℤ))).hom
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom Circle.radialProjection)
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 1 rfl
          (Complex.orientation.localOrientation Complex.finrank_real_complex).val)) = 1 := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  set e := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl ℂ)
    (x := (0 : ℂ)) (by simp) (n := 1) Complex.orientation Complex.finrank_real_complex
  have he := singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_radialProjection R
    Complex.orientation Complex.finrank_real_complex 0 (LinearIsometryEquiv.refl ℝ ℂ)
    (by simp)
  rw [Circle.radialProjectionAt_refl_zero] at he
  have h1 := ConcreteCategory.congr_hom he (e.inv 1)
  rw [Iso.inv_hom_id_apply, ConcreteCategory.comp_apply] at h1
  rw [Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl,
    OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  -- The two sides differ in how the subspace of the pair is written, as `(ofSubset {0}ᶜ).snd`
  -- or as the source `{0}ᶜ` of radial projection, so `ConcreteCategory.comp_apply` cannot
  -- rewrite the last composite.
  exact h1.symm

/-- **A class of the local homology of `ℂ` is its degree times the local orientation.** Let `x` be
a class of `H₂(ℂ, ℂ ∖ {0}; ℤ)` that the connecting morphism of the pair `(ℂ, ℂ ∖ {0})`, followed by
radial projection onto `Circle` and `Circle.singularHomologyOneIso`, sends to `k`. Then `x` is `k`
times the local orientation of `ℂ` at the origin selected by `Complex.orientation`. -/
theorem eq_zsmul_localOrientation_complexOrientation
    (x : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 : ModuleCat.{0} ℤ)) (k : ℤ)
    (hx : ((Circle.singularHomologyOneIso (ModuleCat.of ℤ (ULift.{0} ℤ))).hom
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom Circle.radialProjection)
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 1 rfl x))).down = k) :
    x = k • (Complex.orientation.localOrientation Complex.finrank_real_complex).val := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  set e := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl ℂ)
    (x := (0 : ℂ)) (by simp) (n := 1) Complex.orientation Complex.finrank_real_complex
  have he := singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_radialProjection R
    Complex.orientation Complex.finrank_real_complex 0 (LinearIsometryEquiv.refl ℝ ℂ)
    (by simp)
  rw [Circle.radialProjectionAt_refl_zero] at he
  -- The oriented local homology isomorphism of the identity chart is the composite of `hx`.
  have hcomp (y) : e.hom y = (Circle.singularHomologyOneIso R).hom
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
        (TopCat.ofHom Circle.radialProjection)
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomologyδ R 2 1 rfl y)) :=
    ConcreteCategory.congr_hom he y
  have hlo := singularHomologyOneIso_singularHomologyδ_localOrientation_complexOrientation
  rw [← hcomp] at hx hlo
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  rw [map_zsmul, hlo]
  ext
  rw [hx, ULift.smul_down, ULift.one_down, smul_eq_mul, mul_one]

end SymplecticGeometry
