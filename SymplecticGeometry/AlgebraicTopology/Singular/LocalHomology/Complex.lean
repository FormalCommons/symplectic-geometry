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

end SymplecticGeometry
