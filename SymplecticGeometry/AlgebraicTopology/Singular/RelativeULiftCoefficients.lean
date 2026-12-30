/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars

/-!
# Relative singular homology with universe-lifted ring coefficients

For a ring `R : Type v` and a topological pair `P : TopPair.{max v u}`, the relative singular
homology of `P` with coefficients `ULift.{u} R` can be taken in `ModuleCat R`, with the
`R`-module `ModuleCat.of R (ULift.{u} R)`, or in `ModuleCat (ULift.{u} R)`, over the ring
`ULift.{u} R`. The two agree after restricting scalars along
`(ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R`, with the pair left where it is.
With `R = ℤ` this compares the coefficients `ModuleCat.of ℤ (ULift ℤ)` of integral classes with
the ring `ULift ℤ`.

## Main declarations

* `TopPair.singularHomologyUliftIso R P n`: the isomorphism
  `Hₙ(P; ModuleCat.of R (ULift.{u} R)) ≅ f^* Hₙ(P; ModuleCat.of (ULift.{u} R) (ULift.{u} R))`,
  the change of coefficients `TopPair.singularHomologyCoefficientIso` along Tau Ceti's
  `ModuleCat.restrictScalarsUliftIso`, followed by
  `TopPair.singularHomologyMapCoefficientsIso` for the restriction of scalars.
* `TopPair.singularHomologyUliftIso_hom_eq_restrictScalarsHomologyMap`: its forward map is the
  change of coefficients `SSetPair.restrictScalarsHomologyMap` along
  `ModuleCat.restrictScalarsUliftIso`.
* `TopPair.singularHomologyUliftIso_hom_naturality` and
  `TopPair.singularHomologyUliftIso_inv_naturality`: it is natural in maps of pairs.

The construction and the naturality proofs follow Tau Ceti's `TopCat.singularHomologyUliftIso`
and `TopCat.singularHomologyUliftIso_hom_naturality`, for the singular homology of a space, with
relative singular homology in place of absolute.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u v

namespace TopPair

variable (R : Type v) [Ring R] (P : TopPair.{max v u})

/-- **Relative singular homology with `ULift.{u} R` as an `R`-module agrees with relative singular
homology over the ring `ULift.{u} R`**: for a topological pair `P`, the former is isomorphic in
`ModuleCat R` to the restriction of scalars of the latter along `R →+* ULift.{u} R`. -/
def singularHomologyUliftIso (n : ℕ) :
    P.singularHomology (ModuleCat.of R (ULift.{u} R)) n ≅
      (ModuleCat.restrictScalars
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).obj
        (P.singularHomology (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n) :=
  singularHomologyCoefficientIso
      (ModuleCat.restrictScalarsUliftIso.{u} (R := R) (ULift.{u} R)).symm P n ≪≫
    (P.singularHomologyMapCoefficientsIso
      (ModuleCat.restrictScalars.{max v u}
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
      (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n).symm

/-- The forward map of `TopPair.singularHomologyUliftIso` is the change of coefficients along
the inverse of `ModuleCat.restrictScalarsUliftIso`, followed by the inverse of
`TopPair.singularHomologyMapCoefficientsIso` for the restriction of scalars. -/
theorem singularHomologyUliftIso_hom (n : ℕ) :
    (P.singularHomologyUliftIso R n).hom =
      P.singularHomologyCoefficientMap
          (ModuleCat.restrictScalarsUliftIso.{u} (R := R) (ULift.{u} R)).inv n ≫
        (P.singularHomologyMapCoefficientsIso
          (ModuleCat.restrictScalars.{max v u}
            ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
          (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n).inv := by
  rw [singularHomologyUliftIso, Iso.trans_hom, singularHomologyCoefficientIso_hom, Iso.symm_hom,
    Iso.symm_hom]

/-- The forward map of `TopPair.singularHomologyUliftIso` is the change of coefficients
`SSetPair.restrictScalarsHomologyMap` of the singular simplicial pair of `P` along the inverse of
`ModuleCat.restrictScalarsUliftIso`. -/
theorem singularHomologyUliftIso_hom_eq_restrictScalarsHomologyMap (n : ℕ) :
    (P.singularHomologyUliftIso R n).hom =
      SSetPair.restrictScalarsHomologyMap
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)
        (ModuleCat.restrictScalarsUliftIso.{u} (R := R) (ULift.{u} R)).inv
        (toSSetPair.obj P) n := by
  rw [singularHomologyUliftIso_hom,
    SSetPair.restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    singularHomologyCoefficientMap_def, singularHomologyMapCoefficientsIso_def]

variable {P}

/-- `TopPair.singularHomologyUliftIso` is natural in the topological pair. -/
@[reassoc]
theorem singularHomologyUliftIso_hom_naturality {Q : TopPair.{max v u}} (f : P ⟶ Q) (n : ℕ) :
    TopPair.singularHomologyMap f (ModuleCat.of R (ULift.{u} R)) n ≫
        (Q.singularHomologyUliftIso R n).hom =
      (P.singularHomologyUliftIso R n).hom ≫
        (ModuleCat.restrictScalars
          ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
          (TopPair.singularHomologyMap f (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n) := by
  rw [singularHomologyUliftIso_hom, singularHomologyUliftIso_hom,
    singularHomologyMap_singularHomologyCoefficientMap_assoc, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← singularHomologyMapCoefficientsIso_hom_naturality_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The inverse of `TopPair.singularHomologyUliftIso` is natural in the topological pair. -/
@[reassoc]
theorem singularHomologyUliftIso_inv_naturality {Q : TopPair.{max v u}} (f : P ⟶ Q) (n : ℕ) :
    (ModuleCat.restrictScalars
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
        (TopPair.singularHomologyMap f (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n) ≫
      (Q.singularHomologyUliftIso R n).inv =
    (P.singularHomologyUliftIso R n).inv ≫
      TopPair.singularHomologyMap f (ModuleCat.of R (ULift.{u} R)) n := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (singularHomologyUliftIso_hom_naturality R f n).symm

end TopPair

end
