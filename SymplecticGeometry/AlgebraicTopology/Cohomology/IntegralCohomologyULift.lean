/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Category.ModuleCat.ULiftTensor
public import SymplecticGeometry.AlgebraicTopology.Cohomology.ChangeOfValues
public import SymplecticGeometry.AlgebraicTopology.Cohomology.LinearCongr
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.CategoryTheory.Linear.Int
import all TauCeti.AlgebraicTopology.Cohomology.IntegralCup

/-!
# Integral cohomology with values in `ULift ℤ`

Tau Ceti writes the Euler class of a complex vector bundle (`TauCeti.complexEulerClass`) in
singular cohomology with chain coefficients and cochain values both `ULift ℤ`, while its integral
cohomology `TopCat.integralCohomology` and integral cup product `TopCat.integralCup` take cochain
values in `ℤ`. This file identifies the two.

The change of cochain values `TopCat.singularCohomologyValueIso` along
`TauCeti.uliftIntIso : ULift ℤ ≅ ℤ` gives
`TopCat.uliftIntegralCohomologyIso X n : Hⁿ(X; ULift ℤ) ≅ Hⁿ(X; ℤ)`. Since `uliftIntIso` is Tau
Ceti's `TauCeti.integralCoeffIso` (`TauCeti.integralCoeffIso_eq_uliftIntIso`), Tau Ceti's
`TopCat.singularCohomologyValueMap_integralCoeffIso_hom_singularCup`
(`TauCeti/AlgebraicTopology/Cohomology/IntegralCup/ULift.lean`) says that this isomorphism
carries the cup product with values in `ULift ℤ` to the integral cup product
(`TopCat.uliftIntegralCohomologyIso_singularCup`).

Singular cohomology with chain coefficients and cochain values `ℤ`, in the form that
`TopCat.lerayHirsch` takes for `k = ℤ`, is also identified with integral cohomology, by
Tau Ceti's `TopCat.integralCohomologyEquiv`, whose inverse this file uses. The two differ in two
ways: the chain coefficients are `ℤ` rather than `ULift ℤ`, changed along
`TauCeti.integralCoeffIso`; and the former uses the structure of `ModuleCat ℤ` as a linear
category over the commutative ring `ℤ`, the latter the structure that every preadditive category
has over `ℤ`. These two structures are not definitionally equal, but they are equal
(`CategoryTheory.Linear.subsingletonInt`), and the identification transports classes along that
equality, by `TopCat.singularCohomologyLinearCongr` (`LinearCongr.lean`). Tau Ceti gives the
equivalence with its value (`TopCat.integralCohomologyEquiv_apply`), its naturality, its
Kronecker pairings and its compatibility with cup products
(`TopCat.integralCohomologyEquiv_integralCup`); this file reads its values and those of its
inverse through `TopCat.singularCohomologyLinearCongr`, and adds the naturality of its inverse and
an external cup product read through that inverse. The Kronecker pairing of the unit class is read
off Tau Ceti's definition of `TopCat.integralCohomologyOne`, which is why the file imports all of
`TauCeti.AlgebraicTopology.Cohomology.IntegralCup`.

## Main definitions

* `TopCat.uliftIntegralCohomologyIso`: the isomorphism `Hⁿ(X; ULift ℤ) ≅ Hⁿ(X; ℤ)`.

## Main results

* `TauCeti.integralCoeffComul_eq_uliftTensorSelfIso_inv`: the diagonal of `ULift ℤ` is the
  inverse of its multiplication.
* `TauCeti.integralCoeffIso_eq_uliftIntIso`: Tau Ceti's isomorphisms `TauCeti.integralCoeffIso`
  and `TauCeti.uliftIntIso` are equal.
* `TauCeti.integralCoeffIso_inv_eq_one_ulift`: the inverse of `TauCeti.integralCoeffIso` is the
  unit of the monoid object `ULift ℤ` (`ModuleCat.one_ulift`).
* `TopCat.uliftIntegralCohomologyIso_naturality`: `TopCat.uliftIntegralCohomologyIso` commutes
  with the maps induced by continuous maps; `TopCat.uliftIntegralCohomologyIso_naturality_apply`
  states it on a class.
* `TopCat.uliftIntegralCohomologyIso_singularCup`: `TopCat.uliftIntegralCohomologyIso` carries the
  cup product with values in `ULift ℤ` to `TopCat.integralCup`.
* `TopCat.uliftIntegralCohomologyEquiv_apply_eq_integralCohomologyEquiv`: Tau Ceti's
  `TopCat.uliftIntegralCohomologyEquiv` is `TopCat.uliftIntegralCohomologyIso` followed by
  `TopCat.integralCohomologyEquiv`.
* `TopCat.singularKronecker_uliftIntegralCohomologyIso_hom` and
  `TopCat.singularKronecker_integralCohomologyOne`: Kronecker pairings after
  `TopCat.uliftIntegralCohomologyIso`, and that of the unit class with zeroth homology;
  `TauCeti.singularHomology₀Section_singularKronecker_integralCohomologyOne_apply`: the unit class
  takes the value `1` at every point.
* `TopCat.integralCohomologyEquiv_apply_eq_linearCongr` and
  `TopCat.integralCohomologyEquiv_symm_apply`: the
  values of Tau Ceti's `TopCat.integralCohomologyEquiv` and of its inverse.
* `TopCat.integralCohomologyEquiv_symm_naturality`: the inverse of
  `TopCat.integralCohomologyEquiv` commutes with pull-backs;
  `TopCat.integralCohomologyEquiv_symm_singularCup_fst_snd`: it carries an external cup product
  `pr₁^* a ⌣ pr₂^* c` on `X × Y` to `TopCat.integralCup`, by Tau Ceti's
  `TopCat.integralCohomologyEquiv_integralCup`.
* `TopCat.bijective_integralCup_integralCohomologyEquiv_symm_iff`: cup product with a class is
  bijective in integral cohomology exactly when it is with coefficients `ℤ`.
* `TopCat.bijective_zsmul_integralCohomologyOne`: on a path-connected space, `m ↦ m • 1` is a
  bijection from `ℤ` onto `H⁰(X; ℤ)`, by Tau Ceti's `TauCeti.singularCohomologyZeroEvalEquiv`
  and `TopCat.integralCohomologyEquiv_integralCohomologyOne`, which says that the equivalence
  sends the unit class to the unit class.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Sections 3.1 and 3.2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj HomologicalComplex

namespace TauCeti

/-- The diagonal `n ↦ n (1 ⊗ 1)` of the integral chain coefficients `ULift ℤ` is the inverse of
their multiplication `ModuleCat.uliftTensorSelfIso ℤ`. -/
theorem integralCoeffComul_eq_uliftTensorSelfIso_inv :
    integralCoeffComul = (ModuleCat.uliftTensorSelfIso ℤ).inv := by
  ext a
  rw [integralCoeffComul_apply, ModuleCat.uliftTensorSelfIso_inv_apply,
    ← TensorProduct.tmul_smul]
  congr 1
  ext
  simp

/-- Tau Ceti's two isomorphisms `ULift ℤ ≅ ℤ`, `TauCeti.integralCoeffIso` (the chain coefficients
of integral cohomology) and `TauCeti.uliftIntIso`, are equal: both send `⟨n⟩` to `n`. -/
theorem integralCoeffIso_eq_uliftIntIso : integralCoeffIso = uliftIntIso :=
  Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (integralCoeffIso_hom_apply x).trans (uliftIntIso_hom_apply x).symm))

/-- The inverse of `TauCeti.integralCoeffIso` is the unit `η` of the monoid object `ULift ℤ` of
`ModuleCat ℤ`, the map `n ↦ ⟨n⟩`. -/
theorem integralCoeffIso_inv_eq_one_ulift :
    integralCoeffIso.inv = η[ModuleCat.of ℤ (ULift.{0} ℤ)] := by
  rw [ModuleCat.one_ulift]
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ integralCoeffIso_inv_apply x)

end TauCeti

namespace TopCat

section ULift

open TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable (X : TopCat.{0})

/-- The isomorphism `Hⁿ(X; ULift ℤ) ≅ Hⁿ(X; ℤ)` from singular cohomology with chain coefficients
and cochain values `ULift ℤ`, the convention of `TauCeti.complexEulerClass`, to the integral
cohomology `TopCat.integralCohomology`: the change of cochain values along
`TauCeti.uliftIntIso : ULift ℤ ≅ ℤ`. -/
def uliftIntegralCohomologyIso (n : ℕ) :
    X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≅
      X.integralCohomology n :=
  X.singularCohomologyValueIso ℤ uliftIntIso n

theorem uliftIntegralCohomologyIso_hom (n : ℕ) :
    (X.uliftIntegralCohomologyIso n).hom = X.singularCohomologyValueMap ℤ uliftIntIso.hom n :=
  X.singularCohomologyValueIso_hom ℤ uliftIntIso n

theorem uliftIntegralCohomologyIso_inv (n : ℕ) :
    (X.uliftIntegralCohomologyIso n).inv = X.singularCohomologyValueMap ℤ uliftIntIso.inv n :=
  X.singularCohomologyValueIso_inv ℤ uliftIntIso n

/-- `TopCat.uliftIntegralCohomologyIso` sends the class of a cocycle `a` with values in `ULift ℤ`
to the class of the integral cocycle `a ≫ uliftIntIso.hom`, that is, `σ ↦ (a σ).down`
(`ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply`, `TauCeti.uliftIntIso_hom_apply`). -/
theorem uliftIntegralCohomologyIso_hom_homologyπ (n : ℕ)
    (a : (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ))).cycles n) :
    (X.uliftIntegralCohomologyIso n).hom
        ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ n a) =
      (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ)).homologyπ n
        (cyclesMap (((toSSet.obj X).chainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ uliftIntIso.hom) n a) := by
  rw [uliftIntegralCohomologyIso_hom]
  exact ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply (k := ℤ) _ _ n a

/-- **Naturality of `TopCat.uliftIntegralCohomologyIso`**: it commutes with the maps induced by a
continuous map `f : X ⟶ Y`. Its form applied to a class is
`TopCat.uliftIntegralCohomologyIso_naturality_apply`. -/
@[reassoc, elementwise]
theorem uliftIntegralCohomologyIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    TopCat.singularCohomologyMap f n ≫ (X.uliftIntegralCohomologyIso n).hom =
      (Y.uliftIntegralCohomologyIso n).hom ≫ TopCat.singularCohomologyMap f n := by
  rw [uliftIntegralCohomologyIso_hom, uliftIntegralCohomologyIso_hom]
  exact singularCohomologyValueMap_naturality f ℤ _ n

/-- **`TopCat.uliftIntegralCohomologyIso` carries cup products to cup products**: the cup product
with values in `ULift ℤ`, along the multiplication `ModuleCat.uliftTensorSelfIso ℤ` and its
inverse, is carried to the integral cup product `TopCat.integralCup`. This is Tau Ceti's
`TopCat.singularCohomologyValueMap_integralCoeffIso_hom_singularCup`, read through
`TopCat.uliftIntegralCohomologyIso`. -/
theorem uliftIntegralCohomologyIso_singularCup (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) q) :
    (X.uliftIntegralCohomologyIso n).hom
        (X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
          p q n h a b) =
      X.integralCup p q n h ((X.uliftIntegralCohomologyIso p).hom a)
        ((X.uliftIntegralCohomologyIso q).hom b) := by
  simp only [uliftIntegralCohomologyIso_hom, ← integralCoeffIso_eq_uliftIntIso]
  exact X.singularCohomologyValueMap_integralCoeffIso_hom_singularCup p q n h a b

/-- Tau Ceti's `TopCat.uliftIntegralCohomologyEquiv`, which reads a class with values in
`ULift ℤ` in unit coefficients, is `TopCat.uliftIntegralCohomologyIso` followed by
`TopCat.integralCohomologyEquiv`. -/
theorem uliftIntegralCohomologyEquiv_apply_eq_integralCohomologyEquiv (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    X.uliftIntegralCohomologyEquiv n a =
      X.integralCohomologyEquiv n ((X.uliftIntegralCohomologyIso n).hom a) := by
  rw [uliftIntegralCohomologyEquiv_apply, uliftIntegralCohomologyIso_hom,
    integralCoeffIso_eq_uliftIntIso]

/-- The Kronecker pairing of the image of a class `a` under `TopCat.uliftIntegralCohomologyIso` is
the Kronecker pairing of `a` followed by `TauCeti.uliftIntIso : ULift ℤ ≅ ℤ`. -/
@[reassoc]
theorem singularKronecker_uliftIntegralCohomologyIso_hom (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    X.singularKronecker ℤ n ((X.uliftIntegralCohomologyIso n).hom a) =
      X.singularKronecker ℤ n a ≫ uliftIntIso.hom := by
  rw [uliftIntegralCohomologyIso_hom]
  exact singularKronecker_coefficient_naturality X ℤ _ n a

/-- The Kronecker pairing of the unit class `TopCat.integralCohomologyOne` with zeroth homology is
the augmentation followed by `ULift ℤ ≃ ℤ`. -/
@[simp, reassoc]
theorem singularKronecker_integralCohomologyOne :
    X.singularKronecker ℤ 0 X.integralCohomologyOne =
      X.singularHomology₀ε _ ≫ ModuleCat.ofHom ULift.moduleEquiv.toLinearMap :=
  singularKronecker_constSingularCocycle X ℤ _

variable {X} in
/-- The unit class `1 ∈ H⁰(X; ℤ)` has the value `1` at every point: its Kronecker pairing with
the class of a point is `1`. -/
theorem _root_.TauCeti.singularHomology₀Section_singularKronecker_integralCohomologyOne_apply
    (x : X) :
    (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) x ≫
      X.singularKronecker ℤ 0 X.integralCohomologyOne).hom 1 = 1 := by
  rw [singularKronecker_integralCohomologyOne, singularHomology₀Section_singularHomology₀ε_assoc]
  simp

end ULift

section IntegerCoefficients

open TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

-- Cohomology with coefficients `ℤ` below has the structure `ModuleCat.instLinear`, that of
-- `TopCat.lerayHirsch` for `k = ℤ` and of the target of `TopCat.integralCohomologyEquiv`. See the
-- implementation notes of `SymplecticGeometry/AlgebraicTopology/Cohomology/LinearCongr.lean`.
attribute [local instance high] ModuleCat.instLinear

/-- The inverse of Tau Ceti's `TopCat.integralCohomologyEquiv`, from cohomology with chain
coefficients and values `ℤ` to integral cohomology: the change of linear structure
`TopCat.singularCohomologyLinearCongr`, from `ModuleCat.instLinear` to
`CategoryTheory.Linear.preadditiveIntLinear`, followed by the change of chain coefficients
`TopCat.singularCohomologyChainCoefficientMap` along `TauCeti.integralCoeffIso`. -/
theorem integralCohomologyEquiv_symm_apply (X : TopCat.{0}) (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n) :
    (X.integralCohomologyEquiv n).symm a =
      @TopCat.singularCohomologyChainCoefficientMap _ _ _ _ _ _ X ℤ _
        Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) integralCoeffIso.hom n
        (singularCohomologyLinearCongr (Subsingleton.elim ModuleCat.instLinear _) X (𝟙_ _) (𝟙_ _) n
          a) := by
  rw [LinearEquiv.symm_apply_eq, integralCohomologyEquiv_apply]
  have h := ConcreteCategory.congr_hom (singularCohomologyChainCoefficientMap_comp_eqToHom X ℤ
    Linear.preadditiveIntLinear ModuleCat.instLinear (Subsingleton.elim _ _) (ModuleCat.of ℤ ℤ)
    integralCoeffIso.hom n)
  simp only [ConcreteCategory.comp_apply] at h
  -- The `eqToHom` in `h` has cochain values `ModuleCat.of ℤ ℤ`, and the one that
  -- `singularCohomologyLinearCongr_apply` gives has `𝟙_ (ModuleCat ℤ)`, which Mathlib defines
  -- to be the former, so `rw` finds the composite of the two `eqToHom`s only with both given.
  rw [singularCohomologyLinearCongr_apply, h,
    ← ConcreteCategory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
    ConcreteCategory.id_apply, ← singularCohomologyChainCoefficientIso_hom,
    ← singularCohomologyChainCoefficientIso_inv]
  exact (Iso.hom_inv_id_apply _ a).symm

/-- Tau Ceti's `TopCat.integralCohomologyEquiv`, from integral cohomology to cohomology with chain
coefficients and values `ℤ`: the change of chain coefficients
`TopCat.singularCohomologyChainCoefficientMap` along the inverse of `TauCeti.integralCoeffIso`,
followed by the change of linear structure `TopCat.singularCohomologyLinearCongr`, from
`CategoryTheory.Linear.preadditiveIntLinear` to `ModuleCat.instLinear`. -/
theorem integralCohomologyEquiv_apply_eq_linearCongr (X : TopCat.{0}) (n : ℕ)
    (y : X.integralCohomology n) :
    X.integralCohomologyEquiv n y =
      singularCohomologyLinearCongr (Subsingleton.elim _ ModuleCat.instLinear) X (𝟙_ _) (𝟙_ _) n
        (@TopCat.singularCohomologyChainCoefficientMap _ _ _ _ _ _ X ℤ _
          Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) integralCoeffIso.symm.hom n y) := by
  apply (X.integralCohomologyEquiv n).symm.injective
  rw [LinearEquiv.symm_apply_apply, integralCohomologyEquiv_symm_apply,
    singularCohomologyLinearCongr_apply_apply, singularCohomologyLinearCongr_refl,
    LinearEquiv.refl_apply, Iso.symm_hom, ← singularCohomologyChainCoefficientIso_inv,
    ← singularCohomologyChainCoefficientIso_hom]
  exact (Iso.inv_hom_id_apply _ y).symm

/-- **Naturality of the inverse of `TopCat.integralCohomologyEquiv`**: it commutes with the maps
induced by a continuous map `f : X ⟶ Y`. -/
theorem integralCohomologyEquiv_symm_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n) :
    (X.integralCohomologyEquiv n).symm (TopCat.singularCohomologyMap f n a) =
      @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
        Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) X Y f n
        ((Y.integralCohomologyEquiv n).symm a) := by
  rw [LinearEquiv.symm_apply_eq, integralCohomologyEquiv_naturality, LinearEquiv.apply_symm_apply]

/-- **External cup products in integral cohomology.** On a product `X × Y`, the inverse of
`TopCat.integralCohomologyEquiv` carries the cup product `pr₁^* a ⌣ pr₂^* c` with coefficients
`ℤ` to the integral cup product `pr₁^* a' ⌣ pr₂^* c'`, where `a'` and `c'` are the images of `a`
and `c` in integral cohomology. -/
theorem integralCohomologyEquiv_symm_singularCup_fst_snd (X Y : TopCat.{0}) {p n N : ℕ}
    (h : p + n = N)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
    (c : Y.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n) :
    ((X ⊗ Y).integralCohomologyEquiv N).symm
      ((X ⊗ Y).singularCup ℤ (λ_ _).inv (λ_ _).hom p n N h
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) p a)
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) n c)) =
      (X ⊗ Y).integralCup p n N h
        (@TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
          Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) _ _
          (CartesianMonoidalCategory.fst X Y) p ((X.integralCohomologyEquiv p).symm a))
        (@TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
          Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) _ _
          (CartesianMonoidalCategory.snd X Y) n ((Y.integralCohomologyEquiv n).symm c)) := by
  rw [LinearEquiv.symm_apply_eq, integralCohomologyEquiv_integralCup,
    integralCohomologyEquiv_naturality, integralCohomologyEquiv_naturality,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Cup product with a class is bijective in integral cohomology exactly when it is in cohomology
with chain coefficients and values `ℤ`: for `b` of degree `q`, `a ↦ a ⌣ b` is a bijection
`Hᵖ(X; ℤ) → Hⁿ(X; ℤ)` of `TopCat.integralCohomology`, for the image of `b` under
the inverse of `TopCat.integralCohomologyEquiv`, if and only if it is one for `b`. -/
theorem bijective_integralCup_integralCohomologyEquiv_symm_iff (X : TopCat.{0}) (p q n : ℕ)
    (h : p + q = n) (b : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q) :
    Function.Bijective (fun a : X.integralCohomology p ↦
        X.integralCup p q n h a ((X.integralCohomologyEquiv q).symm b)) ↔
      Function.Bijective (fun a ↦ X.singularCup ℤ (λ_ _).inv (λ_ _).hom p q n h a b) := by
  have hf : (fun a : X.integralCohomology p ↦
      X.integralCup p q n h a ((X.integralCohomologyEquiv q).symm b)) =
      (X.integralCohomologyEquiv n).symm ∘
        (fun a ↦ X.singularCup ℤ (λ_ _).inv (λ_ _).hom p q n h a b) ∘
        X.integralCohomologyEquiv p := by
    funext a
    rw [Function.comp_apply, Function.comp_apply, LinearEquiv.eq_symm_apply,
      integralCohomologyEquiv_integralCup, LinearEquiv.apply_symm_apply]
  rw [hf, Function.Bijective.of_comp_iff' (LinearEquiv.bijective _),
    Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)]

/-- **The degree-zero integral cohomology of a path-connected space** is free on the unit class:
`m ↦ m • 1` is a bijection from `ℤ` onto `H⁰(X; ℤ)`. -/
theorem bijective_zsmul_integralCohomologyOne (X : TopCat.{0}) [PathConnectedSpace X] :
    Function.Bijective fun m : ℤ ↦ m • X.integralCohomologyOne := by
  convert ((singularCohomologyZeroEvalEquiv (k := ℤ) (Classical.arbitrary X)).symm.trans
    ((X.integralCohomologyEquiv 0).symm)).bijective using 1
  funext m
  rw [LinearEquiv.trans_apply, singularCohomologyZeroEvalEquiv_symm_apply, LinearEquiv.map_smul,
    ← integralCohomologyEquiv_integralCohomologyOne, LinearEquiv.symm_apply_apply]
  -- The two sides use the `ℤ`-action of the module structure and that of the group structure.
  exact (int_smul_eq_zsmul _ _ _).symm

end IntegerCoefficients

end TopCat

end
