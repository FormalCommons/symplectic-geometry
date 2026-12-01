/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
import SymplecticGeometry.Algebra.Category.ModuleCat.ULiftTensor
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralCohomologyULift

/-!
# The Kronecker pairing of integral cap and cup products

For a space `X`, classes `a ∈ Hᵖ(X; ULift ℤ)` and `b ∈ H^q(X; ULift ℤ)`, both with chain
coefficients and cochain values `ULift ℤ`, and a class `x ∈ Hₙ(X; ULift ℤ)` with `p + q = n`,
this file proves

`⟨a ⌣ b, x⟩ = ⟨b, x ⌢ a⟩`

(`TopCat.singularKronecker_singularCup_integralCoeffComul`). The cup product is taken along the
diagonal `TauCeti.integralCoeffComul` and the multiplication `ModuleCat.uliftTensorSelfIso ℤ` of
`ULift ℤ`, the one that `TopCat.uliftIntegralCohomologyIso_singularCup` carries to the integral
cup product `TopCat.integralCup`; the cap product is taken along the right unitors, as for the
dual class of an embedding in `dualClass_cap_fundamentalClass`
(`Geometry/Manifold/Orientation/DualClass.lean`).

The proof is Tau Ceti's `TopCat.singularCap_comp_singularKronecker_of_homologyMap_eq`, applied
with the class `b` and its pull-back along the chain coefficients `ℤ ⟶ ULift ℤ` of
`TauCeti.integralCoeffIso`. Its hypothesis says that a cochain `ψ` with values in `ULift ℤ` is
linear for the multiplication of `ULift ℤ`. Through `TauCeti.integralCoeffIso` on the left factor,
that multiplication is the left unitor of `ULift ℤ`, since `1` is a left unit of it
(`ModuleCat.leftUnitor_inv_whiskerRight_uliftTensorSelfIso_hom`), and the action of the tensor
unit on chains is the left unitor (`SSet.chainComplexPairing_leftUnitor_hom_f`), as in
the proof of Tau Ceti's `TopCat.singularCap_comp_singularKronecker`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopCat

open TauCeti

/-- **The Kronecker pairing of integral cap and cup products**, `⟨a ⌣ b, x⟩ = ⟨b, x ⌢ a⟩`: for
classes `a` of degree `p` and `b` of degree `q` with chain coefficients and cochain values
`ULift ℤ`, evaluating their cup product along the diagonal and the multiplication of `ULift ℤ` on
a class `x` of degree `n = p + q` is evaluating `b` on the cap product of `x` with `a` along the
right unitors. -/
theorem singularKronecker_singularCup_integralCoeffComul (X : TopCat.{0}) {p q n : ℕ}
    (h : p + q = n)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) q)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    (X.singularKronecker ℤ n
        (X.singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom p q n h a b)).hom
        x =
      (X.singularKronecker ℤ q b).hom
        ((X.singularCap ℤ (ρ_ _).inv (ρ_ _).hom p q n h a).hom x) := by
  let U := ModuleCat.of ℤ (ULift.{0} ℤ)
  let ν := (ModuleCat.uliftTensorSelfIso ℤ).hom
  have hρ : (U ◁ integralCoeffIso.inv) ≫ ν = (ρ_ U).hom :=
    ((Iso.inv_comp_eq _).1 (by
      rw [integralCoeffIso_inv_eq_ofHom, ← Category.assoc]
      exact ModuleCat.rightUnitor_inv_whiskerLeft_uliftTensorSelfIso_hom ℤ)).trans
      (Category.comp_id _)
  have hlam : (integralCoeffIso.inv ▷ U) ≫ ν = (λ_ U).hom :=
    ((Iso.inv_comp_eq _).1 (by
      rw [integralCoeffIso_inv_eq_ofHom, ← Category.assoc]
      exact ModuleCat.leftUnitor_inv_whiskerRight_uliftTensorSelfIso_hom ℤ)).trans
      (Category.comp_id _)
  have hν : ν = (integralCoeffIso.hom ▷ U) ≫ (λ_ U).hom := by
    rw [← hlam, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  have hcomul : (ρ_ U).inv ≫ (𝟙 U ⊗ₘ integralCoeffIso.inv) = integralCoeffComul := by
    rw [integralCoeffComul_eq_uliftTensorSelfIso_inv, ← cancel_mono ν, id_tensorHom,
      Category.assoc, hρ, Iso.inv_hom_id, Iso.inv_hom_id]
  have hkey (i : ℕ) (ψ : ((toSSet.obj X).chainComplex U).X i ⟶ U) :
      ((toSSet.obj X).chainComplexPairing (ρ_ U).hom).f i ≫ ψ =
        (U ◁ ((((SSet.chainComplexFunctor _).map integralCoeffIso.inv).app (toSSet.obj X)).f i ≫
          ψ)) ≫ ν := by
    rw [← hρ,
      ← SSet.whiskerLeft_chainComplexFunctor_map_app_comp_chainComplexPairing, comp_f,
      hν,
      ← SSet.whiskerRight_comp_chainComplexPairing, comp_f,
      SSet.chainComplexPairing_leftUnitor_hom_f]
    simp only [Functor.mapHomologicalComplex_map_f, MonoidalCategory.curriedTensor_obj_map,
      NatTrans.mapHomologicalComplex_app_f, MonoidalCategory.curriedTensor_map_app,
      Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc]
    congr 1
    rw [whisker_exchange_assoc, leftUnitor_naturality]
  have hψ : homologyMap (K := X.singularCochainComplex U ℤ U)
      (L := ChainComplex.linearYonedaObj
        (((tensorLeft U).mapHomologicalComplex _).obj
          ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat ℤ)))) ℤ U)
      ((TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map
        ((toSSet.obj X).chainComplexPairing (ρ_ U).hom).op) q b =
      homologyMap (ChainComplex.linearYonedaObjWhiskerLeft ℤ U _ ν) q
        (X.singularCohomologyChainCoefficientMap ℤ U integralCoeffIso.inv q b) := by
    have hmap : ((TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map
        ((toSSet.obj X).chainComplexPairing (ρ_ U).hom).op :
          X.singularCochainComplex U ℤ U ⟶ _) =
        (TauCeti.ChainComplex.linearYonedaFunctor ℤ U).map
          (((SSet.chainComplexFunctor _).map integralCoeffIso.inv).app (toSSet.obj X)).op ≫
          ChainComplex.linearYonedaObjWhiskerLeft ℤ U _ ν := by
      ext i ψ
      -- in each degree both sides are precomposition and extension of `ψ` by definition
      -- (`TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply` is `rfl`)
      exact (hkey i ψ).trans
        (ChainComplex.linearYonedaObjWhiskerLeft_f_hom_apply (k := ℤ) _ ν i _).symm
    rw [hmap]
    exact ConcreteCategory.congr_hom (homologyMap_comp _ _ q) b
  have key := X.singularCap_comp_singularKronecker_of_homologyMap_eq ℤ (ρ_ U).inv (ρ_ U).hom ν
    p q n h a b _ hψ
  rw [← ConcreteCategory.comp_apply, key, ← hcomul,
    singularCup_comp_tensorHom, singularCohomologyChainCoefficientMap_id, ConcreteCategory.id_apply]

end TopCat

end
