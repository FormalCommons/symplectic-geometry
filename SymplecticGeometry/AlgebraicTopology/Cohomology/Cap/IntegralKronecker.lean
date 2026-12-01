/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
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

As a consequence, the cup square of a class `a` of degree `p`, paired with a class `x` of degree
`p + p`, depends only on `x ⌢ a`: if `x ⌢ a = x ⌢ b`, then `⟨a ⌣ a, x⟩ = ⟨b ⌣ b, x⟩`
(`TopCat.singularKronecker_singularCup_self_eq_of_singularCap_eq`). Moving the cap product from
`a` to `b` twice, with Tau Ceti's graded commutativity `TopCat.singularCup_gradedComm` in between,
gives `⟨a ⌣ a, x⟩ = (-1)^(p p) ⟨b ⌣ b, x⟩`; for odd `p` both sides vanish, since twice an odd cup
square is zero (`TopCat.two_smul_singularCup_self_eq_zero_of_odd`) and `ULift ℤ` has no torsion.
When `x` is the fundamental class of a compact manifold with an orientation, this is
`TauCeti.HomologicalOrientation.evalFundamentalClass_id_singularCup_self_eq_of_singularCap_eq`,
in the form of `TauCeti.HomologicalOrientation.evalFundamentalClass`.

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

/-- **The integral cup square on a class depends only on the cap product with it.** For classes
`a` and `b` of degree `p` with chain coefficients and cochain values `ULift ℤ`, and a class `x` of
degree `n = p + p` with `x ⌢ a = x ⌢ b` (cap products along the right unitors), the cup squares
along the diagonal and the multiplication of `ULift ℤ` pair equally with `x`:
`⟨a ⌣ a, x⟩ = ⟨b ⌣ b, x⟩`. -/
theorem singularKronecker_singularCup_self_eq_of_singularCap_eq (X : TopCat.{0}) {p n : ℕ}
    (h : p + p = n)
    {a b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p}
    {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X}
    (hab : (X.singularCap ℤ (ρ_ _).inv (ρ_ _).hom p p n h a).hom x =
      (X.singularCap ℤ (ρ_ _).inv (ρ_ _).hom p p n h b).hom x) :
    (X.singularKronecker ℤ n
        (X.singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom p p n h a a)).hom
        x =
      (X.singularKronecker ℤ n
        (X.singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom p p n h b b)).hom
        x := by
  have hcomm := X.singularCup_gradedComm ℤ integralCoeffComul_comm
    (ModuleCat.braiding_hom_uliftTensorSelfIso_hom ℤ) h a b
  -- `⟨a ⌣ a, x⟩ = (-1)^(p p) • ⟨b ⌣ b, x⟩`, moving the cap product from `a` to `b` twice
  have key : (X.singularKronecker ℤ n
        (X.singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom p p n h a a)).hom
        x = ((-1 : ℤ) ^ (p * p)) • (X.singularKronecker ℤ n
        (X.singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom p p n h b b)).hom
        x := by
    rw [singularKronecker_singularCup_integralCoeffComul, hab,
      ← singularKronecker_singularCup_integralCoeffComul, hcomm, map_zsmul, ModuleCat.hom_zsmul,
      LinearMap.smul_apply, singularKronecker_singularCup_integralCoeffComul, hab,
      ← singularKronecker_singularCup_integralCoeffComul]
  rcases Nat.even_or_odd p with hp | hp
  · rwa [(hp.mul_right p).neg_one_pow, one_smul] at key
  · have hzero (c : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) p) : (X.singularKronecker ℤ n
          (X.singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom p p n h c
            c)).hom x = 0 := by
      have h2 := congrArg (fun c ↦ (X.singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ n c).hom x)
        (X.two_smul_singularCup_self_eq_zero_of_odd ℤ integralCoeffComul_comm
          (ModuleCat.braiding_hom_uliftTensorSelfIso_hom ℤ) hp h c)
      simp only [map_smul, map_zero, ModuleCat.hom_smul, LinearMap.smul_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] at h2
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    rw [hzero, hzero]

end TopCat

namespace TauCeti.HomologicalOrientation

open Module

variable {N E : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [CompactSpace N] {n : ℕ} (o : HomologicalOrientation N E n) (hn : finrank ℝ E = n)

/-- **The integral cup square on the fundamental class depends only on the cap product.** For a
compact oriented `n`-manifold `N` and classes `a`, `b` of degree `p`, `p + p = n`, with chain
coefficients and cochain values `ULift ℤ`, if `[N] ⌢ a = [N] ⌢ b` then
`⟨a ⌣ a, [N]⟩ = ⟨b ⌣ b, [N]⟩`, the cup squares taken along the diagonal and the multiplication of
`ULift ℤ`. -/
theorem evalFundamentalClass_id_singularCup_self_eq_of_singularCap_eq {p : ℕ} (h : p + p = n)
    {a b : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) p}
    (hab : ((TopCat.of N).singularCap ℤ (ρ_ _).inv (ρ_ _).hom p p n h a).hom
        (o.fundamentalClass hn) =
      ((TopCat.of N).singularCap ℤ (ρ_ _).inv (ρ_ _).hom p p n h b).hom
        (o.fundamentalClass hn)) :
    o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id N)
        ((TopCat.of N).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          p p n h a a) =
      o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id N)
        ((TopCat.of N).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          p p n h b b) := by
  rw [evalFundamentalClass_apply, evalFundamentalClass_apply, mapFundamentalClass_id]
  exact TopCat.singularKronecker_singularCup_self_eq_of_singularCap_eq _ h hab

end TauCeti.HomologicalOrientation

end
