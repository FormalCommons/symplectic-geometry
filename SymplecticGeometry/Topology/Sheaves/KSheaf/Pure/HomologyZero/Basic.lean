/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic

/-!
# The K-sheaf of the cohomology in degree `0` of a pure K-presheaf

Let `F` be a pure K-presheaf of cochain complexes of modules on a weakly locally compact Hausdorff
space `X` (Tau Ceti's `TopCat.KPresheaf.IsPure`). Its cohomology in degree `0`, `K ↦ H⁰(F K)`, is
a K-sheaf by Tau Ceti's `TopCat.KPresheaf.IsPure.isKSheaf_homology_zero` (Pardon, Lemma A.5.3).
This file bundles it as a K-sheaf and as the sheaf on `X` that corresponds to it under
`TopCat.sheafEquivKSheaf`, and computes the stalks of the latter.

## Main definitions

* `TopCat.KPresheaf.IsPure.homologyZeroKSheaf hF`: the K-sheaf `F ⋙ H⁰` for a pure `F`.
* `TopCat.KPresheaf.IsPure.homologyZeroSheaf hF`: the sheaf on `X` that corresponds to it.
* `TopCat.KPresheaf.IsPure.homologyZeroSheafStalkIso hF x`: the stalk at `x` of that sheaf is the
  cohomology in degree `0` of `F {x}` (`TopCat.KSheaf.sheafStalkIso`);
  `TopCat.KPresheaf.IsPure.germ_homologyZeroSheafStalkIso_hom` says that it sends a germ to the
  restriction of its section to `{x}`, and `TopCat.KPresheaf.IsPure.homologyZeroSheafStalkIso_hom`
  that it is `TopCat.KSheaf.sheafStalkIso` up to the defining equalities.
* `TopCat.KPresheaf.IsPure.homologyZeroIsoOfSheafIso hF e`: an isomorphism of sheaves
  `e : hF.homologyZeroSheaf ≅ 𝒮` read as an isomorphism of K-presheaves `F ⋙ H⁰ ≅ 𝒮`, through the
  equivalence of sheaves and K-sheaves.

## Main results

* `TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_iff hF x`: the stalk at `x` vanishes
  if and only if the cohomology in degree `0` of `F {x}` does. So it vanishes where `F {x}` is
  exact in degree `0` (`TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_of_exactAt`) and
  where `F {x}` is zero (`TopCat.KPresheaf.IsPure.isZero_stalk_homologyZeroSheaf_of_isZero`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.5.3.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex

universe w

namespace TopCat.KPresheaf.IsPure

variable {X : TopCat.{w}} [T2Space X] [WeaklyLocallyCompactSpace X] {R : Type w} [Ring R]
  {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X} (hF : F.IsPure)

/-- The K-sheaf `K ↦ H⁰(F K)` of the cohomology in degree `0` of a pure K-presheaf `F` of cochain
complexes of modules on a weakly locally compact Hausdorff space. -/
def homologyZeroKSheaf : KSheaf (ModuleCat.{w} R) X :=
  ⟨F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0, hF.isKSheaf_homology_zero⟩

@[simp]
lemma homologyZeroKSheaf_obj :
    hF.homologyZeroKSheaf.obj = F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0 :=
  (rfl)

/-- The sheaf on `X` that corresponds, under the equivalence of sheaves and K-sheaves, to the
K-sheaf `hF.homologyZeroKSheaf` of the cohomology in degree `0` of a pure K-presheaf `F`. -/
def homologyZeroSheaf : Sheaf (ModuleCat.{w} R) X :=
  (sheafEquivKSheaf (ModuleCat.{w} R) X).inverse.obj hF.homologyZeroKSheaf

lemma homologyZeroSheaf_def :
    hF.homologyZeroSheaf =
      (sheafEquivKSheaf (ModuleCat.{w} R) X).inverse.obj hF.homologyZeroKSheaf :=
  (rfl)

/-- The presheaf underlying `hF.homologyZeroSheaf` is the presheaf of the K-sheaf
`hF.homologyZeroKSheaf`. -/
lemma homologyZeroSheaf_presheaf :
    hF.homologyZeroSheaf.presheaf = hF.homologyZeroKSheaf.obj.toPresheaf :=
  (rfl)

/-- The stalk at `x` of `hF.homologyZeroSheaf` is the cohomology in degree `0` of `F {x}`. -/
def homologyZeroSheafStalkIso (x : X) :
    hF.homologyZeroSheaf.presheaf.stalk x ≅ (F.obj (op {x})).homology 0 :=
  KSheaf.sheafStalkIso hF.homologyZeroKSheaf x

/-- `hF.homologyZeroSheafStalkIso x` is `TopCat.KSheaf.sheafStalkIso` of `hF.homologyZeroKSheaf`,
read through the equalities `homologyZeroSheaf_def` and `homologyZeroKSheaf_obj`. -/
lemma homologyZeroSheafStalkIso_hom (x : X) :
    (hF.homologyZeroSheafStalkIso x).hom =
      eqToHom (congrArg (fun S : Sheaf (ModuleCat.{w} R) X ↦ S.presheaf.stalk x)
          hF.homologyZeroSheaf_def) ≫
        (KSheaf.sheafStalkIso hF.homologyZeroKSheaf x).hom ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {x})) hF.homologyZeroKSheaf_obj) :=
  -- both equalities hold by definition, so the `eqToHom`s are identities
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- `hF.homologyZeroSheafStalkIso x` sends the germ at `x` of a section over `U` to its component
on `{x}`, in the cohomology in degree `0` of `F {x}`. -/
@[reassoc (attr := simp)]
lemma germ_homologyZeroSheafStalkIso_hom (x : X) (U : Opens X) (hx : x ∈ U) :
    hF.homologyZeroSheaf.presheaf.germ U x hx ≫ (hF.homologyZeroSheafStalkIso x).hom =
      eqToHom (congrArg (fun P ↦ P.obj (op U)) hF.homologyZeroSheaf_presheaf) ≫
        hF.homologyZeroKSheaf.obj.kRestrict U {x} (Set.singleton_subset_iff.2 hx) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {x})) hF.homologyZeroKSheaf_obj) :=
  -- the presheaves agree by definition, so the `eqToHom` is an identity
  (KSheaf.germ_sheafStalkIso_hom hF.homologyZeroKSheaf x U hx).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The stalk at `x` of `hF.homologyZeroSheaf` is zero if and only if the cohomology in degree
`0` of `F {x}` is zero. -/
lemma isZero_stalk_homologyZeroSheaf_iff (x : X) :
    IsZero (hF.homologyZeroSheaf.presheaf.stalk x) ↔ IsZero ((F.obj (op {x})).homology 0) :=
  (hF.homologyZeroSheafStalkIso x).isZero_iff

/-- If `F {x}` is exact in degree `0`, then the stalk at `x` of `hF.homologyZeroSheaf` is zero. -/
lemma isZero_stalk_homologyZeroSheaf_of_exactAt {x : X} (hx : (F.obj (op {x})).ExactAt 0) :
    IsZero (hF.homologyZeroSheaf.presheaf.stalk x) :=
  (hF.isZero_stalk_homologyZeroSheaf_iff x).2 hx.isZero_homology

/-- If `F {x}` is zero, then so is the stalk at `x` of `hF.homologyZeroSheaf`. -/
lemma isZero_stalk_homologyZeroSheaf_of_isZero {x : X} (hx : IsZero (F.obj (op {x}))) :
    IsZero (hF.homologyZeroSheaf.presheaf.stalk x) :=
  (hF.isZero_stalk_homologyZeroSheaf_iff x).2 ((homologyFunctor _ _ 0).map_isZero hx)

/-- An isomorphism of sheaves `e : hF.homologyZeroSheaf ≅ 𝒮` gives an isomorphism of K-presheaves
from the cohomology in degree `0` of `F`, `K ↦ H⁰(F K)`, to the K-presheaf of `𝒮`: the image of
`e` under the equivalence `TopCat.sheafEquivKSheaf` of sheaves and K-sheaves, composed with the
inverse of the counit of that equivalence at `hF.homologyZeroKSheaf`. -/
def homologyZeroIsoOfSheafIso {𝒮 : Sheaf (ModuleCat.{w} R) X} (e : hF.homologyZeroSheaf ≅ 𝒮) :
    F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0 ≅ 𝒮.presheaf.toKPresheaf :=
  eqToIso hF.homologyZeroKSheaf_obj.symm ≪≫
    (ObjectProperty.ι _).mapIso
      (((sheafEquivKSheaf _ _).counitIso.app hF.homologyZeroKSheaf).symm ≪≫
        (sheafEquivKSheaf _ _).functor.mapIso (eqToIso hF.homologyZeroSheaf_def.symm ≪≫ e)) ≪≫
    eqToIso (sheafEquivKSheaf_functor_obj_obj _ _ _)

lemma homologyZeroIsoOfSheafIso_def {𝒮 : Sheaf (ModuleCat.{w} R) X}
    (e : hF.homologyZeroSheaf ≅ 𝒮) :
    hF.homologyZeroIsoOfSheafIso e =
      eqToIso hF.homologyZeroKSheaf_obj.symm ≪≫
        (ObjectProperty.ι _).mapIso
          (((sheafEquivKSheaf _ _).counitIso.app hF.homologyZeroKSheaf).symm ≪≫
            (sheafEquivKSheaf _ _).functor.mapIso
              (eqToIso hF.homologyZeroSheaf_def.symm ≪≫ e)) ≪≫
        eqToIso (sheafEquivKSheaf_functor_obj_obj _ _ _) :=
  (rfl)

end TopCat.KPresheaf.IsPure

end
