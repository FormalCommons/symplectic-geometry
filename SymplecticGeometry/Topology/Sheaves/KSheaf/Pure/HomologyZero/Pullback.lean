/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pullback
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pure.HomologyZero.Basic
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Restrict
public import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks

/-!
# Pullbacks of the degree-`0` sheaf of a pure K-presheaf

Let `P` and `Q` be pure K-presheaves of cochain complexes of modules on locally compact Hausdorff
spaces `Z` and `Y`, and let `f : W ⟶ Z` and `g : W ⟶ Y` be injective continuous maps from a
locally compact Hausdorff space `W`. If the pulled-back K-presheaves `f^* P` and `g^* Q` are
equal, then so are the pullbacks of their cohomology in degree `0`, and this file turns that
equality into an isomorphism between the pulled-back K-sheaves
`f^* hP.homologyZeroKSheaf ≅ g^* hQ.homologyZeroKSheaf`, and into an isomorphism between the sheaf
pullbacks of `hP.homologyZeroSheaf` along `f` and of `hQ.homologyZeroSheaf` along `g`
(`TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso`).

## Main definitions

* `TopCat.KPresheaf.IsPure.homologyZeroKSheafPullbackIso hP hQ hf hg h`: the isomorphism of
  K-sheaves `f^* hP.homologyZeroKSheaf ≅ g^* hQ.homologyZeroKSheaf`, componentwise an `eqToHom`.
* `TopCat.KPresheaf.IsPure.homologyZeroSheafPullbackIso hP hQ hf hg h`: the isomorphism between
  the sheaf pullbacks of `hP.homologyZeroSheaf` along `f` and of `hQ.homologyZeroSheaf` along `g`.
* `TopCat.KPresheaf.IsPure.sheafRestrictHomologyZeroSheafIso hF U e`: for an open set `U`, the
  isomorphism between the restrictions to `U` of `hF.homologyZeroSheaf` and of a sheaf `𝒮` given
  by an isomorphism `e` from the pullback to `U` of `K ↦ H⁰(F K)` to the K-presheaf of the
  restriction of `𝒮`.

## Main results

* `TopCat.KPresheaf.IsPure.pullback_obj_homologyZeroKSheaf_obj`: the pulled-back K-sheaves have
  the same underlying K-presheaf.
* `TopCat.KPresheaf.IsPure.sheafRestrictStalkMap_sheafRestrictHomologyZeroSheafIso_hom`: on the
  stalk at a point `x` of `U`, `sheafRestrictHomologyZeroSheafIso hF U e` is the component of `e`
  on `{x}`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition A.3.6 and Lemma A.5.3.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace HomologicalComplex

universe w

namespace TopCat.KPresheaf.IsPure

variable {W Y Z : TopCat.{w}} [T2Space W] [LocallyCompactSpace W] [T2Space Y]
  [LocallyCompactSpace Y] [T2Space Z] [LocallyCompactSpace Z] {R : Type w} [Ring R]
  {P : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) Z}
  {Q : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) Y} (hP : P.IsPure) (hQ : Q.IsPure)
  {f : W ⟶ Z} (hf : Function.Injective f) {g : W ⟶ Y} (hg : Function.Injective g)
  (h : (KPresheaf.pullback f).obj P = (KPresheaf.pullback g).obj Q)

include h in
/-- If the pullbacks `f^* P` and `g^* Q` of two pure K-presheaves are equal, then the pullbacks of
the K-sheaves of their cohomology in degree `0` have the same underlying K-presheaf. -/
theorem pullback_obj_homologyZeroKSheaf_obj :
    ((KSheaf.pullback f hf).obj hP.homologyZeroKSheaf).obj =
      ((KSheaf.pullback g hg).obj hQ.homologyZeroKSheaf).obj := by
  rw [KSheaf.pullback_obj_obj, KSheaf.pullback_obj_obj, homologyZeroKSheaf_obj,
    homologyZeroKSheaf_obj]
  -- `TopCat.KPresheaf.pullback` is precomposition, so the pullback of `P ⋙ H` is the pullback of
  -- `P` followed by `H` by definition
  exact congrArg (· ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0) h

/-- The isomorphism of K-sheaves `f^* hP.homologyZeroKSheaf ≅ g^* hQ.homologyZeroKSheaf` given by
an equality `f^* P = g^* Q` of pulled-back pure K-presheaves, through
`pullback_obj_homologyZeroKSheaf_obj`; each of its components is an `eqToHom`
(`homologyZeroKSheafPullbackIso_hom_hom_app`, `homologyZeroKSheafPullbackIso_inv_hom_app`). -/
def homologyZeroKSheafPullbackIso :
    (KSheaf.pullback f hf).obj hP.homologyZeroKSheaf ≅
      (KSheaf.pullback g hg).obj hQ.homologyZeroKSheaf :=
  ObjectProperty.isoMk _ (eqToIso (pullback_obj_homologyZeroKSheaf_obj hP hQ hf hg h))

/-- The morphism of K-presheaves underlying `homologyZeroKSheafPullbackIso` is the `eqToHom` of
the equality `pullback_obj_homologyZeroKSheaf_obj`. -/
lemma homologyZeroKSheafPullbackIso_hom_hom :
    (homologyZeroKSheafPullbackIso hP hQ hf hg h).hom.hom =
      eqToHom (pullback_obj_homologyZeroKSheaf_obj hP hQ hf hg h) :=
  (rfl)

/-- The morphism of K-presheaves underlying the inverse of `homologyZeroKSheafPullbackIso` is the
`eqToHom` of the equality `pullback_obj_homologyZeroKSheaf_obj`, read from right to left. -/
lemma homologyZeroKSheafPullbackIso_inv_hom :
    (homologyZeroKSheafPullbackIso hP hQ hf hg h).inv.hom =
      eqToHom (pullback_obj_homologyZeroKSheaf_obj hP hQ hf hg h).symm :=
  (rfl)

/-- The component at `K` of `homologyZeroKSheafPullbackIso` is the `eqToHom` of the equality of
the values at `K` of the two pulled-back K-presheaves. -/
@[simp]
lemma homologyZeroKSheafPullbackIso_hom_hom_app (K : (Compacts W)ᵒᵖ) :
    (homologyZeroKSheafPullbackIso hP hQ hf hg h).hom.hom.app K =
      eqToHom (Functor.congr_obj (pullback_obj_homologyZeroKSheaf_obj hP hQ hf hg h) K) := by
  rw [homologyZeroKSheafPullbackIso_hom_hom, eqToHom_app]

/-- The component at `K` of the inverse of `homologyZeroKSheafPullbackIso` is the `eqToHom` of the
equality of the values at `K` of the two pulled-back K-presheaves, read from right to left. -/
@[simp]
lemma homologyZeroKSheafPullbackIso_inv_hom_app (K : (Compacts W)ᵒᵖ) :
    (homologyZeroKSheafPullbackIso hP hQ hf hg h).inv.hom.app K =
      eqToHom (Functor.congr_obj (pullback_obj_homologyZeroKSheaf_obj hP hQ hf hg h).symm K) := by
  rw [homologyZeroKSheafPullbackIso_inv_hom, eqToHom_app]

/-- An equality `f^* P = g^* Q` of pulled-back pure K-presheaves gives an isomorphism between the
sheaf pullbacks of `hP.homologyZeroSheaf` along `f` and of `hQ.homologyZeroSheaf` along `g`: both
are the sheaves of the pulled-back K-sheaves, which are isomorphic by
`homologyZeroKSheafPullbackIso` (`TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso`). -/
def homologyZeroSheafPullbackIso :
    (Sheaf.pullback (ModuleCat.{w} R) f).obj hP.homologyZeroSheaf ≅
      (Sheaf.pullback (ModuleCat.{w} R) g).obj hQ.homologyZeroSheaf :=
  (Sheaf.pullback _ f).mapIso (eqToIso hP.homologyZeroSheaf_def) ≪≫
    Sheaf.pullbackObjIsoOfKSheafPullbackIso hf hg (homologyZeroKSheafPullbackIso hP hQ hf hg h) ≪≫
    (Sheaf.pullback _ g).mapIso (eqToIso hQ.homologyZeroSheaf_def.symm)

lemma homologyZeroSheafPullbackIso_def :
    homologyZeroSheafPullbackIso hP hQ hf hg h =
      (Sheaf.pullback _ f).mapIso (eqToIso hP.homologyZeroSheaf_def) ≪≫
        Sheaf.pullbackObjIsoOfKSheafPullbackIso hf hg
          (homologyZeroKSheafPullbackIso hP hQ hf hg h) ≪≫
        (Sheaf.pullback _ g).mapIso (eqToIso hQ.homologyZeroSheaf_def.symm) :=
  (rfl)

end TopCat.KPresheaf.IsPure

namespace TopCat.KPresheaf.IsPure

variable {X : TopCat.{w}} [T2Space X] [LocallyCompactSpace X] {R : Type w} [Ring R]
  {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X} (hF : F.IsPure)

/-- **The restriction of the degree-`0` sheaf of a pure K-presheaf to an open set.** For an open
set `U` of `X`, an isomorphism between the pullback to `U` of `K ↦ H⁰(F K)` and the K-presheaf
of the restriction to `U` of a sheaf `𝒮` on `X` gives an isomorphism between the restrictions to
`U` of `hF.homologyZeroSheaf` and of `𝒮`: the restriction of the former is the sheaf of the
pulled-back K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`). -/
def sheafRestrictHomologyZeroSheafIso (U : Opens X) {𝒮 : Sheaf (ModuleCat.{w} R) X}
    (e : (KPresheaf.pullback (ofHom U.subtypeVal)).obj
        (F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0) ≅
      Presheaf.toKPresheaf (U.sheafRestrict.obj 𝒮).obj) :
    U.sheafRestrict.obj hF.homologyZeroSheaf ≅ U.sheafRestrict.obj 𝒮 :=
  U.sheafRestrict.mapIso (eqToIso hF.homologyZeroSheaf_def) ≪≫
    (Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app hF.homologyZeroKSheaf ≪≫
    (sheafEquivKSheaf (ModuleCat.{w} R) (TopCat.of U)).inverse.mapIso
      (ObjectProperty.isoMk _
        (eqToIso (congrArg (KPresheaf.pullback _).obj hF.homologyZeroKSheaf_obj) ≪≫ e ≪≫
          eqToIso (sheafEquivKSheaf_functor_obj_obj _ _ _).symm)) ≪≫
    ((sheafEquivKSheaf (ModuleCat.{w} R) (TopCat.of U)).unitIso.app _).symm

lemma sheafRestrictHomologyZeroSheafIso_def (U : Opens X) {𝒮 : Sheaf (ModuleCat.{w} R) X}
    (e : (KPresheaf.pullback (ofHom U.subtypeVal)).obj
        (F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0) ≅
      Presheaf.toKPresheaf (U.sheafRestrict.obj 𝒮).obj) :
    hF.sheafRestrictHomologyZeroSheafIso U e =
      U.sheafRestrict.mapIso (eqToIso hF.homologyZeroSheaf_def) ≪≫
        (Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app hF.homologyZeroKSheaf ≪≫
        (sheafEquivKSheaf (ModuleCat.{w} R) (TopCat.of U)).inverse.mapIso
          (ObjectProperty.isoMk _
            (eqToIso (congrArg (KPresheaf.pullback _).obj hF.homologyZeroKSheaf_obj) ≪≫ e ≪≫
              eqToIso (sheafEquivKSheaf_functor_obj_obj _ _ _).symm)) ≪≫
        ((sheafEquivKSheaf (ModuleCat.{w} R) (TopCat.of U)).unitIso.app _).symm :=
  (rfl)

/-- On stalks, `hF.sheafRestrictHomologyZeroSheafIso U e` is the component of `e` on the point:
at `x : U`, read through `hF.homologyZeroSheafStalkIso` on the source, its map of stalks is the
component of `e` on the compact set `{x}` of `U`, whose image in `X` is `{x}`, followed by the
identification of the value on `{x}` of the K-presheaf of the restriction of `𝒮` with its stalk at
`x`, and by the identification of that stalk with the stalk of `𝒮`. -/
theorem sheafRestrictStalkMap_sheafRestrictHomologyZeroSheafIso_hom (U : Opens X)
    {𝒮 : Sheaf (ModuleCat.{w} R) X}
    (e : (KPresheaf.pullback (ofHom U.subtypeVal)).obj
        (F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0) ≅
      Presheaf.toKPresheaf (U.sheafRestrict.obj 𝒮).obj) (x : U) :
    U.sheafRestrictStalkMap (hF.sheafRestrictHomologyZeroSheafIso U e).hom x =
      (hF.homologyZeroSheafStalkIso (x : X)).hom ≫
        eqToHom (show (F.obj (op {(x : X)})).homology 0 =
            ((KPresheaf.pullback (ofHom U.subtypeVal)).obj
              (F ⋙ homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0)).obj (op {x}) from
          congrArg (fun K : Compacts X ↦ (F.obj (op K)).homology 0)
            (Compacts.map_singleton continuous_subtypeVal x).symm) ≫
        e.hom.app (op {x}) ≫
        (Presheaf.stalkIsoToKPresheafObj (X := TopCat.of U) (U.sheafRestrict.obj 𝒮).obj x).inv ≫
        (U.sheafRestrictStalkIso 𝒮 x).hom := by
  rw [Opens.sheafRestrictStalkMap_def, Iso.inv_comp_eq]
  simp only [← Category.assoc, cancel_mono]
  rw [Iso.eq_comp_inv]
  refine Presheaf.stalk_hom_ext _ fun V hx ↦ ?_
  simp only [Category.assoc]
  rw [Presheaf.stalkFunctor_map_germ_assoc, Presheaf.germ_stalkIsoToKPresheafObj_hom,
    Opens.germ_sheafRestrictStalkIso_hom_assoc, germ_homologyZeroSheafStalkIso_hom_assoc,
    sheafRestrictHomologyZeroSheafIso_def]
  have hu := sheafEquivKSheaf_unitIso_inv_app_hom_app_comp_kGerm (U.sheafRestrict.obj 𝒮) V {x}
    (Set.singleton_subset_iff.2 hx)
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Category.assoc, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom, hu]
  have hR := Sheaf.sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict U V {x}
    (Set.singleton_subset_iff.2 hx)
    ((isKSheaf (ModuleCat.{w} R) (TopCat.of U)).isoMk
      (eqToIso (congrArg (KPresheaf.pullback _).obj hF.homologyZeroKSheaf_obj) ≪≫ e ≪≫
        eqToIso (sheafEquivKSheaf_functor_obj_obj _ _ _).symm)).hom
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp] at hR
  -- `hR` ends with the component on `{x}` of the K-presheaf of the K-sheaf of the restriction of
  -- `𝒮`, which is the K-presheaf of the restriction only by unfolding `TopCat.sheafEquivKSheaf`;
  -- so it is used through `Eq.trans`, which unifies the two up to that unfolding
  refine Eq.trans (whisker_eq _ hR) ?_
  simp only [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, eqToHom_map, ObjectProperty.eqToHom_hom, eqToHom_trans_assoc]
  -- the component on the image `Subtype.val '' {x}` of `{x}` is the component on `{(x : X)}`
  -- followed by the map of the K-presheaf along the equality of the two compact sets
  refine (whisker_eq _ (whisker_eq _ (eq_whisker (hF.homologyZeroKSheaf.obj.kRestrict_map _
    (eqToHom (congrArg op (Compacts.map_singleton continuous_subtypeVal x).symm))
    (Set.singleton_subset_iff.2 ((IsOpenMap.apply_mem_functor_obj_iff
      U.isOpenEmbedding_ofHomVal.isOpenMap U.isOpenEmbedding_ofHomVal.injective).2 hx))).symm
    _))).trans ?_
  -- `erw`: the objects between the factors are written differently on the two sides of each
  -- `≫`, the values of the pulled-back K-presheaf on `{x}` being those of `F` on its image only
  -- by unfolding `TopCat.KPresheaf.pullback`; the last `eqToHom` is an identity for the reason
  -- given above, and the two sides then differ only in these spellings, which `rfl` unfolds
  erw [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToIso.hom,
    eqToHom_app, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
  rfl

end TopCat.KPresheaf.IsPure

end
