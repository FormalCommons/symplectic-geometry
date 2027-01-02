/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.Equivalence

/-!
# The values of the sheaf of a K-sheaf

On a locally compact Hausdorff space `X`, Tau Ceti's `TopCat.sheafEquivKSheaf` sends a K-sheaf `F`
back to a sheaf whose underlying presheaf is `F.obj.toPresheaf`
(`TopCat.sheafEquivKSheaf_inverse_obj_obj`). This file states the same on the value at a single
open set `U`: the sections of that sheaf over `U` are `F.obj.toPresheafObj U`
(`TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`).

The equation holds by definition, but not at instance transparency. A section of the sheaf of `F`
over `U` that is followed by `TopCat.KPresheaf.kRestrict`, whose source is `F.obj.toPresheafObj U`,
gives a composite that `rw` can reassociate only once the `eqToHom` of this equation is put
between the two factors. That `eqToHom` is an identity, and
`TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp` removes it again in a proof. Read in
this way, the sheaf of a morphism of K-sheaves acts on components by that morphism
(`TopCat.sheafEquivKSheaf_inverse_map_hom_app_comp_kRestrict`), and the inverse of the unit at a
sheaf sends a compatible family of germs to the section with those germs
(`TopCat.sheafEquivKSheaf_unitIso_inv_app_hom_app_comp_kGerm`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.1.8 (sheaves and K-sheaves).
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u v w

namespace TopCat

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} [Limits.HasLimitsOfSize.{w, w} C]
  [Limits.HasColimitsOfSize.{w, w} C] [T2Space X] [LocallyCompactSpace X]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [(forget C).ReflectsIsomorphisms]
  [Limits.PreservesLimitsOfSize.{w, w} (forget C)]
  [Limits.PreservesFilteredColimitsOfSize.{w, w} (forget C)]

variable (C X) in
/-- The sections over an open set `U` of the sheaf `(TopCat.sheafEquivKSheaf C X).inverse.obj F`
attached to a K-sheaf `F` are `F.obj.toPresheafObj U`, the source of the components
`F.obj.kRestrict U K h` on compact sets `K ⊆ U`. -/
theorem sheafEquivKSheaf_inverse_obj_obj_obj (F : KSheaf C X) (U : Opens X) :
    ((sheafEquivKSheaf C X).inverse.obj F).obj.obj (op U) = F.obj.toPresheafObj U :=
  (rfl)

/-- The `eqToHom` of `TopCat.sheafEquivKSheaf_inverse_obj_obj_obj` is an identity: followed by a
morphism `g` out of `F.obj.toPresheafObj U`, such as a component `F.obj.kRestrict U K h`, it
gives `g`, now read as a morphism out of the sections over `U` of the sheaf of `F`. -/
theorem eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp (F : KSheaf C X) (U : Opens X) {Z : C}
    (g : F.obj.toPresheafObj U ⟶ Z) :
    eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C X F U) ≫ g = g :=
  (eq_whisker (eqToHom_refl _ _) g).trans (Category.id_comp g)

/-- The sheaf of a morphism `φ : F ⟶ G` of K-sheaves acts on components by `φ`: a section over `U`
of the sheaf of `F`, carried to the sheaf of `G` and read on a compact `K ⊆ U`, is its component on
`K` followed by `φ` on `K`. Both components are read through the `eqToHom` of
`TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`. -/
@[reassoc]
theorem sheafEquivKSheaf_inverse_map_hom_app_comp_kRestrict {F G : KSheaf C X} (φ : F ⟶ G)
    (U : Opens X) (K : Compacts X) (h : (K : Set X) ⊆ U) :
    ((sheafEquivKSheaf C X).inverse.map φ).hom.app (op U) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C X G U) ≫ G.obj.kRestrict U K h =
      eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C X F U) ≫ F.obj.kRestrict U K h ≫
        φ.hom.app (op K) := by
  rw [eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
  exact (congrArg (fun ψ ↦ ψ.app (op U) ≫ G.obj.kRestrict U K h)
    (sheafEquivKSheaf_inverse_map_hom C X φ)).trans
    (KPresheaf.toPresheafFunctorMap_app_kRestrict φ.hom U K h)

/-- Let `φ : F ⟶ G` be a morphism from a sheaf `F` to the sheaf of a K-sheaf `G`. The morphism of
K-sheaves that it gives, from the K-sheaf of `F` to `G` (the K-sheaf of `φ` followed by the counit
of `TopCat.sheafEquivKSheaf`), sends the germ along a compact `K ⊆ U` of a section of `F` over
`U` to the component on `K` of the image of that section under `φ`. -/
theorem kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app {F : Sheaf C X}
    {G : KSheaf C X} (φ : F ⟶ (sheafEquivKSheaf C X).inverse.obj G) (K : Compacts X)
    (U : Opens X) (h : (K : Set X) ⊆ U) :
    Presheaf.kGerm F.obj K U h ≫ ((sheafEquivKSheaf C X).functor.map φ ≫
        (sheafEquivKSheaf C X).counitIso.hom.app G).hom.app (op K) =
      φ.hom.app (op U) ≫ eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C X G U) ≫
        G.obj.kRestrict U K h := by
  -- `erw`: the K-presheaf of `F` is the K-sheaf of `F`, the source of the counit, only after
  -- unfolding `TopCat.sheafEquivKSheaf`
  erw [NatTrans.comp_app, sheafEquivKSheaf_functor_map_hom,
    sheafEquivKSheaf_counitIso_hom_app_hom, Presheaf.toKPresheafFunctorMap_app,
    Presheaf.kGerm_toKPresheafFunctorMapApp_assoc, KPresheaf.kGerm_toPresheafCounit_app]
  rw [eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
  -- the K-presheaf of the K-sheaf `G` is `G.obj`, by definition of the inclusion of K-sheaves
  rfl

-- The target of the germ is the K-presheaf of the presheaf of `F`, which is the source of the
-- component of the morphism of K-sheaves only after unfolding `TopCat.sheafEquivKSheaf`. So
-- `reassoc` cannot reassociate the left side, and the `_assoc` form is stated by hand.
theorem kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app_assoc {F : Sheaf C X}
    {G : KSheaf C X} (φ : F ⟶ (sheafEquivKSheaf C X).inverse.obj G) (K : Compacts X)
    (U : Opens X) (h : (K : Set X) ⊆ U) {Z : C} (g : G.obj.obj (op K) ⟶ Z) :
    Presheaf.kGerm F.obj K U h ≫ ((sheafEquivKSheaf C X).functor.map φ ≫
        (sheafEquivKSheaf C X).counitIso.hom.app G).hom.app (op K) ≫ g =
      φ.hom.app (op U) ≫ eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C X G U) ≫
        G.obj.kRestrict U K h ≫ g :=
  ((Category.assoc _ _ _).symm.trans
    (eq_whisker (kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app φ K U h) g)).trans
    ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))

/-- For a sheaf `F`, the inverse of the unit of `TopCat.sheafEquivKSheaf` at `F` sends a section
over `U` of the sheaf of the K-sheaf of `F` to the section of `F` whose germ along each compact
`K ⊆ U` is the component of the given section on `K`. -/
@[reassoc]
theorem sheafEquivKSheaf_unitIso_inv_app_hom_app_comp_kGerm (F : Sheaf C X) (U : Opens X)
    (K : Compacts X) (h : (K : Set X) ⊆ U) :
    ((sheafEquivKSheaf C X).unitIso.inv.app F).hom.app (op U) ≫ Presheaf.kGerm F.obj K U h =
      (Presheaf.toKPresheaf F.obj).kRestrict U K h := by
  rw [← Presheaf.toKPresheafUnit_app_kRestrict, ← Category.assoc,
    sheafEquivKSheaf_unitIso_inv_app_hom]
  -- the instance is given by hand: it is the one that the inverse of the unit was built with, and
  -- instance search does not find it for the presheaf of a sheaf
  exact (eq_whisker (NatTrans.congr_app (@IsIso.inv_hom_id _ _ _ _ _
    (Presheaf.IsSheaf.isIso_toKPresheafUnit F.property)) (op U)) _).trans (Category.id_comp _)

end TopCat
