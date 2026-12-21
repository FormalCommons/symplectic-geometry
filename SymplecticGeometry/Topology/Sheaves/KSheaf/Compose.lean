/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk

/-!
# Composing K-sheaves with a functor

Let `G : C ⥤ D` be a functor that preserves limits and filtered colimits. On a locally compact
Hausdorff space, composing a K-sheaf `F` with `G` gives a K-sheaf `F ⋙ G` (Tau Ceti's
`TopCat.KPresheaf.IsKSheaf.comp`), and composing a sheaf with `G` gives a sheaf (Mathlib's
`CategoryTheory.sheafCompose`). These two operations agree under Tau Ceti's equivalence
`TopCat.sheafEquivKSheaf` of sheaves and K-sheaves: the sheaf of `F`, composed with `G`, is the
sheaf of `F ⋙ G`, naturally in `F`. On sections over an open `U`, both are limits of the values of
`F ⋙ G` on the compact subsets of `U`, and the isomorphism is Tau Ceti's
`TopCat.KPresheaf.toPresheafCompIso`.

On stalks it is the identity of `G(F({x}))`, read through `TopCat.Presheaf.stalkCompIso` and
`TopCat.KSheaf.sheafStalkIso`
(`TopCat.KSheaf.stalkFunctor_map_sheafComposeIso_hom_app_comp_sheafStalkIso_hom`).

The main example is the twist `Hom(L, -) = ihom L` of K-sheaves of modules by a finitely
presented module `L` (`ModuleCat.preservesFilteredColimits_ihom`).

## Main definitions

* `TopCat.KSheaf.compose`: the functor `F ↦ F ⋙ G` on K-sheaves.
* `TopCat.KSheaf.sheafComposeIso`: the sheaf of `F`, composed with `G`, is the sheaf of
  `F ⋙ G`.

## Main results

* `TopCat.KSheaf.sheafComposeIso_hom_app_hom_app_kRestrict`: the isomorphism on sections.
* `TopCat.KSheaf.stalkFunctor_map_sheafComposeIso_hom_app_comp_sheafStalkIso_hom`: the
  isomorphism on stalks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Lemma A.1.8.
-/

public section

universe w u v

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.KSheaf

variable {C : Type u} [Category.{w} C] {D : Type v} [Category.{w} D] {X : TopCat.{w}}
  [T2Space X] [LocallyCompactSpace X] (G : C ⥤ D)
  [PreservesLimitsOfSize.{w, w} G] [PreservesFilteredColimitsOfSize.{w, w} G]

/-- Composing K-sheaves with a functor `G` that preserves limits and filtered colimits: the
K-sheaf `F ⋙ G` (`TopCat.KPresheaf.IsKSheaf.comp`). -/
@[expose] noncomputable def compose : KSheaf C X ⥤ KSheaf D X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj G)
    fun F ↦ F.property.comp G

@[simp]
lemma compose_obj_obj (F : KSheaf C X) : ((compose G).obj F).obj = F.obj ⋙ G :=
  (rfl)

@[simp]
lemma compose_map_hom {F F' : KSheaf C X} (φ : F ⟶ F') :
    ((compose G).map φ).hom = Functor.whiskerRight φ.hom G :=
  (rfl)

variable [HasLimitsOfSize.{w, w} C] [HasColimitsOfSize.{w, w} C]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [(forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (forget C)] [PreservesFilteredColimitsOfSize.{w, w} (forget C)]
  [HasLimitsOfSize.{w, w} D] [HasColimitsOfSize.{w, w} D]
  {FD : D → D → Type*} {CD : D → Type w} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)]
  [ConcreteCategory D FD] [(forget D).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (forget D)] [PreservesFilteredColimitsOfSize.{w, w} (forget D)]

/-- **Composing with a functor commutes with taking sheaves of K-sheaves.** For a functor `G`
that preserves limits and filtered colimits, the sheaf of a K-sheaf `F`, composed with `G`, is the
sheaf of the K-sheaf `F ⋙ G`, naturally in `F`. On sections over `U` it sends the image under `G`
of a section to the section whose components on the compact subsets of `U` are the images under
`G` of its components (`sheafComposeIso_hom_app_hom_app_kRestrict`). -/
noncomputable def sheafComposeIso :
    (sheafEquivKSheaf C X).inverse ⋙ sheafCompose _ G ≅
      compose G ⋙ (sheafEquivKSheaf D X).inverse :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (F.obj.toPresheafCompIso G)) fun {F F'} φ ↦
    ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun ⟨U⟩ ↦
      KPresheaf.toPresheaf_hom_ext (F'.obj ⋙ G) fun K hK ↦ by
        -- The components of the four morphisms, through the definitions of `sheafCompose`, of
        -- the inverse of `sheafEquivKSheaf`, of `compose` and of `ObjectProperty.isoMk`.
        change (G.map ((KPresheaf.toPresheafFunctorMap φ.hom).app (op U)) ≫
            (F'.obj.toPresheafCompIso G).hom.app (op U)) ≫ KPresheaf.kRestrict (F'.obj ⋙ G) U K hK =
          ((F.obj.toPresheafCompIso G).hom.app (op U) ≫
            (KPresheaf.toPresheafFunctorMap (Functor.whiskerRight φ.hom G)).app (op U)) ≫
              KPresheaf.kRestrict (F'.obj ⋙ G) U K hK
        rw [Category.assoc, Category.assoc, KPresheaf.toPresheafCompIso_hom_app_kRestrict,
          ← G.map_comp, KPresheaf.toPresheafFunctorMap_app, KPresheaf.toPresheafFunctorMap_app,
          KPresheaf.toPresheafFunctorMap_app_kRestrict,
          KPresheaf.toPresheafFunctorMap_app_kRestrict,
          KPresheaf.toPresheafCompIso_hom_app_kRestrict_assoc, G.map_comp,
          Functor.whiskerRight_app]

/-- `sheafComposeIso` on sections: it sends the image under `G` of a section of the sheaf of `F`
over `U` to the section of the sheaf of `F ⋙ G` whose component on a compact `K ⊆ U` is the image
under `G` of the component of the given section. -/
@[reassoc]
theorem sheafComposeIso_hom_app_hom_app_kRestrict (F : KSheaf C X) (U : Opens X)
    (K : Compacts X) (h : (K : Set X) ⊆ U) :
    ((sheafComposeIso G).hom.app F).hom.app (op U) ≫ KPresheaf.kRestrict (F.obj ⋙ G) U K h =
      G.map (F.obj.kRestrict U K h) :=
  KPresheaf.toPresheafCompIso_hom_app_kRestrict G F.obj U K h

/-- `sheafComposeIso` on stalks. At a point `x`, read the stalk of the sheaf of `F` composed with
`G` as `G` of the stalk of the sheaf of `F` (`TopCat.Presheaf.stalkCompIso`), then as `G(F({x}))`
(`TopCat.KSheaf.sheafStalkIso`), and the stalk of the sheaf of `F ⋙ G` as `(F ⋙ G)({x})`: the map
that `sheafComposeIso` gives is the identity. -/
@[reassoc]
theorem stalkFunctor_map_sheafComposeIso_hom_app_comp_sheafStalkIso_hom (F : KSheaf C X) (x : X) :
    (Presheaf.stalkFunctor D x).map ((sheafComposeIso G).hom.app F).hom ≫
        (sheafStalkIso ((compose G).obj F) x).hom =
      (Presheaf.stalkCompIso G x ((sheafEquivKSheaf C X).inverse.obj F).presheaf).hom ≫
        G.map (sheafStalkIso F x).hom := by
  refine Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  simp only [Functor.comp_obj, Presheaf.stalkFunctor_map_germ_assoc, germ_sheafStalkIso_hom,
    sheafCompose_obj_obj]
  -- the component of `F` on `{x}` has as source the sections of `F.obj.toPresheaf`, which are
  -- those of the sheaf only by unfolding, so the steps are composed as terms
  exact (sheafComposeIso_hom_app_hom_app_kRestrict G F U {x} _).trans
    (((congrArg G.map (germ_sheafStalkIso_hom F x U hx)).symm.trans (G.map_comp _ _)).trans
      (Presheaf.germ_stalkCompIso_hom_assoc G x _ U hx _).symm)

end TopCat.KSheaf

end
