/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
public import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom

/-!
# Stalks of the restriction of a sheaf composed with a functor

For a functor `G : A ⥤ B`, an open set `U` of a space `X` and a sheaf `F` on `X` with values in
`A`, composing with `G` commutes with restricting to `U`: this is
`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso` for the functor
`IsOpenMap.functor` of the inclusion of `U`. At a point `x` of `U`, the stalks of `G ∘ F|_U` and
`(G ∘ F)|_U` are both `G(F_x)`, through `TopCat.Presheaf.stalkCompIso` and
`TopologicalSpace.Opens.sheafRestrictStalkIso`, and this file shows that the isomorphism is the
identity there, with its form on germs for the twist `Hom(L, F)` of a sheaf of modules by a
module `L`.

## Main declarations

* `Opens.stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom`:
  the isomorphism `G ∘ F|_U ≅ (G ∘ F)|_U` on stalks, with its form for the inverse,
  `Opens.stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom`, and its
  form for the twist by a module,
  `Opens.stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_ihom_germ_apply`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe v w u

namespace TopologicalSpace.Opens

section Stalk

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B] [HasColimits A]
  [HasColimits B] (G : A ⥤ B) {X : TopCat.{u}} (U : Opens X)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology (TopCat.of U)).HasSheafCompose G] (x : U)
  [PreservesColimitsOfShape (OpenNhds (X := TopCat.of U) x)ᵒᵖ G]
  [PreservesColimitsOfShape (OpenNhds (x : X))ᵒᵖ G]

/-- At a point `x` of `U`, read the stalks of the restrictions to `U` as stalks on `X` through
`sheafRestrictStalkIso`, and the stalks of the composites with `G` as `G` applied to stalks
through `TopCat.Presheaf.stalkCompIso`: then the stalk map at `x` of the isomorphism
`G ∘ F|_U ≅ (G ∘ F)|_U`, which is `Functor.sheafPushforwardContinuousCompSheafComposeIso` for
the functor `IsOpenMap.functor` of the inclusion of `U`, is the identity of `G(F_x)`. -/
@[reassoc]
theorem stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom
    (F : X.Sheaf A) :
    (TopCat.Presheaf.stalkFunctor B (X := TopCat.of U) x).map
        ((U.isOpenEmbedding_ofHomVal.functor.sheafPushforwardContinuousCompSheafComposeIso G _
          _).hom.app F).hom ≫
        (U.sheafRestrictStalkIso ((sheafCompose _ G).obj F) x).hom ≫
          (TopCat.Presheaf.stalkCompIso G (x : X) F.presheaf).hom =
      (TopCat.Presheaf.stalkCompIso G (X := TopCat.of U) x (U.sheafRestrict.obj F).obj).hom ≫
        G.map (U.sheafRestrictStalkIso F x).hom := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun W hx ↦ ?_
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    Functor.sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app]
  -- The composites with `sheafCompose` and `U.sheafRestrict`, in either order, have the same
  -- sections, but `rw` cannot pass from one to the other inside the types of the morphisms, so the
  -- steps are chained as terms.
  refine (Category.id_comp _).trans <|
    ((germ_sheafRestrictStalkIso_hom_assoc U ((sheafCompose _ G).obj F) W x hx _).trans
      (TopCat.Presheaf.germ_stalkCompIso_hom G (x : X) F.presheaf _ _)).trans <|
    ((TopCat.Presheaf.germ_stalkCompIso_hom_assoc G (X := TopCat.of U) x
      (U.sheafRestrict.obj F).obj W hx _).trans <|
      (G.map_comp _ _).symm.trans (congrArg G.map (germ_sheafRestrictStalkIso_hom U F W x hx))).symm

/-- `stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom` for the inverse:
read through the same identifications of stalks, the stalk map at `x` of the isomorphism
`(G ∘ F)|_U ≅ G ∘ F|_U` is also the identity of `G(F_x)`. It is stated with the stalk map
first, so that its `_assoc` form rewrites a composite that starts with it. -/
theorem stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom
    (F : X.Sheaf A) :
    (TopCat.Presheaf.stalkFunctor B (X := TopCat.of U) x).map
        ((U.isOpenEmbedding_ofHomVal.functor.sheafPushforwardContinuousCompSheafComposeIso G _
          _).inv.app F).hom ≫
        (TopCat.Presheaf.stalkCompIso G (X := TopCat.of U) x (U.sheafRestrict.obj F).obj).hom =
      (U.sheafRestrictStalkIso ((sheafCompose _ G).obj F) x).hom ≫
        (TopCat.Presheaf.stalkCompIso G (x : X) F.presheaf).hom ≫
          G.map (U.sheafRestrictStalkIso F x).inv := by
  rw [← Functor.mapIso_inv, ← Category.assoc (U.sheafRestrictStalkIso _ x).hom]
  refine (Iso.eq_comp_inv _).2 ?_
  refine (Category.assoc _ _ _).trans ?_
  -- `erw`, and `refine` in place of `rw` above: as in
  -- `stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom`, the objects of
  -- these composites agree only by unfolding, which `rw` does not see
  erw [← stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom,
    ← Functor.map_comp_assoc, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app]
  -- the identity of the sheaf is the identity of its presheaf
  erw [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  -- the two sides agree only by unfolding, for the same reason
  rfl

/-- `stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom_assoc
    (F : X.Sheaf A) {Z : B} (h : _ ⟶ Z) :
    (TopCat.Presheaf.stalkFunctor B (X := TopCat.of U) x).map
        ((U.isOpenEmbedding_ofHomVal.functor.sheafPushforwardContinuousCompSheafComposeIso G _
          _).inv.app F).hom ≫
        (TopCat.Presheaf.stalkCompIso G (X := TopCat.of U) x (U.sheafRestrict.obj F).obj).hom ≫ h =
      (U.sheafRestrictStalkIso ((sheafCompose _ G).obj F) x).hom ≫
        (TopCat.Presheaf.stalkCompIso G (x : X) F.presheaf).hom ≫
          G.map (U.sheafRestrictStalkIso F x).inv ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom G U x
      F) h).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))

end Stalk

section Ihom

variable {X : TopCat.{u}} (U : Opens X) (x : U) {k : Type u} [CommRing k] (L : ModuleCat.{u} k)
  [PreservesColimitsOfShape (OpenNhds (X := TopCat.of U) x)ᵒᵖ (ihom L)]
  [PreservesColimitsOfShape (OpenNhds (x : X))ᵒᵖ (ihom L)]

/-- For the twist `Hom(L, F)` of a sheaf `F` of `k`-modules by a `k`-module `L`, read the stalks
at a point `x` of `U` as in
`stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom`: the stalk map at
`x` of the isomorphism `Hom(L, F|_U) ≅ Hom(L, F)|_U` sends the germ of a section `φ : L ⟶ F(V)`
over an open `V` of `U` to the linear map `L ⟶ F_x`, `l ↦ germ_x (φ l)`. -/
theorem stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_ihom_germ_apply
    (F : X.Sheaf (ModuleCat.{u} k)) (V : Opens U) (hx : x ∈ V)
    (φ : ((sheafCompose _ (ihom L)).obj (U.sheafRestrict.obj F)).obj.obj (op V)) (l : L) :
    ((TopCat.Presheaf.stalkCompIso (ihom L) (x : X) F.presheaf).hom
        ((U.sheafRestrictStalkIso ((sheafCompose _ (ihom L)).obj F) x).hom
          ((TopCat.Presheaf.stalkFunctor _ (X := TopCat.of U) x).map
            ((U.isOpenEmbedding_ofHomVal.functor.sheafPushforwardContinuousCompSheafComposeIso
              (ihom L) _ _).hom.app F).hom
            (TopCat.Presheaf.germ (X := TopCat.of U)
              ((sheafCompose _ (ihom L)).obj (U.sheafRestrict.obj F)).obj V x hx φ)))).hom l =
      F.presheaf.germ (U.isOpenEmbedding_ofHomVal.functor.obj V) x
        ((IsOpenMap.apply_mem_functor_obj_iff U.isOpenEmbedding_ofHomVal.isOpenMap
          U.isOpenEmbedding_ofHomVal.injective).2 hx)
        ((φ : L ⟶ (U.sheafRestrict.obj F).obj.obj (op V)).hom l) := by
  -- As in `stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom`, the steps
  -- are chained as terms: the left side is that lemma applied to the germ of `φ`, but `rw` cannot
  -- see it as such, since Mathlib states `sheafRestrictStalkIso` through `U.sheafRestrict` and not
  -- through its `sheafPushforwardContinuous`. The last step is that `ihom L` maps a morphism `g` to
  -- postcomposition with `g` (`ModuleCat.ihom_map_hom_apply`).
  refine (congrArg (fun m ↦ (m (TopCat.Presheaf.germ (X := TopCat.of U)
    ((sheafCompose _ (ihom L)).obj (U.sheafRestrict.obj F)).obj V x hx φ)).hom l)
    (stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom (ihom L) U x
      F)).trans ?_
  exact (congrArg (fun m ↦ (m φ).hom l)
    ((TopCat.Presheaf.germ_stalkCompIso_hom_assoc (ihom L) (X := TopCat.of U) x
      (U.sheafRestrict.obj F).obj V hx _).trans <|
      ((ihom L).map_comp _ _).symm.trans
        (congrArg (ihom L).map (germ_sheafRestrictStalkIso_hom U F V x hx)))).trans
    (ModuleCat.ihom_map_hom_apply _ φ l)

end Ihom

end TopologicalSpace.Opens

end
