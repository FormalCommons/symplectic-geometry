/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange
public import SymplecticGeometry.Topology.Sheaves.Compose

/-!
# The pullback along the inverse of a homeomorphism and composing a sheaf with a functor

For an isomorphism `H : X ≅ Y` of topological spaces, `TopCat.Sheaf.pullbackInvIsoPushforwardHom`
identifies the sheaf pullback along `H.inv` with the sheaf pushforward along `H.hom`. For a
functor `G` that preserves the colimits defining stalks, composing a sheaf with `G` commutes with
both: with the pullback by `TopCat.Sheaf.pullbackSheafComposeIso`, and with the pushforward by
`TopCat.Sheaf.pushforwardSheafComposeIso`. This file shows that the identification is compatible
with these two isomorphisms: at a sheaf `F` on `X`, the morphism
`H.inv^* (G ∘ F) ⟶ H.hom_* (G ∘ F)` at `G ∘ F` is the composite of moving `G` past the pullback,
`G` applied to the morphism at `F`, and moving `G` back past the pushforward
(`TopCat.Sheaf.pullbackInvIsoPushforwardHom_hom_app_sheafCompose_obj`). The form
`pullbackInvIsoPushforwardHom_hom_app_sheafCompose_obj_comp_pushforwardSheafComposeIso_inv`, in
the namespace `TopCat.Sheaf`, compares the two morphisms `H.inv^* (G ∘ F) ⟶ G ∘ H.hom_* F`.

The proof compares the two sides on stalks, where each of the maps involved is described: the
identification is the identity on stalks
(`TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app`),
and so are, up to `TopCat.Presheaf.stalkCompIso`, the isomorphisms that move `G`.
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits Topology

universe u v w

namespace TopCat.Sheaf

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {X Y : TopCat.{u}} (H : X ≅ Y)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]
  [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]

/-- For a sheaf `F` on `X`, the morphism `H.inv^* (G ∘ F) ⟶ H.hom_* (G ∘ F)` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` at `G ∘ F` is the isomorphism
`H.inv^* (G ∘ F) ≅ G ∘ H.inv^* F` of `TopCat.Sheaf.pullbackSheafComposeIso`, followed by `G`
applied to the morphism `H.inv^* F ⟶ H.hom_* F` at `F`, and by the isomorphism
`G ∘ H.hom_* F ≅ H.hom_* (G ∘ F)` of `TopCat.Sheaf.pushforwardSheafComposeIso`. -/
@[reassoc]
theorem pullbackInvIsoPushforwardHom_hom_app_sheafCompose_obj (F : X.Sheaf A) :
    (pullbackInvIsoPushforwardHom B H).hom.app ((sheafCompose _ G).obj F) =
      (pullbackSheafComposeIso G H.inv).hom.app F ≫
        (sheafCompose _ G).map ((pullbackInvIsoPushforwardHom A H).hom.app F) ≫
          (pushforwardSheafComposeIso G H.hom F).hom := by
  rw [pullbackSheafComposeIso_hom, pushforwardSheafComposeIso_hom]
  refine hom_ext_pushforward_of_stalkFunctor_map fun x ↦ ?_
  have := Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing B
    ((isIso_iff_isHomeomorph H.hom).1 inferInstance).isInducing ((sheafCompose _ G).obj F).obj x
  -- The steps are chained as terms: `rw` and `simp` with these equations give motives that are
  -- not type-correct, since the composites are of morphisms whose types agree only up to
  -- unfolding `Functor.comp_obj`.
  have hm : (Presheaf.stalkFunctor B (H.hom x)).map
      ((pullbackSheafComposeComparison G H.inv).app F ≫
        (sheafCompose _ G).map ((pullbackInvIsoPushforwardHom A H).hom.app F) ≫
          ((Opens.map H.hom).sheafPushforwardContinuousCompSheafComposeIso G _ _).hom.app F).hom =
      (Presheaf.stalkFunctor B (H.hom x)).map ((pullbackSheafComposeComparison G H.inv).app F).hom ≫
        (Presheaf.stalkFunctor B (H.hom x)).map
          ((sheafCompose _ G).map ((pullbackInvIsoPushforwardHom A H).hom.app F)).hom ≫
        (Presheaf.stalkFunctor B (H.hom x)).map
        (((Opens.map H.hom).sheafPushforwardContinuousCompSheafComposeIso G _ _).hom.app F).hom :=
    (congrArg (Presheaf.stalkFunctor B _).map (ObjectProperty.FullSubcategory.comp_hom ..)).trans
    (((Presheaf.stalkFunctor B _).map_comp _ _).trans (whisker_eq _
      ((congrArg _ (ObjectProperty.FullSubcategory.comp_hom ..)).trans
        ((Presheaf.stalkFunctor B _).map_comp _ _))))
  refine (cancel_mono (Presheaf.stalkPushforward B H.hom ((sheafCompose _ G).obj F).obj x ≫
    (Presheaf.stalkCompIso G x F.presheaf).hom)).1 ?_
  refine (cancel_epi (stalkPullbackIso B H.inv ((sheafCompose _ G).obj F) (H.hom x)).hom).1 ?_
  -- the left side is `G` applied to the identification of the stalks of `F` at `H.inv (H.hom x)`
  -- and at `x`
  refine (whisker_eq _ (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((eq_whisker (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app
      B H ((sheafCompose _ G).obj F) x) _).trans
    ((Presheaf.stalkSpecializes_comp_stalkCompIso_hom G x F.presheaf _).trans ?_)))
  -- and so is the right side
  refine Eq.symm ((whisker_eq _ (eq_whisker hm _)).trans ?_)
  refine (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (Category.assoc _ _ _)))).trans ?_
  refine (whisker_eq _ (whisker_eq _
    (stalkFunctor_map_sheafCompose_map_comp_sheafPushforwardContinuousCompSheafComposeIso_hom_app
      G H.hom ((pullbackInvIsoPushforwardHom A H).hom.app F) x))).trans ?_
  refine (whisker_eq _ (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (eq_whisker
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackSheafComposeComparison_app_hom G H.inv F
      (H.hom x)) _).trans ?_
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  exact ((whisker_eq _ (G.map_comp _ _).symm).trans (G.map_comp _ _).symm).trans (congrArg G.map
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app A H F x))

/-- For a sheaf `F` on `X`, the two morphisms `H.inv^* (G ∘ F) ⟶ G ∘ H.hom_* F` agree: the
morphism `H.inv^* (G ∘ F) ⟶ H.hom_* (G ∘ F)` of `TopCat.Sheaf.pullbackInvIsoPushforwardHom` at
`G ∘ F` followed by the inverse of the isomorphism `G ∘ H.hom_* F ≅ H.hom_* (G ∘ F)` of
`TopCat.Sheaf.pushforwardSheafComposeIso`, and the isomorphism `H.inv^* (G ∘ F) ≅ G ∘ H.inv^* F`
of `TopCat.Sheaf.pullbackSheafComposeIso` followed by `G` applied to the morphism at `F`. -/
@[reassoc]
theorem pullbackInvIsoPushforwardHom_hom_app_sheafCompose_obj_comp_pushforwardSheafComposeIso_inv
    (F : X.Sheaf A) :
    (pullbackInvIsoPushforwardHom B H).hom.app ((sheafCompose _ G).obj F) ≫
        (pushforwardSheafComposeIso G H.hom F).inv =
      (pullbackSheafComposeIso G H.inv).hom.app F ≫
        (sheafCompose _ G).map ((pullbackInvIsoPushforwardHom A H).hom.app F) := by
  simp [pullbackInvIsoPushforwardHom_hom_app_sheafCompose_obj]

end TopCat.Sheaf

end
