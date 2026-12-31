/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange.Basic
public import SymplecticGeometry.Topology.Category.TopCat.IsIso

/-!
# The base change morphism along isomorphisms of spaces

For a commutative square `f' ≫ H.hom = H'.hom ≫ f` whose horizontal maps are isomorphisms
`H : Y' ≅ Y` and `H' : X' ≅ X` of topological spaces, the base change morphism
`TopCat.Sheaf.pullbackPushforwardBaseChange` of
`SymplecticGeometry.Topology.Sheaves.BaseChange.Basic` is an isomorphism, since an isomorphism of
spaces is a surjective inducing map.

For an isomorphism `H : X ≅ Y` of spaces, such as `TopCat.isoOfHomeo e` for a homeomorphism
`e`, the base change isomorphism of the square `𝟙 X ≫ 𝟙 X = H.hom ≫ H.inv`, composed with the
identifications `(𝟙 X)_* ≅ 𝟭` and `(𝟙 X)^* ≅ 𝟭` (`TopCat.Sheaf.pushforwardId`,
`TopCat.Sheaf.pullbackIdIso`), is a natural isomorphism `H.inv^* ≅ H.hom_*` between the pullback
along the inverse and the pushforward. On stalks it is the identity, by the description of the base
change morphism at the points `i' x'` and the same statement for the two identifications
(`TopCat.Sheaf.stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward`,
`TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app`).
It is the isomorphism that Tau Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` gives for any
adjunction `Opens.map H.hom ⊣ Opens.map H.inv`, such as that of `Opens.mapMapIso H`. Both are
left adjoints of `H.inv_*`, so it is enough that ours carries
the unit of `H.inv^* ⊣ H.inv_*` to that of `H.hom_* ⊣ H.inv_*`, which reduces, on sections, to
two restrictions of the sheaf between the same opens.

For a commutative square `f' ≫ H.hom = H'.hom ≫ f` as above, the isomorphism
`H'.inv^* ≅ H'.hom_*` at `f'^* G` is the
identification `H'.inv^* f'^* ≅ f^* H.inv^*` of the pullbacks along the two sides of the square
`H'.inv ≫ f' = f ≫ H.inv`, followed by `f^*` of the isomorphism for `H` and by the base change
morphism of the square. Both sides are compared on the stalks at the points `H'.hom x'`, where each
factor has a description: all of them come down to the identifications
`TopCat.Presheaf.stalkSpecializes` of the stalks of `G` at equal points.

## Main declarations

* `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso`: the base change isomorphism of a
  commutative square whose horizontal maps are isomorphisms `H` and `H'` of spaces, and
  `pullbackPushforwardBaseChangeIsoOfIso_inv_naturality` for the naturality of its inverse.
* `TopCat.Sheaf.pullbackInvIsoPushforwardHom`: for an isomorphism `H : X ≅ Y` of spaces, the
  natural isomorphism `H.inv^* ≅ H.hom_*`, with `TopCat.Sheaf.pullbackInvIsoPushforwardHom_hom_app`
  for its morphism and
  `TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app`
  for its action on stalks, and
  `stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp` for its
  action on stalks when followed by the pushforward of a morphism `S : G ⟶ F` and an isomorphism
  `H.hom_* F ≅ G'`, as the stalk map of `S` and `TopCat.Presheaf.stalkIsoOfPushforwardIso`, and
`stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp_of_homeomorph`
  for the same with `TopCat.Sheaf.stalkIsoOfHomeomorph`, for `H = TopCat.isoOfHomeo φ`;
  `TopCat.Sheaf.pullbackInvIsoPushforwardHom_eq_sheafPullbackIso`
  identifies it with Tau Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` for any adjunction
  `Opens.map H.hom ⊣ Opens.map H.inv`, such as that of `Opens.mapMapIso H`.
* `TopCat.Sheaf.pullbackInvIsoPushforwardHom_hom_app_pullback_obj`: for such a square, the
  isomorphism `H'.inv^* ≅ H'.hom_*` at `f'^* G` through that for `H` and the base change morphism
  of the square, and
  `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom` for
  the inverse of the base change isomorphism.

## References

* [R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3][Hartshorne1977]
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits Topology

universe u v

namespace TopCat.Sheaf

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X X' Y Y' : TopCat.{v}}
  {f' : X' ⟶ Y'} {i : Y' ⟶ Y} {i' : X' ⟶ X} {f : X ⟶ Y}

section IsoSquare

variable (H : Y' ≅ Y) (H' : X' ≅ X)

/-- For a commutative square `f' ≫ H.hom = H'.hom ≫ f` whose horizontal maps are isomorphisms
`H : Y' ≅ Y` and `H' : X' ≅ X` of topological spaces, the isomorphism
`f^* H.hom_* G ≅ H'.hom_* f'^* G`, natural in the sheaf `G` on `Y'`, whose `hom` is the base change
morphism `TopCat.Sheaf.pullbackPushforwardBaseChange`. It is
`TopCat.Sheaf.pullbackPushforwardBaseChangeIso` for this square, whose hypotheses hold because an
isomorphism of topological spaces is a surjective inducing map. -/
noncomputable def pullbackPushforwardBaseChangeIsoOfIso (h : f' ≫ H.hom = H'.hom ≫ f) :
    pushforward A H.hom ⋙ pullback A f ≅ pullback A f' ⋙ pushforward A H'.hom :=
  pullbackPushforwardBaseChangeIso A h (isInducing_of_isIso H.hom) (isInducing_of_isIso H'.hom)
    (ConcreteCategory.bijective_of_isIso H'.hom).2

theorem pullbackPushforwardBaseChangeIsoOfIso_def (h : f' ≫ H.hom = H'.hom ≫ f) :
    pullbackPushforwardBaseChangeIsoOfIso A H H' h =
      pullbackPushforwardBaseChangeIso A h (isInducing_of_isIso H.hom)
        (isInducing_of_isIso H'.hom) (ConcreteCategory.bijective_of_isIso H'.hom).2 :=
  (rfl)

@[simp]
theorem pullbackPushforwardBaseChangeIsoOfIso_hom (h : f' ≫ H.hom = H'.hom ≫ f) :
    (pullbackPushforwardBaseChangeIsoOfIso A H H' h).hom = pullbackPushforwardBaseChange A h := by
  rw [pullbackPushforwardBaseChangeIsoOfIso_def, pullbackPushforwardBaseChangeIso_hom]

/-- The base change morphism of a square whose horizontal maps are isomorphisms, followed by the
inverse of the isomorphism `pullbackPushforwardBaseChangeIsoOfIso` that it is, is the identity. -/
@[reassoc (attr := simp)]
theorem pullbackPushforwardBaseChange_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
    (h : f' ≫ H.hom = H'.hom ≫ f) (G : Y'.Sheaf A) :
    (pullbackPushforwardBaseChange A h).app G ≫
        (pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.app G = 𝟙 _ := by
  rw [← pullbackPushforwardBaseChangeIsoOfIso_hom A H H' h, Iso.hom_inv_id_app]

/-- Naturality of the inverse base change isomorphism `H'_* f'^* ≅ f^* H_*` of a square whose
horizontal maps are isomorphisms, at a morphism `α : F ⟶ G` of sheaves on `Y'`, with any
morphism `β` equal to `H_*` of `α` in its place on the right. -/
@[reassoc]
theorem pullbackPushforwardBaseChangeIsoOfIso_inv_naturality
    (h : f' ≫ H.hom = H'.hom ≫ f) {F G : Y'.Sheaf A} (α : F ⟶ G)
    {β : (pushforward A H.hom).obj F ⟶ (pushforward A H.hom).obj G}
    (hβ : (pushforward A H.hom).map α = β) :
    (pushforward A H'.hom).map ((pullback A f').map α) ≫
        (pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.app G =
      (pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.app F ≫ (pullback A f).map β := by
  subst hβ
  exact (pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.naturality α

end IsoSquare

section Iso

variable (H : X ≅ Y)

/-- For an isomorphism `H : X ≅ Y` of topological spaces, that is a homeomorphism (such as
`TopCat.isoOfHomeo e` for `e : X ≃ₜ Y`), the pullback of sheaves along `H.inv : Y ⟶ X` is
naturally isomorphic to the pushforward along `H.hom : X ⟶ Y`. It is the inverse of
`TopCat.Sheaf.pushforwardId`, then the base change isomorphism
`H.inv^* (𝟙 X)_* ≅ H.hom_* (𝟙 X)^*` of the square `𝟙 X ≫ 𝟙 X = H.hom ≫ H.inv`
(`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso`), then `TopCat.Sheaf.pullbackIdIso`. This is
the sheaf version of Mathlib's `TopCat.Presheaf.pullbackInvIsoPushforwardHom`. It equals Tau
Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` for any adjunction
`Opens.map H.hom ⊣ Opens.map H.inv`, such as that of `Opens.mapMapIso H`
(`TopCat.Sheaf.pullbackInvIsoPushforwardHom_eq_sheafPullbackIso`); the construction here is the
one that gives the description on stalks below. -/
noncomputable def pullbackInvIsoPushforwardHom :
    pullback A H.inv ≅ pushforward A H.hom :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (pushforwardId A).symm _ ≪≫
    pullbackPushforwardBaseChangeIsoOfIso A (Iso.refl X) H
      ((Category.comp_id _).trans H.hom_inv_id.symm) ≪≫
    Functor.isoWhiskerRight (pullbackIdIso A X) _ ≪≫ Functor.leftUnitor _

theorem pullbackInvIsoPushforwardHom_def :
    pullbackInvIsoPushforwardHom A H =
      (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (pushforwardId A).symm _ ≪≫
        pullbackPushforwardBaseChangeIsoOfIso A (Iso.refl X) H
          ((Category.comp_id _).trans H.hom_inv_id.symm) ≪≫
        Functor.isoWhiskerRight (pullbackIdIso A X) _ ≪≫ Functor.leftUnitor _ :=
  (rfl)

/-- At a sheaf `F` on `X`, the morphism `H.inv^* F ⟶ H.hom_* F` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` is the pullback along `H.inv` of the inverse of
`TopCat.Sheaf.pushforwardId` at `F`, followed by the base change morphism of the square
`𝟙 X ≫ 𝟙 X = H.hom ≫ H.inv` at `F` and by the pushforward along `H.hom` of
`TopCat.Sheaf.pullbackIdIso` at `F`. -/
theorem pullbackInvIsoPushforwardHom_hom_app (F : X.Sheaf A) :
    (pullbackInvIsoPushforwardHom A H).hom.app F =
      (pullback A H.inv).map ((pushforwardId A).inv.app F) ≫
        (pullbackPushforwardBaseChange A ((Category.comp_id _).trans H.hom_inv_id.symm)).app F ≫
        (pushforward A H.hom).map ((pullbackIdIso A X).hom.app F) := by
  simp only [pullbackInvIsoPushforwardHom_def, Iso.trans_hom, NatTrans.comp_app]
  rw [pullbackPushforwardBaseChangeIsoOfIso_hom]
  simp

/-- The isomorphism `H.inv^* ≅ H.hom_*` of `TopCat.Sheaf.pullbackInvIsoPushforwardHom` is Tau
Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` for any adjunction
`Opens.map H.hom ⊣ Opens.map H.inv` of the categories of opens, such as that of the equivalence
`Opens.mapMapIso H`. -/
theorem pullbackInvIsoPushforwardHom_eq_sheafPullbackIso
    (adj : Opens.map H.hom ⊣ Opens.map H.inv) :
    pullbackInvIsoPushforwardHom A H = adj.sheafPullbackIso A _ _ := by
  let adj₂ : pushforward A H.hom ⊣ pushforward A H.inv := adj.sheafPushforwardContinuous _ _
  rw [Adjunction.sheafPullbackIso_eq_leftAdjointUniq]
  -- both are left adjoints of `H.inv_*`: compare their adjoint transposes
  refine Iso.ext (NatTrans.ext (funext fun F ↦ ?_))
  apply ((pullbackPushforwardAdjunction A H.inv).homEquiv _ _).injective
  refine Eq.trans ?_ (Adjunction.homEquiv_leftAdjointUniq_hom_app
    (pullbackPushforwardAdjunction A H.inv) adj₂ F).symm
  rw [pullbackInvIsoPushforwardHom_hom_app, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]
  -- `erw`: the target is `((𝟙 X)^* ⋙ H.hom_*).obj F`, not `H.hom_* ((𝟙 X)^* F)`
  erw [homEquiv_pullbackPushforwardBaseChange_app]
  rw [pullbackPushforwardAdjunction_id_unit_app, Functor.map_comp, Category.assoc, Category.assoc,
    pushforwardCompPushforwardIso_hom_naturality_assoc,
    ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id_app]
  -- `erw`: the identity is that of `(𝟭 _).obj F`
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  -- on sections over `U`, both sides are restrictions of `F` between the same opens
  ext ⟨U⟩ : 3
  rw [← cancel_mono ((pushforwardObjObjIso H.inv ((pushforward A H.hom).obj F) U).hom ≫
    (pushforwardObjObjIso H.hom F ((Opens.map H.inv).obj U)).hom)]
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc,
    pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
    pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc]
  -- the object is `(𝟭 _).obj F`, which `rw` does not match with `F`
  refine (pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc F U _).trans ?_
  have hu : (adj₂.unit.app F).hom.app (op U) ≫
      (pushforwardObjObjIso H.inv ((pushforward A H.hom).obj F) U).hom ≫
        (pushforwardObjObjIso H.hom F ((Opens.map H.inv).obj U)).hom =
      F.obj.map (adj.op.unit.app (op U)) := by
    simp [adj₂, pushforwardObjObjIso_hom_def]
  rw [hu, ← F.obj.map_comp, ← F.obj.map_comp]
  exact congrArg F.obj.map (Subsingleton.elim _ _)

/-- On stalks, the isomorphism `H.inv^* F ≅ H.hom_* F` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` is the identity: at a point `x` of `X`, read through
`TopCat.Sheaf.stalkPullbackIso` for `H.inv` at `H.hom x` and Mathlib's comparison map
`TopCat.Presheaf.stalkPushforward` for `H.hom` at `x`, its map on the stalks at `H.hom x` is the
identification `TopCat.Presheaf.stalkSpecializes` of the stalks of `F` at the equal points
`H.inv (H.hom x)` and `x`. -/
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app
    (F : X.Sheaf A) (x : X) :
    (stalkPullbackIso _ H.inv F (H.hom x)).hom ≫
        (Presheaf.stalkFunctor A (H.hom x)).map ((pullbackInvIsoPushforwardHom A H).hom.app F).hom ≫
        F.presheaf.stalkPushforward A H.hom x =
      F.presheaf.stalkSpecializes (specializes_of_eq (by simp)) := by
  have h1 := stalkFunctor_map_pullbackPushforwardBaseChange_app A
    ((Category.comp_id _).trans H.hom_inv_id.symm) F x
  have h2 := (Iso.hom_comp_eq_id _).1
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app F x)
  have h3 := Presheaf.stalkPushforward_naturality (C := A) H.hom
    ((pullbackIdIso A X).hom.app F).hom x
  -- the steps go through `whisker_eq`: `rw` and `erw` with these equations give motives that
  -- are not type-correct
  rw [pullbackInvIsoPushforwardHom_hom_app, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp]
  refine (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (Category.assoc _ _ _)))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ h3))).trans ?_
  refine (whisker_eq _ (whisker_eq _ ((whisker_eq _ (whisker_eq _ h2)).trans h1))).trans ?_
  refine (stalkPullbackIso_hom_naturality_assoc H.inv ((pushforwardId A).inv.app F) (H.hom x)
    _).symm.trans ((whisker_eq _ (Iso.hom_inv_id_assoc _ _)).trans ?_)
  refine (Presheaf.stalkSpecializes_stalkFunctor_map_assoc _ _ _).symm.trans ?_
  exact (whisker_eq _ (stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward F x)).trans
    (Category.comp_id _)

/-- `stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app` followed by
a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite on the left is
-- spelled differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_assoc
    (F : X.Sheaf A) (x : X) {Z : A} (h : _ ⟶ Z) :
    (stalkPullbackIso _ H.inv F (H.hom x)).hom ≫
        (Presheaf.stalkFunctor A (H.hom x)).map ((pullbackInvIsoPushforwardHom A H).hom.app F).hom ≫
        F.presheaf.stalkPushforward A H.hom x ≫ h =
      F.presheaf.stalkSpecializes (specializes_of_eq (by simp)) ≫ h :=
  ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans <|
    eq_whisker (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app A H
      F x) h

/-- On stalks, the isomorphism `H.inv^* G ≅ H.hom_* G` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom`, followed by the pushforward along `H.hom` of a
morphism `S : G ⟶ F` and by an isomorphism `α : H.hom_* F ≅ G'`, is the stalk map of `S`
followed by the stalk isomorphism of `α`: at a point `y` of `Y`, read through
`TopCat.Sheaf.stalkPullbackIso` for `H.inv` at `y`, its map on the stalks at `y` is the stalk map
of `S` at `H.inv y`, followed by `TopCat.Presheaf.stalkIsoOfPushforwardIso` of `α` at `H.inv y`
and by the identification of the stalks of `G'` at the equal points `H.hom (H.inv y)` and
`y`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp
    {F G : X.Sheaf A} {G' : Y.Sheaf A} (α : (pushforward A H.hom).obj F ≅ G') (S : G ⟶ F)
    (y : Y) :
    (stalkPullbackIso _ H.inv G y).hom ≫
        (Presheaf.stalkFunctor A y).map
          ((pullbackInvIsoPushforwardHom A H).hom.app G ≫ (pushforward A H.hom).map S ≫
            α.hom).hom =
      (Presheaf.stalkFunctor A (H.inv y)).map S.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso (isInducing_of_isIso H.hom)
          ((forget A Y).mapIso α) (H.inv y)).hom ≫
        eqToHom (congrArg G'.presheaf.stalk (by simp)) := by
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso H.hom).2 y
  -- the passage between the stalks at `x` and at the equal point `H.inv (H.hom x)`, moved past
  -- the stalk maps
  have h3 : ∀ (x' : X) (hx : x = x'),
      G.presheaf.stalkSpecializes (specializes_of_eq hx) ≫
        (Presheaf.stalkFunctor A x).map S.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso (isInducing_of_isIso H.hom)
          ((forget A Y).mapIso α) x).hom =
      (Presheaf.stalkFunctor A x').map S.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso (isInducing_of_isIso H.hom)
          ((forget A Y).mapIso α) x').hom ≫
        eqToHom (congrArg G'.presheaf.stalk (congrArg H.hom hx.symm)) := by
    rintro _ rfl
    rw [Presheaf.stalkSpecializes_refl, Category.id_comp]
    -- `exact`: the identification of the stalks at `H.hom x` and `H.hom x` is the identity
    exact (whisker_eq _ (Category.comp_id _)).symm
  rw [ObjectProperty.FullSubcategory.comp_hom]
  refine (whisker_eq _ (Functor.map_comp _ _ _)).trans ?_
  rw [stalkFunctor_map_pushforward_map_comp_iso_hom (isInducing_of_isIso H.hom) α S x]
  exact (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_assoc
    A H G x _).trans (h3 _ (by simp))

/-- `stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp` for the
isomorphism `TopCat.isoOfHomeo φ` of a homeomorphism `φ : X ≃ₜ Y`, read through the stalk
isomorphism `TopCat.Sheaf.stalkIsoOfHomeomorph` of `α` at `(TopCat.isoOfHomeo φ).inv y`: that is
the stalk map of `S` at that point, followed by `stalkIsoOfHomeomorph` and by the identification of
the stalks of `G'` at the equal points `φ ((TopCat.isoOfHomeo φ).inv y)` and `y`. -/
@[reassoc]
theorem
stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp_of_homeomorph
    (φ : X ≃ₜ Y) {F G : X.Sheaf A} {G' : Y.Sheaf A}
    (α : (pushforward A (isoOfHomeo φ).hom).obj F ≅ G') (S : G ⟶ F) (y : Y) :
    (stalkPullbackIso _ (isoOfHomeo φ).inv G y).hom ≫
        (Presheaf.stalkFunctor A y).map
          ((pullbackInvIsoPushforwardHom A (isoOfHomeo φ)).hom.app G ≫
            (pushforward A (isoOfHomeo φ).hom).map S ≫ α.hom).hom =
      (Presheaf.stalkFunctor A ((isoOfHomeo φ).inv y)).map S.hom ≫
        (stalkIsoOfHomeomorph φ α ((isoOfHomeo φ).inv y)).hom ≫
        eqToHom (congrArg G'.presheaf.stalk (by simp)) :=
  (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp A
    (isoOfHomeo φ) α S y).trans (whisker_eq _
      ((eq_whisker (stalkIsoOfHomeomorph_hom_comp_eqToHom φ α _ (by simp)).symm _).trans
        ((Category.assoc _ _ _).trans (whisker_eq _ (eqToHom_trans _ _)))))

end Iso

section IsoSquare

variable (H : Y' ≅ Y) (H' : X' ≅ X)

/-- For a commutative square `f' ≫ H.hom = H'.hom ≫ f` whose horizontal maps are isomorphisms
`H : Y' ≅ Y` and `H' : X' ≅ X` of topological spaces, and a sheaf `G` on `Y'`, the isomorphism
`H'.inv^* f'^* G ≅ H'.hom_* f'^* G` of `TopCat.Sheaf.pullbackInvIsoPushforwardHom` for `H'` is
the identification `H'.inv^* f'^* G ≅ (f ≫ H.inv)^* G ≅ f^* H.inv^* G` of
`TopCat.Sheaf.pullbackCompIsoOfEq` for `H'.inv ≫ f' = f ≫ H.inv`, followed by the pullback along
`f` of the isomorphism `H.inv^* G ≅ H.hom_* G` of `TopCat.Sheaf.pullbackInvIsoPushforwardHom` for
`H`, and by the base change morphism `f^* H.hom_* G ⟶ H'.hom_* f'^* G` of the square. -/
theorem pullbackInvIsoPushforwardHom_hom_app_pullback_obj (h : f' ≫ H.hom = H'.hom ≫ f)
    (G : Y'.Sheaf A) :
    (pullbackInvIsoPushforwardHom A H').hom.app ((pullback A f').obj G) =
      (pullbackCompIsoOfEq A (f := H'.inv) (g := f') (h := f ≫ H.inv)
          (CommSq.mk h.symm).horiz_inv.w).hom.app G ≫
        (pullbackCompIsoOfEq A (f := f) (g := H.inv) rfl).inv.app G ≫
        (pullback A f).map ((pullbackInvIsoPushforwardHom A H).hom.app G) ≫
        (pullbackPushforwardBaseChange A h).app G := by
  -- compare the maps on the stalks at `H'.hom x'`, read through `stalkPullbackIso` for `H'.inv`
  -- and `f'` and through the comparison map `stalkPushforward` for `H'.hom`
  refine hom_ext_pushforward_of_stalkFunctor_map fun x' ↦ ?_
  rw [← cancel_epi (stalkPullbackIso _ H'.inv ((pullback A f').obj G) (H'.hom x')).hom]
  apply (cancel_mono ((Presheaf.stalkPushforwardIso (isInducing_of_isIso H'.hom)
    ((pullback A f').obj G).presheaf x').hom ≫ (stalkPullbackIso _ f' G x').inv)).1
  rw [Presheaf.stalkPushforwardIso_hom]
  -- the stalks of the sheaf pushforwards are those of the presheaf pushforwards only by
  -- unfolding, so the steps that compose with `stalkPushforward` are applied by `refine`
  refine ((Category.assoc _ _ _).trans
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_assoc A H'
      ((pullback A f').obj G) x' _)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  refine Eq.trans ?_ (whisker_eq _ (Category.assoc _ _ _)).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _))).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _)))).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (stalkFunctor_map_pullbackPushforwardBaseChange_app A h G x'))))).symm
  rw [stalkPullbackIso_inv_naturality_assoc]
  -- move the map of `pullbackInvIsoPushforwardHom A H` from the stalk at `f (H'.hom x')` to that
  -- at the equal point `H.hom (f' x')`, where its description on stalks applies
  have e₁ := Presheaf.stalkSpecializes_stalkFunctor_map
    ((pullbackInvIsoPushforwardHom A H).hom.app G).hom
    (specializes_of_eq (by rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply]) :
      H.hom (f' x') ⤳ f (H'.hom x'))
  have e₂ := (Iso.eq_inv_comp _).2
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app A H G (f' x'))
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    ((Category.assoc _ _ _).symm.trans ((eq_whisker e₁.symm _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ e₂)))))))).symm
  rw [stalkSpecializes_comp_stalkPullbackIso_inv]
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (stalkSpecializes_comp_stalkPullbackIso_inv_assoc H.inv G _ _))))).symm
  have e₃ := stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv
    H'.inv f' f H.inv (CommSq.mk h.symm).horiz_inv.w rfl G (H'.hom x')
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc] at e₃
  -- what is left are identifications of stalks of `G` at equal points
  simp only [reassoc_of% e₃, Iso.hom_inv_id_assoc, Presheaf.stalkSpecializes_comp]
  rw [Presheaf.eqToHom_congrArg_stalk _
    (ConcreteCategory.congr_hom (CommSq.mk h.symm).horiz_inv.w (H'.hom x')),
    Presheaf.stalkSpecializes_comp]

/-- For a commutative square `f' ≫ H.hom = H'.hom ≫ f` whose horizontal maps are isomorphisms
`H : Y' ≅ Y` and `H' : X' ≅ X` of topological spaces, and a sheaf `G` on `Y'`, the inverse
`H'.hom_* f'^* G ⟶ f^* H.hom_* G` of the base change isomorphism of the square is the inverse of
the isomorphism `H'.inv^* f'^* G ≅ H'.hom_* f'^* G` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` for `H'`, followed by the identification
`H'.inv^* f'^* G ≅ (f ≫ H.inv)^* G ≅ f^* H.inv^* G` of `TopCat.Sheaf.pullbackCompIsoOfEq` and by
the pullback along `f` of the isomorphism `H.inv^* G ≅ H.hom_* G` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` for `H`. -/
theorem pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom
    (h : f' ≫ H.hom = H'.hom ≫ f) (G : Y'.Sheaf A) :
    (pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.app G =
      (pullbackInvIsoPushforwardHom A H').inv.app ((pullback A f').obj G) ≫
        (pullbackCompIsoOfEq A (f := H'.inv) (g := f') (h := f ≫ H.inv)
          (CommSq.mk h.symm).horiz_inv.w).hom.app G ≫
        (pullbackCompIsoOfEq A (f := f) (g := H.inv) rfl).inv.app G ≫
        (pullback A f).map ((pullbackInvIsoPushforwardHom A H).hom.app G) := by
  rw [← cancel_mono ((pullbackPushforwardBaseChangeIsoOfIso A H H' h).hom.app G),
    Iso.inv_hom_id_app, pullbackPushforwardBaseChangeIsoOfIso_hom, Category.assoc, Category.assoc,
    Category.assoc, ← pullbackInvIsoPushforwardHom_hom_app_pullback_obj, Iso.inv_hom_id_app]
  -- the two identities are those of one object, written once with the composite functor
  -- `pullback A f' ⋙ pushforward A H'.hom`; `rw [Functor.comp_obj]` gives a motive that is not
  -- type correct
  rfl

end IsoSquare

end TopCat.Sheaf

end
