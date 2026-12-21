/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
public import SymplecticGeometry.Topology.Sheaves.Stalks
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# Pulling back the sheaf of a K-sheaf along an injective map

Let `f : X ⟶ Y` be a continuous map and `F` a K-presheaf on `Y`. A section over an open `U ⊆ Y`
of the presheaf `F.toPresheaf` is a compatible family of values of `F` on the compact subsets of
`U`; reading it on the images `f(L)` of the compact subsets `L ⊆ f⁻¹(U)` gives a section over
`f⁻¹(U)` of the presheaf of Tau Ceti's pullback `f^* F`, whose value on `L` is `F(f(L))`. This is
a morphism of presheaves `F.toPresheaf ⟶ f_* (f^* F).toPresheaf`
(`TopCat.KPresheaf.toPresheafPushforwardPullback`), natural in `F`.

For a K-sheaf `G` on `Y`, with `X` and `Y` Hausdorff and locally compact and `f` injective, the
adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` turns this morphism into a morphism from
Mathlib's sheaf pullback of the sheaf of `G` to the sheaf of the K-sheaf `f^* G`. At a point `x`,
the stalk of the first is the stalk of the sheaf of `G` at `f x`
(`TopCat.Sheaf.stalkPullbackIso`), which is `G({f x})` (`TopCat.KSheaf.sheafStalkIso`), and the
stalk of the second is `(f^* G)({x}) = G(f({x}))`; the morphism is the identity of `G({f x})`
between them. So it is an isomorphism on stalks, hence an isomorphism of sheaves, natural in `G`
(`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`): the sheaf pullback of the sheaf of a K-sheaf
is the sheaf of the K-sheaf pullback. In particular this holds for the inclusion of a closed
subset.

This is the analogue, for injective maps, of the comparison for open embeddings
`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso` (`KSheaf/Restrict.lean`).

## Main definitions

* `TopCat.KPresheaf.toPresheafPushforwardPullback`: the morphism
  `F.toPresheaf ⟶ f_* (f^* F).toPresheaf` reading a section on the images of compact sets.
* `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`: for an injective continuous map `f` of
  locally compact Hausdorff spaces, the sheaf pullback along `f` of the sheaf of a K-sheaf `G` on
  `Y` is, naturally in `G`, the sheaf of `f^* G`.
* `TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso`: an isomorphism `f^* G ≅ g^* H` of
  pulled-back K-sheaves gives one between the sheaf pullbacks of the sheaves of `G` and `H`.

## Main results

* `TopCat.KPresheaf.toPresheafPushforwardPullback_naturality`: the morphism
  `F.toPresheaf ⟶ f_* (f^* F).toPresheaf` is natural in `F`.
* `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_kRestrict`: the component of the
  isomorphism at `G` sends the image under the unit `P ⟶ f_* f^* P` of a section `s` over `U`
  of the sheaf `P` of `G` to the section of the sheaf of `f^* G` whose component on a compact
  `L ⊆ f⁻¹(U)` is the component of `s` on `f(L)`.
* `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_comp_map_app_kRestrict`: the same,
  followed by the morphism of sheaves that a morphism of K-sheaves `f^* G ⟶ H` gives, as
  `TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict` does for
  open embeddings.
* `TopCat.Sheaf.stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom`:
  on stalks at `x`, read through `TopCat.Sheaf.stalkPullbackIso` and `TopCat.KSheaf.sheafStalkIso`,
  the component of the isomorphism at `G` is the map of `G` along `f({x}) = {f x}`.
* `stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom_comp_map`:
  the same, followed by the map of `G` back to `G({f x})`.
* `stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_map_comp_inv_app`: for a
  morphism `α : f^* G ⟶ g^* H` of pulled-back K-sheaves, the morphism of sheaf pullbacks that it
  gives, on stalks at `x`, read in the same way, is the component of `α` on `{x}`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Lemma A.1.8, and Appendix A.3,
  Definition A.3.6.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat

namespace KPresheaf

variable {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C] {X Y : TopCat.{w}}
  (f : X ⟶ Y) (F : KPresheaf C Y)

/-- The cone over the values of `f^* F` on the compact subsets of `f⁻¹(U)` whose leg at `L` is the
component on `f(L)` of a section of `F.toPresheaf` over `U`. -/
private noncomputable abbrev toPresheafPushforwardPullbackCone (U : Opens Y) :
    Cone (((pullback f).obj F).compactsInsideDiagram ((Opens.map f).obj U)) where
  pt := F.toPresheaf.obj (op U)
  π :=
    { app L := F.kRestrict U (Compacts.map f f.hom.continuous L.unop.val)
        (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 L.unop.property)
      naturality _ _ i := (Category.id_comp _).trans (F.kRestrict_map U _ _).symm }

/-- The component on an open `U ⊆ Y` of `toPresheafPushforwardPullback`. -/
private noncomputable abbrev toPresheafPushforwardPullbackApp (U : Opens Y) :
    F.toPresheaf.obj (op U) ⟶ ((pullback f).obj F).toPresheaf.obj (op ((Opens.map f).obj U)) :=
  (((pullback f).obj F).isLimitKRestrictCone ((Opens.map f).obj U)).lift
    (toPresheafPushforwardPullbackCone f F U)

private lemma toPresheafPushforwardPullbackApp_kRestrict (U : Opens Y) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map f).obj U) :
    toPresheafPushforwardPullbackApp f F U ≫
        ((pullback f).obj F).kRestrict ((Opens.map f).obj U) L hL =
      F.kRestrict U (Compacts.map f f.hom.continuous L)
        (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) :=
  (((pullback f).obj F).isLimitKRestrictCone _).fac _ (op ⟨L, hL⟩)

/-- For a continuous map `f : X ⟶ Y` and a K-presheaf `F` on `Y`, the morphism of presheaves on
`Y` from `F.toPresheaf` to the pushforward along `f` of the presheaf of the pullback `f^* F`:
it sends a section over `U` to the section over `f⁻¹(U)` whose component on a compact
`L ⊆ f⁻¹(U)` is the component of the given section on `f(L)`
(`TopCat.KPresheaf.toPresheafPushforwardPullback_app_kRestrict`). -/
noncomputable def toPresheafPushforwardPullback :
    F.toPresheaf ⟶ (Presheaf.pushforward C f).obj ((pullback f).obj F).toPresheaf where
  app U := toPresheafPushforwardPullbackApp f F U.unop
  naturality U V i := ((pullback f).obj F).toPresheaf_hom_ext fun L hL ↦ by
    simp only [Presheaf.pushforward_obj_map, toPresheaf_map, Category.assoc,
      toPresheaf_map_kRestrict, toPresheafPushforwardPullbackApp_kRestrict]
    exact F.toPresheaf_map_kRestrict _ _ _

/-- `toPresheafPushforwardPullback f F` sends a section over `U` to the section over `f⁻¹(U)`
whose component on a compact `L ⊆ f⁻¹(U)` is the component of the given section on `f(L)`. -/
@[reassoc (attr := simp)]
theorem toPresheafPushforwardPullback_app_kRestrict (U : Opens Y) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map f).obj U) :
    (toPresheafPushforwardPullback f F).app (op U) ≫
        ((pullback f).obj F).kRestrict ((Opens.map f).obj U) L hL =
      F.kRestrict U (Compacts.map f f.hom.continuous L)
        (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) :=
  toPresheafPushforwardPullbackApp_kRestrict f F U L hL

variable {F} in
/-- `toPresheafPushforwardPullback` is natural in the K-presheaf: for a morphism `φ : F ⟶ F'`,
the map of presheaves that `φ` gives, followed by the comparison for `F'`, is the comparison for
`F` followed by the pushforward of the map of presheaves that `f^* φ` gives. -/
@[reassoc]
theorem toPresheafPushforwardPullback_naturality {F' : KPresheaf C Y} (φ : F ⟶ F') :
    toPresheafFunctorMap φ ≫ toPresheafPushforwardPullback f F' =
      toPresheafPushforwardPullback f F ≫
        (Presheaf.pushforward C f).map (toPresheafFunctorMap ((pullback f).map φ)) :=
  NatTrans.ext <| funext fun ⟨U⟩ ↦ ((pullback f).obj F').toPresheaf_hom_ext fun L hL ↦ by
    -- both sides are the component of a section of `F` on `f(L)`, followed by `φ` there
    refine (Category.assoc _ _ _).trans <| (whisker_eq _
      (toPresheafPushforwardPullback_app_kRestrict f F' U L hL)).trans <|
        (toPresheafFunctorMap_app_kRestrict φ U _ _).trans ?_
    exact ((Category.assoc _ _ _).trans <| (whisker_eq _
      (toPresheafFunctorMap_app_kRestrict ((pullback f).map φ) _ L hL)).trans
        (toPresheafPushforwardPullback_app_kRestrict_assoc f F U L hL _)).symm

end KPresheaf

namespace Sheaf

variable {C : Type u} [Category.{w} C] {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w} C FC] [HasColimits C]
  [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms] {X Y : TopCat.{w}}
  [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
  {f : X ⟶ Y} (hf : Function.Injective f) (G : KSheaf C Y)

/-- `TopCat.KPresheaf.toPresheafPushforwardPullback` as a morphism from the sheaf of a K-sheaf `G`
to the pushforward of the sheaf of `f^* G`. -/
private noncomputable abbrev toPushforwardPullback :
    (sheafEquivKSheaf C Y).inverse.obj G ⟶
      (pushforward C f).obj ((sheafEquivKSheaf C X).inverse.obj ((KSheaf.pullback f hf).obj G)) :=
  ObjectProperty.homMk (KPresheaf.toPresheafPushforwardPullback f G.obj)

private lemma toPushforwardPullback_naturality {G G' : KSheaf C Y} (φ : G ⟶ G') :
    (sheafEquivKSheaf C Y).inverse.map φ ≫ toPushforwardPullback hf G' =
      toPushforwardPullback hf G ≫ (pushforward C f).map
        ((sheafEquivKSheaf C X).inverse.map ((KSheaf.pullback f hf).map φ)) :=
  ObjectProperty.hom_ext _ (KPresheaf.toPresheafPushforwardPullback_naturality f φ.hom)

/-- The comparison morphism from the sheaf pullback of the sheaf of `G` to the sheaf of `f^* G`,
transposed from `toPushforwardPullback` by the adjunction. -/
private noncomputable abbrev pullbackToSheafPullback :
    (pullback C f).obj ((sheafEquivKSheaf C Y).inverse.obj G) ⟶
      (sheafEquivKSheaf C X).inverse.obj ((KSheaf.pullback f hf).obj G) :=
  ((pullbackPushforwardAdjunction C f).homEquiv _ _).symm (toPushforwardPullback hf G)

private lemma pullbackToSheafPullback_naturality {G G' : KSheaf C Y} (φ : G ⟶ G') :
    (pullback C f).map ((sheafEquivKSheaf C Y).inverse.map φ) ≫ pullbackToSheafPullback hf G' =
      pullbackToSheafPullback hf G ≫
        (sheafEquivKSheaf C X).inverse.map ((KSheaf.pullback f hf).map φ) := by
  rw [pullbackToSheafPullback, pullbackToSheafPullback,
    ← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm,
    toPushforwardPullback_naturality]

private lemma stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackToSheafPullback (x : X) :
    (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).hom ≫
      (Presheaf.stalkFunctor C x).map (pullbackToSheafPullback hf G).hom ≫
        (KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom =
      (KSheaf.sheafStalkIso G (f x) ≪≫ G.obj.mapIso
        (eqToIso (congrArg op (Compacts.map_singleton f.hom.continuous x).symm))).hom := by
  rw [Iso.trans_hom]
  refine Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  rw [germ_stalkPullbackIso_hom_assoc, Presheaf.stalkFunctor_map_germ_assoc,
    pullbackPushforwardUnit_app_comp_homEquiv_symm_app_assoc, KSheaf.germ_sheafStalkIso_hom]
  -- `erw`: the target of the map of `G` along `f({x}) = {f x}` is `G(f({x}))`, which is the value
  -- of `f^* G` on `{x}` only by unfolding `TopCat.KSheaf.pullback`
  erw [KSheaf.germ_sheafStalkIso_hom_assoc]
  -- the goal has the component of `toPushforwardPullback hf G`, whose underlying morphism is
  -- `KPresheaf.toPresheafPushforwardPullback f G.obj` by `ObjectProperty.homMk`
  exact (KPresheaf.toPresheafPushforwardPullback_app_kRestrict f G.obj U {x} _).trans
    (G.obj.kRestrict_map _ _ _).symm

private lemma isIso_stalkFunctor_map_pullbackToSheafPullback (x : X) :
    IsIso ((Presheaf.stalkFunctor C x).map (pullbackToSheafPullback hf G).hom) := by
  have : IsIso ((stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).hom ≫
      (Presheaf.stalkFunctor C x).map (pullbackToSheafPullback hf G).hom ≫
        (KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom) := by
    rw [stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackToSheafPullback]
    exact Iso.isIso_hom _
  have := IsIso.of_isIso_comp_left
    (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).hom
    ((Presheaf.stalkFunctor C x).map (pullbackToSheafPullback hf G).hom ≫
      (KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom)
  exact IsIso.of_isIso_comp_right _ (KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom

private lemma isIso_pullbackToSheafPullback : IsIso (pullbackToSheafPullback hf G) := by
  have := isIso_stalkFunctor_map_pullbackToSheafPullback hf G
  exact Presheaf.isIso_of_stalkFunctor_map_iso _

/-- **The sheaf of a pulled-back K-sheaf is the sheaf pullback.** Let `f : X ⟶ Y` be an injective
continuous map of locally compact Hausdorff spaces, such as a closed embedding. The sheaf
pullback along `f` of the sheaf of a K-sheaf `G` on `Y` is, naturally in `G`, the sheaf of the
K-sheaf `f^* G`, whose value on a compact `L ⊆ X` is `G(f(L))`.

Its components are described on sections by
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_kRestrict`. -/
noncomputable def sheafEquivKSheafInversePullbackIso :
    (sheafEquivKSheaf C Y).inverse ⋙ pullback C f ≅
      KSheaf.pullback f hf ⋙ (sheafEquivKSheaf C X).inverse :=
  NatIso.ofComponents
    (fun G ↦ haveI := isIso_pullbackToSheafPullback hf G; asIso (pullbackToSheafPullback hf G))
    fun φ ↦ pullbackToSheafPullback_naturality hf φ

/-- `sheafEquivKSheafInversePullbackIso` on sections. Let `P` be the sheaf of `G`. For a section
`s` of `P` over an open `U ⊆ Y`, the component at `G` sends the image of `s` in `f^* P` over
`f⁻¹(U)`, under the unit `P ⟶ f_* f^* P` of the adjunction, to the section of the sheaf of
`f^* G` whose component on a compact `L ⊆ f⁻¹(U)` is the component of `s` on `f(L)`. -/
@[reassoc]
theorem sheafEquivKSheafInversePullbackIso_hom_app_kRestrict (U : Opens Y) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map f).obj U) :
    (pullbackPushforwardUnit f ((sheafEquivKSheaf C Y).inverse.obj G)).app (op U) ≫
        ((sheafEquivKSheafInversePullbackIso hf).hom.app G).hom.app (op ((Opens.map f).obj U)) ≫
        ((KSheaf.pullback f hf).obj G).obj.kRestrict ((Opens.map f).obj U) L hL =
      G.obj.kRestrict U (Compacts.map f f.hom.continuous L)
        (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) :=
  -- the underlying morphism of `toPushforwardPullback hf G` is
  -- `KPresheaf.toPresheafPushforwardPullback f G.obj` by `ObjectProperty.homMk`
  (pullbackPushforwardUnit_app_comp_homEquiv_symm_app_assoc f (toPushforwardPullback hf G) U
    _).trans (KPresheaf.toPresheafPushforwardPullback_app_kRestrict f G.obj U L hL)

/-- `sheafEquivKSheafInversePullbackIso` on stalks. At a point `x`, read the stalk of the sheaf
pullback as the stalk of the sheaf of `G` at `f x` (`TopCat.Sheaf.stalkPullbackIso`), and the
stalks of the sheaves of `G` and `f^* G` as the values `G({f x})` and `(f^* G)({x}) = G(f({x}))`
(`TopCat.KSheaf.sheafStalkIso`): the component at `G` is then the map of `G` along the equality
`f({x}) = {f x}`. -/
@[reassoc]
theorem stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom
    (x : X) :
    (Presheaf.stalkFunctor C x).map ((sheafEquivKSheafInversePullbackIso hf).hom.app G).hom ≫
        (KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom =
      (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).inv ≫
        (KSheaf.sheafStalkIso G (f x)).hom ≫
          G.obj.map (eqToHom (congrArg op (Compacts.map_singleton f.hom.continuous x).symm)) :=
  (Iso.eq_inv_comp _).2
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackToSheafPullback hf G x)

/-- `stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom`, followed
by the map of `G` from `G(f({x}))` back to `G({f x})`: the stalk map of
`sheafEquivKSheafInversePullbackIso` at `x`, read through `TopCat.KSheaf.sheafStalkIso` as a map to
`G({f x})`, is the inverse of `TopCat.Sheaf.stalkPullbackIso` followed by
`TopCat.KSheaf.sheafStalkIso` of `G` at `f x`. -/
@[reassoc]
theorem stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom_comp_map
    (x : X) :
    (Presheaf.stalkFunctor C x).map ((sheafEquivKSheafInversePullbackIso hf).hom.app G).hom ≫
        (KSheaf.sheafStalkIso ((KSheaf.pullback f hf).obj G) x).hom ≫
          G.obj.map (eqToHom (congrArg op (Compacts.map_singleton f.hom.continuous x))) =
      (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).inv ≫
        (KSheaf.sheafStalkIso G (f x)).hom :=
  -- the map of `G` along `{f x} = f({x})` is the inverse of that along `f({x}) = {f x}`
  (Category.assoc _ _ _).symm.trans <| (Iso.comp_inv_eq (G.obj.mapIso
    (eqToIso (congrArg op (Compacts.map_singleton f.hom.continuous x).symm)))).2 <|
    (stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom hf G
      x).trans
      (Category.assoc _ _ _).symm

/-- Let `φ : f^* G ⟶ H` be a morphism of K-sheaves on `X`. For a section `s` of the sheaf of `G`
over an open `U ⊆ Y`, the image of `s` in the sheaf pullback over `f⁻¹(U)`, carried by
`sheafEquivKSheafInversePullbackIso` and then by the morphism of sheaves that `φ` gives, has as
component on a compact `L ⊆ f⁻¹(U)` the component of `s` on `f(L)` followed by `φ` on `L`. -/
theorem sheafEquivKSheafInversePullbackIso_hom_app_comp_map_app_kRestrict
    {H : KSheaf C X} (φ : (KSheaf.pullback f hf).obj G ⟶ H) (U : Opens Y) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map f).obj U) :
    (pullbackPushforwardUnit f ((sheafEquivKSheaf C Y).inverse.obj G)).app (op U) ≫
        ((sheafEquivKSheafInversePullbackIso hf).hom.app G ≫
          (sheafEquivKSheaf C X).inverse.map φ).hom.app (op ((Opens.map f).obj U)) ≫
        H.obj.kRestrict ((Opens.map f).obj U) L hL =
      G.obj.kRestrict U (Compacts.map f f.hom.continuous L)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) ≫
        φ.hom.app (op L) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ?_
  -- past this point the goal is well typed only up to unfolding the inverse of
  -- `sheafEquivKSheaf`, which `rw` does not do, so the last steps are chained by hand
  refine (whisker_eq _ (whisker_eq _ ((congrArg
    (fun ψ ↦ ψ.app (op ((Opens.map f).obj U)) ≫ H.obj.kRestrict _ L hL)
    (sheafEquivKSheaf_inverse_map_hom C _ φ)).trans
    (KPresheaf.toPresheafFunctorMap_app_kRestrict φ.hom _ L hL)))).trans ?_
  exact (whisker_eq _ (Category.assoc _ _ _).symm).trans
    (sheafEquivKSheafInversePullbackIso_hom_app_kRestrict_assoc hf G U L hL _)

-- The objects of the composite above agree with those of `H.obj.kRestrict` only by unfolding the
-- inverse of `sheafEquivKSheaf`, so `reassoc` cannot reassociate it, and the `_assoc` form is
-- stated by hand.
theorem sheafEquivKSheafInversePullbackIso_hom_app_comp_map_app_kRestrict_assoc
    {H : KSheaf C X} (φ : (KSheaf.pullback f hf).obj G ⟶ H) (U : Opens Y) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map f).obj U) {Z : C} (h : H.obj.obj (op L) ⟶ Z) :
    (pullbackPushforwardUnit f ((sheafEquivKSheaf C Y).inverse.obj G)).app (op U) ≫
        ((sheafEquivKSheafInversePullbackIso hf).hom.app G ≫
          (sheafEquivKSheaf C X).inverse.map φ).hom.app (op ((Opens.map f).obj U)) ≫
        H.obj.kRestrict ((Opens.map f).obj U) L hL ≫ h =
      G.obj.kRestrict U (Compacts.map f f.hom.continuous L)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) ≫
        φ.hom.app (op L) ≫ h :=
  (whisker_eq _ (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ h)
      (sheafEquivKSheafInversePullbackIso_hom_app_comp_map_app_kRestrict hf G φ U L hL)).trans
    (Category.assoc _ _ _)

variable {Z : TopCat.{w}} [T2Space Z] [LocallyCompactSpace Z] {g : X ⟶ Z}
  (hg : Function.Injective g) {G} {H : KSheaf C Z}

/-- Let `f : X ⟶ Y` and `g : X ⟶ Z` be injective continuous maps of locally compact Hausdorff
spaces. An isomorphism `f^* G ≅ g^* H` between the pullbacks of K-sheaves `G` on `Y` and `H` on
`Z` gives an isomorphism between the sheaf pullbacks along `f` and `g` of the sheaves of `G` and
`H`, since these are the sheaves of `f^* G` and `g^* H` (`sheafEquivKSheafInversePullbackIso`). -/
noncomputable def pullbackObjIsoOfKSheafPullbackIso
    (e : (KSheaf.pullback f hf).obj G ≅ (KSheaf.pullback g hg).obj H) :
    (pullback C f).obj ((sheafEquivKSheaf C Y).inverse.obj G) ≅
      (pullback C g).obj ((sheafEquivKSheaf C Z).inverse.obj H) :=
  (sheafEquivKSheafInversePullbackIso hf).app G ≪≫ (sheafEquivKSheaf C X).inverse.mapIso e ≪≫
    ((sheafEquivKSheafInversePullbackIso hg).app H).symm

lemma pullbackObjIsoOfKSheafPullbackIso_def
    (e : (KSheaf.pullback f hf).obj G ≅ (KSheaf.pullback g hg).obj H) :
    pullbackObjIsoOfKSheafPullbackIso hf hg e =
      (sheafEquivKSheafInversePullbackIso hf).app G ≪≫ (sheafEquivKSheaf C X).inverse.mapIso e ≪≫
        ((sheafEquivKSheafInversePullbackIso hg).app H).symm :=
  (rfl)

/-- Let `f : X ⟶ Y` and `g : X ⟶ Z` be injective continuous maps of locally compact Hausdorff
spaces, and `α : f^* G ⟶ g^* H` a morphism between the pullbacks of K-sheaves `G` on `Y` and `H`
on `Z`. The morphism of sheaf pullbacks that `α` gives through `sheafEquivKSheafInversePullbackIso`
acts on stalks at a point `x` as the component of `α` on `{x}`: read its source through
`TopCat.Sheaf.stalkPullbackIso` and `TopCat.KSheaf.sheafStalkIso` as `G({f x})`, and its target
in the same way as `H({g x})`, it is the map of `G` along `f({x}) = {f x}`, then `α` on `{x}`,
then the map of `H` along `g({x}) = {g x}`. -/
@[reassoc]
theorem stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_map_comp_inv_app
    (α : (KSheaf.pullback f hf).obj G ⟶ (KSheaf.pullback g hg).obj H) (x : X) :
    (Presheaf.stalkFunctor C x).map ((sheafEquivKSheafInversePullbackIso hf).hom.app G ≫
        (sheafEquivKSheaf C X).inverse.map α ≫
        (sheafEquivKSheafInversePullbackIso hg).inv.app H).hom ≫
      (stalkPullbackIso _ g ((sheafEquivKSheaf C Z).inverse.obj H) x).inv ≫
      (KSheaf.sheafStalkIso H (g x)).hom =
    (stalkPullbackIso _ f ((sheafEquivKSheaf C Y).inverse.obj G) x).inv ≫
      (KSheaf.sheafStalkIso G (f x)).hom ≫
      G.obj.map (eqToHom (congrArg op (Compacts.map_singleton f.hom.continuous x).symm)) ≫
      α.hom.app (op {x}) ≫
      H.obj.map (eqToHom (congrArg op (Compacts.map_singleton g.hom.continuous x))) := by
  -- the stalk map of the inverse of the isomorphism for `g`, read in the same way
  have Cj := (Iso.inv_comp_eq ((Presheaf.stalkFunctor C x).mapIso ((sheafToPresheaf _ _).mapIso
      ((sheafEquivKSheafInversePullbackIso hg).app H)))).2
    (stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom_comp_map
      hg H x).symm
  refine ((((Functor.map_comp _ _ _).trans
    (whisker_eq _ (Functor.map_comp _ _ _))) =≫ _).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ Cj))).trans ?_
  refine (whisker_eq _ (KSheaf.sheafStalkIso_hom_naturality_assoc _ _ _)).trans ?_
  refine (stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom_assoc
    hf _ _ _).trans ?_
  exact (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

end Sheaf

end TopCat
