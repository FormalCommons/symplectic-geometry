/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocalAtTarget
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Quotient
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Restrict.Basic

/-!
# Restricting the pullback of an equivariant sheaf to the preimage of an open set

Let `π : G →* G'` be a hom of groups acting on spaces `Y` and `Y'`, through `ρ` and `ρ'`, let
`p : Y ⟶ Y'` be a map with `p ∘ ρ g = ρ' (π g) ∘ p`, let `q : Y' ⟶ X` be a map with
`q ∘ ρ' g' = q`, and let `F'` be a `G'`-equivariant sheaf of modules on `Y'`. For an open `U` of
`X`, put `W' = q⁻¹ U` and `W = (p ≫ q)⁻¹ U = p⁻¹ W'`, both mapped into themselves by the actions,
and let `p_W : W ⟶ W'` be the restriction of `p`, equivariant along `π` for the restricted actions
(`TopologicalSpace.Opens.ofHomRestrictPreimage_restrictAction_comp_apply`). The restrictions of
actions and of equivariant structures to these preimages are the open-set forms
`TopologicalSpace.Opens.restrictAction` and `EquivariantStructure.restrictOpen`.

The restriction to `W` of `p^* F'` and the pullback along `p_W` of the restriction of `F'` to
`W'` are identified by `TopCat.Sheaf.pullbackCompIsoOfComm`, for the square
`i_W ≫ p = p_W ≫ i_W'` of `TopologicalSpace.Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp`,
and that identification is equivariant (`IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app` with
`V = W'`, and its inverse). It
thus induces an isomorphism of the sheaves of invariant sections of the pushforwards of both
along the restriction `W ⟶ U` of `p ≫ q` (`invariantPushforwardRestrictPullbackIso`), a map that
is `p_W` followed by the restriction `W' ⟶ U` of `q`. On sections it is that identification
(`coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPullbackIso_hom_app_apply`).

The morphism `toInvariantPushforwardPullbackComp` restricts to `U`
(`sheafRestrict_map_toInvariantPushforwardPullbackComp_comp`): read through
`sheafRestrictInvariantPushforwardIso` on both sides, and followed by
`invariantPushforwardRestrictPullbackIso`, the restriction to `U` of the morphism for `p` and `q`
is the morphism for `p_W` and `W' ⟶ U`. As in
`toInvariantPushforwardPullbackComp_comp_toInvariantPushforwardPullbackComp`, both sides are
compared on sections, where they send an invariant section of `F'` to its image under the units
of the pullbacks along the two sides of the square
(`TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply`).

When `π` is onto and `p` is a surjective open map whose fibres are orbits of the kernel of `π`,
so is `p_W` (Mathlib's `Set.restrictPreimage_surjective` and `IsOpenMap.restrictPreimage`, and
`TopologicalSpace.Opens.exists_restrictAction_eq_of_ofHomRestrictPreimage_apply_eq`), and the same
holds for `invariantPushforwardPullbackCompIso`, whose forward map is that morphism
(`sheafRestrict_mapIso_invariantPushforwardPullbackCompIso_trans`).
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G G' : Type*} [Group G] [Group G'] {Y Y' X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
  {ρ' : G' →* (Y' ≃ₜ Y')} {π : G →* G'} {p : Y ⟶ Y'}
  (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) {q : Y' ⟶ X} (hq : ∀ g y, q (ρ' g y) = q y)
  (U : Opens X)

variable {k : Type u} [Ring k] {F' : Y'.Sheaf (ModuleCat.{u} k)} (e' : EquivariantStructure ρ' F')

/-- The isomorphism of the sheaves of invariant sections on `U` induced by the equivariant
identification of `IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app` for `V = q⁻¹ U`: from the
invariant pushforward of the restriction of `p^* F'` to `(p ≫ q)⁻¹ U`, along the restriction of
`p ≫ q`, to that of the pullback along `(p ≫ q)⁻¹ U ⟶ q⁻¹ U` of the restriction of `F'` to
`q⁻¹ U`, along that map followed by the restriction `q⁻¹ U ⟶ U` of `q`. The two maps to `U` agree
by definition. -/
noncomputable def invariantPushforwardRestrictPullbackIso :
    invariantPushforward (((e'.comap π).pullback p hp).restrictOpen _
        (mapsTo_map_obj_of_apply_eq _ (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) U))
        (U.ofHomRestrictPreimage (p ≫ q))
        (Opens.ofHomRestrictPreimage_restrictAction_apply _
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) U) ≅
      invariantPushforward (((e'.restrictOpen _
        (mapsTo_map_obj_of_apply_eq q hq U)).comap π).pullback _
          (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp _
            (mapsTo_map_obj_of_apply_eq q hq U)))
        ((((Opens.map q).obj U).ofHomRestrictPreimage p :
          TopCat.of ((Opens.map (p ≫ q)).obj U) ⟶ TopCat.of ((Opens.map q).obj U)) ≫
          U.ofHomRestrictPreimage q)
        (comp_apply_eq_of_semiconj_of_apply_eq π
          (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp _
            (mapsTo_map_obj_of_apply_eq q hq U))
          (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)) :=
  invariantPushforwardMapIso _ _
    ((Sheaf.pullbackCompIsoOfComm _
      (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp p ((Opens.map q).obj U))).app F')
    (IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app hp e' _ (mapsTo_map_obj_of_apply_eq q hq U))

/-- The forward map of `invariantPushforwardRestrictPullbackIso` is the map of invariant
pushforwards induced by the equivariant identification
`IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app`. -/
theorem invariantPushforwardRestrictPullbackIso_hom :
    (invariantPushforwardRestrictPullbackIso hp hq U e').hom =
      invariantPushforwardMap _ _ _
        (IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app hp e' _
          (mapsTo_map_obj_of_apply_eq q hq U)) :=
  invariantPushforwardMapIso_hom _ _ _ _

/-- The inverse of `invariantPushforwardRestrictPullbackIso` is the map of invariant pushforwards
induced by the inverse identification `IsHom.restrictOpen_pullbackCompIsoOfComm_inv_app`. -/
theorem invariantPushforwardRestrictPullbackIso_inv :
    (invariantPushforwardRestrictPullbackIso hp hq U e').inv =
      invariantPushforwardMap _ _ _
        (IsHom.restrictOpen_pullbackCompIsoOfComm_inv_app hp e' _
          (mapsTo_map_obj_of_apply_eq q hq U)) :=
  invariantPushforwardMapIso_inv _ _ _ _

/-- On sections over an open `V` of `U`, read through `invariantPushforwardObjEquiv` on both
sides, `invariantPushforwardRestrictPullbackIso` is the identification
`TopCat.Sheaf.pullbackCompIsoOfComm` of the restriction of `p^* F'` to `(p ≫ q)⁻¹ U` with the
pullback along `(p ≫ q)⁻¹ U ⟶ q⁻¹ U` of the restriction of `F'` to `q⁻¹ U`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPullbackIso_hom_app_apply
    (V : Opens U)
    (s : (invariantPushforward (((e'.comap π).pullback p hp).restrictOpen _
        (mapsTo_map_obj_of_apply_eq _ (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) U))
        (U.ofHomRestrictPreimage (p ≫ q))
        (Opens.ofHomRestrictPreimage_restrictAction_apply _
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) U)).obj.obj (op V)) :
    (((((e'.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U)).comap π).pullback _
        (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp _
          (mapsTo_map_obj_of_apply_eq q hq U))).invariantPushforwardObjEquiv
        (((Opens.map q).obj U).ofHomRestrictPreimage p ≫ U.ofHomRestrictPreimage q)
        (comp_apply_eq_of_semiconj_of_apply_eq π
          (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp _
            (mapsTo_map_obj_of_apply_eq q hq U))
          (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)) V)
        ((invariantPushforwardRestrictPullbackIso hp hq U e').hom.hom.app (op V) s)).val =
      ((Sheaf.pullbackCompIsoOfComm _
          (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp p ((Opens.map q).obj U))).hom.app
          F').hom.app (op ((Opens.map (U.ofHomRestrictPreimage (p ≫ q))).obj V))
        ((((e'.comap π).pullback p hp).restrictOpen _
        (mapsTo_map_obj_of_apply_eq _
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) U)).invariantPushforwardObjEquiv
            (U.ofHomRestrictPreimage (p ≫ q))
          (Opens.ofHomRestrictPreimage_restrictAction_apply _
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) U) V
          s).val := by
  rw [invariantPushforwardRestrictPullbackIso_hom]
  exact coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply
    (U.ofHomRestrictPreimage (p ≫ q)) _
    (IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app hp e' _
      (mapsTo_map_obj_of_apply_eq q hq U)) V _

/-- Restricting `toInvariantPushforwardPullbackComp` to an open `U` of `X`: read through
`sheafRestrictInvariantPushforwardIso` on both sides, and followed on the left by
`invariantPushforwardRestrictPullbackIso`, the restriction to `U` of the morphism for `p` and `q`
is the morphism for their restrictions `(p ≫ q)⁻¹ U ⟶ q⁻¹ U` and `q⁻¹ U ⟶ U`, with the restricted
actions and the restriction of `F'` to `q⁻¹ U`. -/
theorem sheafRestrict_map_toInvariantPushforwardPullbackComp_comp :
    U.sheafRestrict.map (toInvariantPushforwardPullbackComp e' π p hp q hq) ≫
        (((e'.comap π).pullback p hp).sheafRestrictInvariantPushforwardIso (p ≫ q)
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) U).hom ≫
        (invariantPushforwardRestrictPullbackIso hp hq U e').hom =
      (e'.sheafRestrictInvariantPushforwardIso q hq U).hom ≫
        toInvariantPushforwardPullbackComp (e'.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U)) π
          (((Opens.map q).obj U).ofHomRestrictPreimage p)
          (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp _
            (mapsTo_map_obj_of_apply_eq q hq U))
          (U.ofHomRestrictPreimage q)
            (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U) := by
  -- on sections, both sides send an invariant section `t` of `F'` to its image under the units of
  -- the pullbacks along the two sides of the square `i_W ≫ p = p_W ≫ i_W'`
  refine Sheaf.hom_ext (NatTrans.ext (funext fun ⟨V⟩ ↦ ConcreteCategory.ext_apply fun s ↦ ?_))
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  -- the middle objects of the composite on the right agree only up to unfolding `Opens.map`, so
  -- `rw` cannot split it; `refine` unifies them
  refine (ConcreteCategory.comp_apply _ _ s).trans
    (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ s).symm)
  apply ((((e'.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U)).comap π).pullback _
    (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp _
      (mapsTo_map_obj_of_apply_eq q hq U))).invariantPushforwardObjEquiv
    (((Opens.map q).obj U).ofHomRestrictPreimage p ≫ U.ofHomRestrictPreimage q)
    (comp_apply_eq_of_semiconj_of_apply_eq π
      (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp _
        (mapsTo_map_obj_of_apply_eq q hq U))
      (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)) V).injective
  refine Subtype.ext ?_
  rw [ConcreteCategory.comp_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPullbackIso_hom_app_apply,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply,
    Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply, Opens.sheafRestrict_map_hom_app]
  -- `s`, a section of the restriction to `U`, is a section of `q_* F'` over the image of `V`
  -- only up to unfolding `Opens.sheafRestrict`, so `rw` cannot use the section lemma here
  refine (congrArg _ (congrArg _ (congrArg _
    (coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply e' π p hp q
      hq (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V) s)))).trans ?_
  -- the restriction of `p` starts at `(p ≫ q)⁻¹ U` in the statement and at `p⁻¹ (q⁻¹ U)` in the
  -- pullback, which agree only up to unfolding `Opens.map`; `refine` unifies them
  refine Eq.trans ?_
    (coe_invariantPushforwardObjEquiv_toInvariantPushforwardPullbackComp_hom_app_apply
      (e'.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U)) π _ _ (U.ofHomRestrictPreimage q) _ V
      _).symm
  rw [coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply,
    Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply]
  generalize (e'.invariantPushforwardObjEquiv q hq _ s :
    F'.obj.obj (op ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))) = t
  -- move the restriction to the preimage of `V` out on both sides, by naturality in the open set
  rw [NatTrans.naturality_apply]
  -- the source of `pullbackCompIsoOfComm` is a composite of functors, which the restriction map
  -- on the left shows applied, so `rw` does not match it
  refine (NatTrans.naturality_apply ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp p ((Opens.map q).obj U))).hom.app
      F').hom (homOfLE (Opens.map_restrictPreimage_obj_le (p ≫ q) U V)).op _).trans ?_
  -- the images of `t` under the units along the two sides of the square
  refine (congrArg _
    (Sheaf.pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply
      (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp p ((Opens.map q).obj U)) F'
      ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)) t)).trans ?_
  -- both sides restrict that image along a morphism of opens, and two morphisms of opens agree
  -- by proof irrelevance
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans
    (ConcreteCategory.congr_hom ?_ _)
  exact (Functor.map_comp _ _ _).symm

/-- `sheafRestrict_map_toInvariantPushforwardPullbackComp_comp` followed by a further morphism
`h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite on the right is
-- spelled differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the right side as `(_ ≫ _) ≫ h`.
theorem sheafRestrict_map_toInvariantPushforwardPullbackComp_comp_assoc
    {Z : (TopCat.of U).Sheaf (ModuleCat.{u} k)} (h : _ ⟶ Z) :
    U.sheafRestrict.map (toInvariantPushforwardPullbackComp e' π p hp q hq) ≫
        (((e'.comap π).pullback p hp).sheafRestrictInvariantPushforwardIso (p ≫ q)
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) U).hom ≫
        (invariantPushforwardRestrictPullbackIso hp hq U e').hom ≫ h =
      (e'.sheafRestrictInvariantPushforwardIso q hq U).hom ≫
        toInvariantPushforwardPullbackComp (e'.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U)) π
          (((Opens.map q).obj U).ofHomRestrictPreimage p)
          (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp _
            (mapsTo_map_obj_of_apply_eq q hq U))
          (U.ofHomRestrictPreimage q)
            (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U) ≫ h :=
  ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans <|
    (eq_whisker (sheafRestrict_map_toInvariantPushforwardPullbackComp_comp hp hq U e') h).trans
      (Category.assoc _ _ _)

/-- Restricting `invariantPushforwardPullbackCompIso` to an open `U` of `X`: read through
`sheafRestrictInvariantPushforwardIso` on both sides, and followed on the left by
`invariantPushforwardRestrictPullbackIso`, the restriction to `U` of the isomorphism for `p` and
`q` is the isomorphism for their restrictions `(p ≫ q)⁻¹ U ⟶ q⁻¹ U` and `q⁻¹ U ⟶ U`, with the
restricted actions and the restriction of `F'` to `q⁻¹ U`. The hypotheses for the restriction of
`p` follow from those for `p`. -/
theorem sheafRestrict_mapIso_invariantPushforwardPullbackCompIso_trans
    (hπ : Function.Surjective π) (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ ρ g y = z) :
    U.sheafRestrict.mapIso (invariantPushforwardPullbackCompIso e' π p hp q hq hπ hopen hsurj
          horb) ≪≫
        ((e'.comap π).pullback p hp).sheafRestrictInvariantPushforwardIso (p ≫ q)
          (comp_apply_eq_of_semiconj_of_apply_eq π hp hq) U ≪≫
        invariantPushforwardRestrictPullbackIso hp hq U e' =
      e'.sheafRestrictInvariantPushforwardIso q hq U ≪≫
        invariantPushforwardPullbackCompIso (e'.restrictOpen _
          (mapsTo_map_obj_of_apply_eq q hq U)) π
          (((Opens.map q).obj U).ofHomRestrictPreimage p)
          (Opens.ofHomRestrictPreimage_restrictAction_comp_apply hp _
            (mapsTo_map_obj_of_apply_eq q hq U))
          (U.ofHomRestrictPreimage q) (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U) hπ
          (IsOpenMap.restrictPreimage hopen _) (Set.restrictPreimage_surjective _ hsurj)
          (Opens.exists_restrictAction_eq_of_ofHomRestrictPreimage_apply_eq _ _ horb) := by
  ext1
  simp only [Iso.trans_hom, Functor.mapIso_hom, invariantPushforwardPullbackCompIso_hom]
  exact (sheafRestrict_map_toInvariantPushforwardPullbackComp_comp hp hq U e').trans
    (congrArg _ (invariantPushforwardPullbackCompIso_hom _ _ _ _ _ _ _ _ _ _).symm)

end EquivariantStructure

end SymplecticGeometry

end
