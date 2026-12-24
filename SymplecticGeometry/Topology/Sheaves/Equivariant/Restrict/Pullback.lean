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
(`TopCat.restrictPreimage_restrictAction_comp_apply`).

The restriction to `W` of `p^* F'` and the pullback along `p_W` of the restriction of `F'` to
`W'` are identified by `TopCat.Sheaf.pullbackCompIsoOfComm`, for the square
`i_W ≫ p = p_W ≫ i_W'` of Tau Ceti's `TopCat.ofHom_subtypeVal_comp`, and that identification is
equivariant (`IsHom.restrict_pullbackCompIsoOfComm_hom_app` with `Z = W'`, and its inverse). It
thus induces an isomorphism of the sheaves of invariant sections of the pushforwards of both
along the restriction `W ⟶ U` of `p ≫ q` (`invariantPushforwardRestrictPullbackIso`), a map that
is `p_W` followed by the restriction `W' ⟶ U` of `q`.

When `π` is onto and `p` is a surjective open map whose fibres are orbits of the kernel of `π`,
so is `p_W` (Mathlib's `Set.restrictPreimage_surjective` and `IsOpenMap.restrictPreimage`, and
`TopCat.exists_restrictAction_eq_of_restrictPreimage_apply_eq`), and
`invariantPushforwardPullbackCompIso` restricts to `U`
(`sheafRestrict_mapIso_invariantPushforwardPullbackCompIso_trans`): read through
`sheafRestrictInvariantPushforwardIso` on both sides, and followed by
`invariantPushforwardRestrictPullbackIso`, the restriction to `U` of the isomorphism for `p` and
`q` is the isomorphism for `p_W` and `W' ⟶ U`. As in
`toInvariantPushforwardPullbackComp_comp_toInvariantPushforwardPullbackComp`, both sides are
compared on sections, where they send an invariant section of `F'` to its image under the units
of the pullbacks along the two sides of the square
(`TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply`).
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
identification of `IsHom.restrict_pullbackCompIsoOfComm_hom_app` for `Z = q⁻¹ U`: from the
invariant pushforward of the restriction of `p^* F'` to `(p ≫ q)⁻¹ U`, along the restriction of
`p ≫ q`, to that of the pullback along `(p ≫ q)⁻¹ U ⟶ q⁻¹ U` of the restriction of `F'` to
`q⁻¹ U`, along that map followed by the restriction `q⁻¹ U ⟶ U` of `q`. The two maps to `U` agree
by definition. -/
noncomputable def invariantPushforwardRestrictPullbackIso :
    invariantPushforward (((e'.comap π).pullback p hp).restrict _
        (mapsTo_map_obj_of_apply_eq _ (comp_apply_eq_comp_apply π p q hp hq) U))
        (U.ofHomRestrictPreimage (p ≫ q))
        (restrictPreimage_restrictAction_apply _ (comp_apply_eq_comp_apply π p q hp hq) U) ≅
      invariantPushforward (((e'.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).comap π).pullback _
          (restrictPreimage_restrictAction_comp_apply hp _ (mapsTo_map_obj_of_apply_eq q hq U)))
        ((((Opens.map q).obj U).ofHomRestrictPreimage p :
          TopCat.of ((Opens.map (p ≫ q)).obj U) ⟶ TopCat.of ((Opens.map q).obj U)) ≫
          U.ofHomRestrictPreimage q)
        (comp_apply_eq_comp_apply π _ _
          (restrictPreimage_restrictAction_comp_apply hp _ (mapsTo_map_obj_of_apply_eq q hq U))
          (restrictPreimage_restrictAction_apply q hq U)) :=
  invariantPushforwardMapIso _ _
    ((Sheaf.pullbackCompIsoOfComm _
      (ofHom_subtypeVal_comp p (Set.mapsTo_preimage p ((Opens.map q).obj U : Set Y')))).app F')
    (IsHom.restrict_pullbackCompIsoOfComm_hom_app hp e' _ (mapsTo_map_obj_of_apply_eq q hq U))

/-- The forward map of `invariantPushforwardRestrictPullbackIso` is the map of invariant
pushforwards induced by the equivariant identification
`IsHom.restrict_pullbackCompIsoOfComm_hom_app`. -/
theorem invariantPushforwardRestrictPullbackIso_hom :
    (invariantPushforwardRestrictPullbackIso hp hq U e').hom =
      invariantPushforwardMap _ _ _
        (IsHom.restrict_pullbackCompIsoOfComm_hom_app hp e' _
          (mapsTo_map_obj_of_apply_eq q hq U)) :=
  invariantPushforwardMapIso_hom _ _ _ _

/-- The inverse of `invariantPushforwardRestrictPullbackIso` is the map of invariant pushforwards
induced by the inverse identification `IsHom.restrict_pullbackCompIsoOfComm_inv_app`. -/
theorem invariantPushforwardRestrictPullbackIso_inv :
    (invariantPushforwardRestrictPullbackIso hp hq U e').inv =
      invariantPushforwardMap _ _ _
        (IsHom.restrict_pullbackCompIsoOfComm_inv_app hp e' _
          (mapsTo_map_obj_of_apply_eq q hq U)) :=
  invariantPushforwardMapIso_inv _ _ _ _

/-- Restricting `invariantPushforwardPullbackCompIso` to an open `U` of `X`: read through
`sheafRestrictInvariantPushforwardIso` on both sides, and followed on the left by
`invariantPushforwardRestrictPullbackIso`, the restriction to `U` of the isomorphism for `p` and
`q` is the isomorphism for their restrictions `(p ≫ q)⁻¹ U ⟶ q⁻¹ U` and `q⁻¹ U ⟶ U`, with the
restricted actions and the restriction of `F'` to `q⁻¹ U`. On sections, both sides send an
invariant section of `F'` to its image under the units of the pullbacks along the two sides of
the square `i_W ≫ p = p_W ≫ i_W'`. The hypotheses for the restriction of `p` follow from those
for `p`. -/
theorem sheafRestrict_mapIso_invariantPushforwardPullbackCompIso_trans
    (hπ : Function.Surjective π) (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ ρ g y = z) :
    U.sheafRestrict.mapIso (invariantPushforwardPullbackCompIso e' π p hp q hq hπ hopen hsurj
          horb) ≪≫
        ((e'.comap π).pullback p hp).sheafRestrictInvariantPushforwardIso (p ≫ q)
          (comp_apply_eq_comp_apply π p q hp hq) U ≪≫
        invariantPushforwardRestrictPullbackIso hp hq U e' =
      e'.sheafRestrictInvariantPushforwardIso q hq U ≪≫
        invariantPushforwardPullbackCompIso (e'.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)) π
          (((Opens.map q).obj U).ofHomRestrictPreimage p)
          (restrictPreimage_restrictAction_comp_apply hp _ (mapsTo_map_obj_of_apply_eq q hq U))
          (U.ofHomRestrictPreimage q) (restrictPreimage_restrictAction_apply q hq U) hπ
          (IsOpenMap.restrictPreimage hopen _) (Set.restrictPreimage_surjective _ hsurj)
          (exists_restrictAction_eq_of_restrictPreimage_apply_eq _ _ horb) := by
  ext1
  refine Sheaf.hom_ext (NatTrans.ext (funext fun ⟨V⟩ ↦ ?_))
  ext s
  apply ((((e'.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).comap π).pullback _
    (restrictPreimage_restrictAction_comp_apply hp _
      (mapsTo_map_obj_of_apply_eq q hq U))).invariantPushforwardObjEquiv
    (((Opens.map q).obj U).ofHomRestrictPreimage p ≫ U.ofHomRestrictPreimage q)
    (comp_apply_eq_comp_apply π _ _
      (restrictPreimage_restrictAction_comp_apply hp _ (mapsTo_map_obj_of_apply_eq q hq U))
      (restrictPreimage_restrictAction_apply q hq U)) V).injective
  refine Subtype.ext ?_
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  -- `ext` states the right side with `ModuleCat.Hom.hom`, which `rw` does not see as the
  -- `ConcreteCategory.hom` of `NatTrans.comp_app_apply` and of the section lemma
  erw [NatTrans.comp_app_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackCompIso_hom_app_apply]
  rw [invariantPushforwardRestrictPullbackIso_hom,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply]
  refine (coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply
    (U.ofHomRestrictPreimage (p ≫ q)) _
    (IsHom.restrict_pullbackCompIsoOfComm_hom_app hp e' _ (mapsTo_map_obj_of_apply_eq q hq U)) V
    _).trans ?_
  refine Eq.trans (congrArg _
    (coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply
      ((e'.comap π).pullback p hp) (p ≫ q) (comp_apply_eq_comp_apply π p q hp hq) U V _)) ?_
  rw [Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply]
  have hA : ((((e'.comap π).pullback p hp).invariantPushforwardObjEquiv (p ≫ q)
      (comp_apply_eq_comp_apply π p q hp hq) (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))
      ((U.sheafRestrict.mapIso (invariantPushforwardPullbackCompIso e' π p hp q hq hπ hopen hsurj
        horb)).hom.hom.app (op V) s) :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map (p ≫ q)).obj
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))) =
      (Sheaf.pullbackPushforwardUnit p F').app
        (op ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))
        (e'.invariantPushforwardObjEquiv q hq _
          (eqToHom (U.sheafRestrict_obj_obj_obj' (e'.invariantPushforward q hq) V) s)) :=
    coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackCompIso_hom_app_apply e' π p
      hp q hq hπ hopen hsurj horb _ _
  rw [hA]
  generalize (e'.invariantPushforwardObjEquiv q hq _
    (eqToHom (U.sheafRestrict_obj_obj_obj' (e'.invariantPushforward q hq) V) s) :
      F'.obj.obj (op ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))) = t
  have hn := ConcreteCategory.congr_hom (((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (ofHom_subtypeVal_comp p (Set.mapsTo_preimage p ((Opens.map q).obj U : Set Y')))).hom.app
      F').hom.naturality (homOfLE (Opens.map_restrictPreimage_obj_le (p ≫ q) U V)).op)
    ((Sheaf.pullbackPushforwardUnit (ofHom (ContinuousMap.subtypeVal ((Opens.map (p ≫ q)).obj U :
      Set Y))) ((Sheaf.pullback _ p).obj F')).app _ ((Sheaf.pullbackPushforwardUnit p F').app _ t))
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans (hn.trans
    ((ConcreteCategory.comp_apply _ _ _).trans ?_))
  refine (congrArg (ConcreteCategory.hom (C := ModuleCat.{u} k) _)
    (Sheaf.pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply
      (ofHom_subtypeVal_comp p (Set.mapsTo_preimage p ((Opens.map q).obj U : Set Y'))) F'
      ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)) t)).trans ?_
  have hu := ConcreteCategory.congr_hom ((Sheaf.pullbackPushforwardUnit
    (((Opens.map q).obj U).ofHomRestrictPreimage p)
    ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y')))).obj
      F')).naturality (homOfLE (Opens.map_restrictPreimage_obj_le q U V)).op)
    ((Sheaf.pullbackPushforwardUnit (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U :
      Set Y'))) F').app _ t)
  refine Eq.trans ?_ ((ConcreteCategory.comp_apply _ _ _).symm.trans
    (hu.trans (ConcreteCategory.comp_apply _ _ _))).symm
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
  refine ConcreteCategory.congr_hom ?_ _
  -- morphisms between two opens are equal by proof irrelevance
  exact (Functor.map_comp _ _ _).symm

end EquivariantStructure

end SymplecticGeometry

end
