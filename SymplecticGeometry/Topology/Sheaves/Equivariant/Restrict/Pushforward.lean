/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import SymplecticGeometry.Topology.Sheaves.BaseChange.OpenInclusion
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Restrict.Basic

/-!
# Restricting the pushforward of an equivariant sheaf to the preimage of an open set

Let a group `G` act on spaces `Y₁` and `Y` through `σ` and `ρ`, let `j : Y₁ ⟶ Y` be a map with
`j ∘ σ g = ρ g ∘ j`, let `p : Y ⟶ X` be a map with `p ∘ ρ g = p`, and let `F` be a
`G`-equivariant sheaf of modules on `Y₁`. For an open `U` of `X`, put `W = p⁻¹ U`, an open of `Y`
that the action maps into itself, and let `j_W : j⁻¹ W ⟶ W` be the restriction of `j`.

The restriction to `W` of `j_* F` and the pushforward along `j_W` of the restriction of `F` to
`j⁻¹ W` are identified by the base change morphism of the square of the inclusions of `W` and
`j⁻¹ W` (`TopCat.Sheaf.pullbackPushforwardBaseChange` of the square
`TopologicalSpace.Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp`), which is an isomorphism
since `W` is open
(`TopologicalSpace.Opens.isIso_pullbackPushforwardBaseChange_app_ofHomVal_comp`) and equivariant
(`EquivariantStructure.IsHom.restrictOpen_pushforward_pullbackPushforwardBaseChange_app`). It thus
induces an isomorphism of the sheaves of invariant sections of the pushforwards of both along the
restriction `W ⟶ U` of `p` (`invariantPushforwardRestrictPushforwardIso`). On sections it is the
base change morphism
(`coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPushforwardIso_hom_app_apply`).
A section of the restriction of `j_* F` of the form that
`coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply` produces,
the unit of the inclusion of `W` applied to a section `t` of `j_* F` and restricted, is sent to
the unit of the inclusion of `j⁻¹ W` applied to `t`, read as a section of `F`, and restricted
(`coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPushforwardIso_hom_app_eq`).

The construction follows `invariantPushforwardRestrictPullbackIso`, its counterpart for a
pullback, in `SymplecticGeometry/Topology/Sheaves/Equivariant/Restrict/Pullback.lean`.

## References

* [R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3][Hartshorne1977]
* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Group G] {Y₁ Y X : TopCat.{u}} {σ : G →* (Y₁ ≃ₜ Y₁)} {ρ : G →* (Y ≃ₜ Y)}
  {j : Y₁ ⟶ Y} (hj : ∀ g y, j (σ g y) = ρ g (j y)) {p : Y ⟶ X} (hp : ∀ g y, p (ρ g y) = p y)
  (U : Opens X)

variable {k : Type u} [Ring k] {F : Y₁.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure σ F)

/-- The isomorphism of the sheaves of invariant sections on an open `U` of `X` induced by the
equivariant base change isomorphism of the open inclusion of `W = p⁻¹ U`: from the invariant
pushforward along the restriction `W ⟶ U` of `p` of the restriction to `W` of `j_* F`, to that of
the pushforward along the restriction `j⁻¹ W ⟶ W` of `j` of the restriction of `F` to `j⁻¹ W`. -/
noncomputable def invariantPushforwardRestrictPushforwardIso :
    ((e.pushforward j hj).restrictOpen _ (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforward
        (U.ofHomRestrictPreimage p) (Opens.ofHomRestrictPreimage_restrictAction_apply p hp U) ≅
      ((e.restrictOpen ((Opens.map j).obj ((Opens.map p).obj U)) fun g ↦
          Function.Semiconj.mapsTo_preimage (hj g)
            (mapsTo_map_obj_of_apply_eq p hp U g)).pushforward
          (((Opens.map p).obj U).ofHomRestrictPreimage j)
          (Opens.ofHomRestrictPreimage_restrictAction_comp_apply (π := MonoidHom.id G) hj _
            (mapsTo_map_obj_of_apply_eq p hp U))).invariantPushforward
        (U.ofHomRestrictPreimage p) (Opens.ofHomRestrictPreimage_restrictAction_apply p hp U) :=
  have := Opens.isIso_pullbackPushforwardBaseChange_app_ofHomVal_comp _ j ((Opens.map p).obj U) F
  invariantPushforwardMapIso _ _
    (asIso ((Sheaf.pullbackPushforwardBaseChange _
      (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp j ((Opens.map p).obj U))).app F))
    (IsHom.restrictOpen_pushforward_pullbackPushforwardBaseChange_app e j hj _
      (mapsTo_map_obj_of_apply_eq p hp U))

/-- The forward map of `invariantPushforwardRestrictPushforwardIso` is the map of invariant
pushforwards induced by the equivariant base change morphism
`IsHom.restrictOpen_pushforward_pullbackPushforwardBaseChange_app`. -/
theorem invariantPushforwardRestrictPushforwardIso_hom :
    (invariantPushforwardRestrictPushforwardIso hj hp U e).hom =
      invariantPushforwardMap _ _ _
        (IsHom.restrictOpen_pushforward_pullbackPushforwardBaseChange_app e j hj _
          (mapsTo_map_obj_of_apply_eq p hp U)) := by
  rw [invariantPushforwardRestrictPushforwardIso]
  exact invariantPushforwardMapIso_hom _ _ _ _

/-- On sections over an open `V` of `U`, read through `invariantPushforwardObjEquiv` on both
sides, `invariantPushforwardRestrictPushforwardIso` is the base change morphism from the
restriction of `j_* F` to `W = p⁻¹ U` to the pushforward along `j⁻¹ W ⟶ W` of the restriction of
`F` to `j⁻¹ W`, over the preimage of `V` in `W`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPushforwardIso_hom_app_apply
    (V : Opens U)
    (s : (((e.pushforward j hj).restrictOpen _
        (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforward
        (U.ofHomRestrictPreimage p)
        (Opens.ofHomRestrictPreimage_restrictAction_apply p hp U)).obj.obj
          (op V)) :
    ((((e.restrictOpen ((Opens.map j).obj ((Opens.map p).obj U)) fun g ↦
          Function.Semiconj.mapsTo_preimage (hj g)
            (mapsTo_map_obj_of_apply_eq p hp U g)).pushforward
          (((Opens.map p).obj U).ofHomRestrictPreimage j)
          (Opens.ofHomRestrictPreimage_restrictAction_comp_apply (π := MonoidHom.id G) hj _
            (mapsTo_map_obj_of_apply_eq p hp U))).invariantPushforwardObjEquiv
        (U.ofHomRestrictPreimage p) (Opens.ofHomRestrictPreimage_restrictAction_apply p hp U) V)
        ((invariantPushforwardRestrictPushforwardIso hj hp U e).hom.hom.app (op V) s)).val =
      ((Sheaf.pullbackPushforwardBaseChange _
          (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp j ((Opens.map p).obj U))).app
          F).hom.app (op ((Opens.map (U.ofHomRestrictPreimage p)).obj V))
        ((((e.pushforward j hj).restrictOpen _
          (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforwardObjEquiv
          (U.ofHomRestrictPreimage p) (Opens.ofHomRestrictPreimage_restrictAction_apply p hp U) V
          s).val) := by
  rw [invariantPushforwardRestrictPushforwardIso_hom]
  exact coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply
    (U.ofHomRestrictPreimage p) _
    (IsHom.restrictOpen_pushforward_pullbackPushforwardBaseChange_app e j hj _
      (mapsTo_map_obj_of_apply_eq p hp U)) V _

/-- On sections over an open `V` of `U`, read through `invariantPushforwardObjEquiv` on both
sides: let `W'` be the preimage under `p` of the image of `V` in `X`, and let `s` be an invariant
section whose underlying section of the restriction of `j_* F` to `W = p⁻¹ U` is a section `t` of
`j_* F` over `W'`, taken by the unit of the inclusion `W ⟶ Y` over `W'` and restricted to the
preimage of `V` in `W` (the form of
`coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply`). Then
`invariantPushforwardRestrictPushforwardIso` sends `s` to the section `t` of `F` over `j⁻¹ W'`,
taken by the unit of the inclusion `j⁻¹ W ⟶ Y₁` over `j⁻¹ W'`, restricted to the preimage of `V`
in `j⁻¹ W` and read as a section of the pushforward along `j⁻¹ W ⟶ W`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPushforwardIso_hom_app_eq
    (V : Opens U)
    (s : (((e.pushforward j hj).restrictOpen _
        (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforward
        (U.ofHomRestrictPreimage p)
        (Opens.ofHomRestrictPreimage_restrictAction_apply p hp U)).obj.obj
          (op V))
    (t : ((Sheaf.pushforward _ j).obj F).obj.obj
      (op ((Opens.map p).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))))
    (hs : (((e.pushforward j hj).restrictOpen _
        (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforwardObjEquiv
          (U.ofHomRestrictPreimage p) (Opens.ofHomRestrictPreimage_restrictAction_apply p hp U) V
          s).val =
      ((Sheaf.pullback _ ((Opens.map p).obj U).ofHomVal).obj
          ((Sheaf.pushforward _ j).obj F)).presheaf.map
          (homOfLE (Opens.map_restrictPreimage_obj_le p U V)).op
        ((Sheaf.pullbackPushforwardUnit _ ((Sheaf.pushforward _ j).obj F)).app
          (op ((Opens.map p).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))) t)) :
    ((((e.restrictOpen ((Opens.map j).obj ((Opens.map p).obj U)) fun g ↦
          Function.Semiconj.mapsTo_preimage (hj g)
            (mapsTo_map_obj_of_apply_eq p hp U g)).pushforward
          (((Opens.map p).obj U).ofHomRestrictPreimage j)
          (Opens.ofHomRestrictPreimage_restrictAction_comp_apply (π := MonoidHom.id G) hj _
            (mapsTo_map_obj_of_apply_eq p hp U))).invariantPushforwardObjEquiv
        (U.ofHomRestrictPreimage p) (Opens.ofHomRestrictPreimage_restrictAction_apply p hp U) V)
        ((invariantPushforwardRestrictPushforwardIso hj hp U e).hom.hom.app (op V) s)).val =
      (Sheaf.pushforwardObjObjIso (((Opens.map p).obj U).ofHomRestrictPreimage j)
          ((Sheaf.pullback _ ((Opens.map j).obj ((Opens.map p).obj U)).ofHomVal).obj F)
          ((Opens.map (U.ofHomRestrictPreimage p)).obj V)).inv
        (((Sheaf.pullback _ ((Opens.map j).obj ((Opens.map p).obj U)).ofHomVal).obj
            F).presheaf.map
          (homOfLE fun x hx ↦ Opens.map_restrictPreimage_obj_le p U V hx).op
          ((Sheaf.pullbackPushforwardUnit _ F).app
            (op ((Opens.map j).obj
              ((Opens.map p).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))))
            ((Sheaf.pushforwardObjObjIso j F
              ((Opens.map p).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))).hom
              t))) := by
  -- the base change lemma of `BaseChange/Basic.lean`, with the last identification moved to the
  -- right side and applied to `t`
  have H :=
    Sheaf.pullbackPushforwardUnit_app_comp_map_comp_pullbackPushforwardBaseChange_app_hom_app
      (ModuleCat.{u} k)
      (Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp j ((Opens.map p).obj U)) F
      (homOfLE (Opens.map_restrictPreimage_obj_le p U V))
      (homOfLE fun x hx ↦ Opens.map_restrictPreimage_obj_le p U V hx)
  simp only [← Category.assoc] at H
  rw [← Iso.eq_comp_inv] at H
  have h := ConcreteCategory.congr_hom H t
  simp only [ConcreteCategory.comp_apply] at h
  rw [coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictPushforwardIso_hom_app_apply,
    hs]
  exact h

end EquivariantStructure

end SymplecticGeometry

end
