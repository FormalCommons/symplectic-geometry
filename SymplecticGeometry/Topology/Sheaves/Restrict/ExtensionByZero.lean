/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero

/-!
# Restriction to an open subset and extension by zero

Let `F` be a sheaf on `X` with values in a concrete category such as modules over a ring, and let
`U` and `V` be open subsets of `X`. Write `j_! j^*` for the extension by zero of the restriction to
an open subset (`TopCat.Sheaf.extendByZeroRestrictFunctor`). The restriction to `V` of
`j_{U!} j_U^* F` is `j_! j^*` of the restriction of `F` to `V`, taken from the trace
`V ∩ U` of `U` on `V`: this file builds the isomorphism
(`TopologicalSpace.Opens.sheafRestrictExtendByZeroRestrictIso`).

As for the sheaf pullback (`TopCat.Sheaf.pullbackExtendByZeroRestrictIso`, whose proof this one
follows), the proof goes through stalks. The stalks of the restriction are those of
`j_{U!} j_U^* F` (`TopologicalSpace.Opens.sheafRestrictStalkIso`), so they vanish off `U`, and the
restriction to `V` of the counit `j_{U!} j_U^* F → F` is an isomorphism on the stalks at the
points of `V ∩ U`. `TopologicalSpace.Opens.isoExtendByZeroObj` then gives the isomorphism, which
the counits determine
(`TopologicalSpace.Opens.sheafRestrictExtendByZeroRestrictIso_inv_comp_sheafRestrict_map_counit`
and `TopologicalSpace.Opens.sheafRestrictExtendByZeroRestrictIso_hom_comp_counit`).

## References

* [R. Hartshorne, *Algebraic Geometry*, Exercise II.1.19][Hartshorne1977], for extension by zero.
-/

public section

open CategoryTheory Limits TopologicalSpace TopCat

universe u v

namespace TopologicalSpace.Opens

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC] [HasZeroObject C]
  [HasColimits C] [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms] {X : TopCat.{v}}
  [HasSheafify (Opens.grothendieckTopology X) C] (V : Opens X)
  [HasSheafify (Opens.grothendieckTopology (TopCat.of V)) C] (F : X.Sheaf C) (U : Opens X)

omit [HasLimits C] [HasSheafify (Opens.grothendieckTopology (TopCat.of V)) C] in
/-- The stalks of the restriction to `V` of the extension by zero `j_! j^* F` from an open subset
`U` vanish at the points of `V` outside `U`. -/
theorem isZero_stalk_sheafRestrict_obj_extendByZeroRestrictFunctor_obj {x : TopCat.of V}
    (hx : x ∉ (Opens.map V.ofHomVal).obj U) :
    IsZero (Presheaf.stalk (X := TopCat.of V)
      (V.sheafRestrict.obj ((Sheaf.extendByZeroRestrictFunctor F).obj U)).obj x) :=
  (U.isZero_stalk_extendByZero_obj _ hx).of_iso (V.sheafRestrictStalkIso _ x)

omit [HasSheafify (Opens.grothendieckTopology (TopCat.of V)) C] in
include FC CC in
/-- The restriction to `V` of the counit `j_! j^* F → F` of extension by zero from `U` restricts
to an isomorphism on the trace `V ∩ U` of `U` on `V`. -/
theorem isIso_sheafRestrict_map_sheafRestrict_map_extendByZeroAdjunction_counit_app :
    IsIso (((Opens.map V.ofHomVal).obj U).sheafRestrict.map
      (V.sheafRestrict.map ((U.extendByZeroAdjunction C).counit.app F))) :=
  ((Opens.map V.ofHomVal).obj U).isIso_sheafRestrict_map_of_isIso_stalkFunctor_map _
    fun x hx ↦ by
      have := U.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
      have : IsIso ((Presheaf.stalkFunctor C x).map
          (V.sheafRestrict.map ((U.extendByZeroAdjunction C).counit.app F)).hom ≫
            (V.sheafRestrictStalkIso F x).hom) := by
        -- `erw`: the stalk functor here is that of the space `↥V`, the lemma's that of
        -- `TopCat.of ↥V`, which agree only up to unfolding `TopCat.of`
        erw [sheafRestrictStalkIso_hom_naturality]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (V.sheafRestrictStalkIso F x).hom

include FC CC in
/-- **Restriction to an open subset commutes with extension by zero**: for a sheaf `F` on `X` and
open subsets `U` and `V` of `X`, the isomorphism from the restriction to `V` of `j_{U!} j_U^* F`
to `j_! j^*` of the restriction of `F` to `V`, from the trace `V ∩ U` of `U` on `V`. -/
noncomputable def sheafRestrictExtendByZeroRestrictIso :
    V.sheafRestrict.obj ((Sheaf.extendByZeroRestrictFunctor F).obj U) ≅
      (Sheaf.extendByZeroRestrictFunctor (V.sheafRestrict.obj F)).obj
        ((Opens.map V.ofHomVal).obj U) :=
  have := V.isIso_sheafRestrict_map_sheafRestrict_map_extendByZeroAdjunction_counit_app F U
  ((Opens.map V.ofHomVal).obj U).isoExtendByZeroObj
    (fun _ hx ↦ V.isZero_stalk_sheafRestrict_obj_extendByZeroRestrictFunctor_obj F U hx)
    (asIso (((Opens.map V.ofHomVal).obj U).sheafRestrict.map
      (V.sheafRestrict.map ((U.extendByZeroAdjunction C).counit.app F))))

theorem sheafRestrictExtendByZeroRestrictIso_def :
    haveI := V.isIso_sheafRestrict_map_sheafRestrict_map_extendByZeroAdjunction_counit_app F U
    V.sheafRestrictExtendByZeroRestrictIso F U =
      ((Opens.map V.ofHomVal).obj U).isoExtendByZeroObj
        (fun _ hx ↦ V.isZero_stalk_sheafRestrict_obj_extendByZeroRestrictFunctor_obj F U hx)
        (asIso (((Opens.map V.ofHomVal).obj U).sheafRestrict.map
          (V.sheafRestrict.map ((U.extendByZeroAdjunction C).counit.app F)))) :=
  (rfl)

/-- The inverse of the isomorphism `sheafRestrictExtendByZeroRestrictIso`, followed by the
restriction to `V` of the counit of extension by zero from `U` at `F`, is the counit of extension
by zero from `V ∩ U` at the restriction of `F` to `V`. -/
@[reassoc (attr := simp)]
theorem sheafRestrictExtendByZeroRestrictIso_inv_comp_sheafRestrict_map_counit :
    (V.sheafRestrictExtendByZeroRestrictIso F U).inv ≫
        V.sheafRestrict.map ((U.extendByZeroAdjunction C).counit.app F) =
      (((Opens.map V.ofHomVal).obj U).extendByZeroAdjunction C).counit.app
        (V.sheafRestrict.obj F) :=
  have := V.isIso_sheafRestrict_map_sheafRestrict_map_extendByZeroAdjunction_counit_app F U
  ((Opens.map V.ofHomVal).obj U).isoExtendByZeroObj_inv_comp_eq_counit _ _ _ (asIso_hom _).symm

/-- The isomorphism `sheafRestrictExtendByZeroRestrictIso`, followed by the counit of extension by
zero from `V ∩ U` at the restriction of `F` to `V`, is the restriction to `V` of the counit of
extension by zero from `U` at `F`. -/
@[reassoc (attr := simp)]
theorem sheafRestrictExtendByZeroRestrictIso_hom_comp_counit :
    (V.sheafRestrictExtendByZeroRestrictIso F U).hom ≫
        (((Opens.map V.ofHomVal).obj U).extendByZeroAdjunction C).counit.app
          (V.sheafRestrict.obj F) =
      V.sheafRestrict.map ((U.extendByZeroAdjunction C).counit.app F) := by
  rw [← sheafRestrictExtendByZeroRestrictIso_inv_comp_sheafRestrict_map_counit,
    Iso.hom_inv_id_assoc]

end TopologicalSpace.Opens

end
