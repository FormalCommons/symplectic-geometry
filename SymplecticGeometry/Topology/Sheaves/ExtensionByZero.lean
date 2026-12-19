/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.ExtensionByZero
import SymplecticGeometry.Topology.Sheaves.Restrict

/-!
# Extension by zero along open subsets

Let `U` be an open subset of a topological space `X`, with inclusion `j`. Tau Ceti's extension by
zero `j_!` (`TopologicalSpace.Opens.extendByZero`) is left adjoint to restriction `j^*`
(`TopologicalSpace.Opens.extendByZeroAdjunction`). This file shows that a sheaf `F` on `X`, with
values in a concrete category such as modules over a ring, whose stalks vanish at the points
outside `U` is the extension by zero of its restriction: the counit `j_! j^* F → F` is an
isomorphism (`TopologicalSpace.Opens.isIso_extendByZeroAdjunction_counit_app`).

The proof checks this on stalks. At a point of `U`, the triangle identity of the adjunction, with
the invertibility of its unit (`TopologicalSpace.Opens.isIso_extendByZeroAdjunction_unit`), shows
that the counit restricts to an isomorphism on `U`, hence on stalks at points of `U`
(`TopologicalSpace.Opens.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map`). At a point outside
`U`, both stalks are zero (`TopologicalSpace.Opens.isZero_stalk_extendByZero_obj`).

The file also compares the sheaves `j_{V!} j_V^* F` for nested open subsets. For `V ≤ W`, the
restriction to `V` of the counit `j_{W!} j_W^* F → F` is an isomorphism
(`TopologicalSpace.Opens.isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app`), so the
adjunction for `V` gives a morphism `j_{V!} j_V^* F → j_{W!} j_W^* F`
(`TopologicalSpace.Opens.extendByZeroRestrictMap`), the only one whose composite with the counit
of `W` is the counit of `V` (`TopologicalSpace.Opens.extendByZeroRestrictMap_comp_counit`,
`TopologicalSpace.Opens.extendByZero_obj_sheafRestrict_hom_ext`). These morphisms form a functor
on the open subsets of `X` (`TopCat.Sheaf.extendByZeroRestrictFunctor`). At a point of `V` the
counit identifies the stalk of `j_{V!} j_V^* F` with that of `F`
(`TopologicalSpace.Opens.extendByZeroRestrictStalkIso`), compatibly with these morphisms, which
are therefore isomorphisms on the stalks at the points of `V`
(`TopologicalSpace.Opens.isIso_stalkFunctor_map_extendByZeroRestrictMap`).

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.1.19.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u v

namespace TopologicalSpace.Opens

variable {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D] {X : TopCat.{u}}
  [HasSheafify (Opens.grothendieckTopology X) D]

/-- For open subsets `V ≤ W`, the restriction to `V` of the counit `j_! j^* F → F` of extension by
zero along `W` is an isomorphism. -/
theorem isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app {V W : Opens X} (h : V ≤ W)
    (F : X.Sheaf D) :
    IsIso (V.sheafRestrict.map ((W.extendByZeroAdjunction D).counit.app F)) := by
  -- the unit is invertible, so the triangle identity makes the counit invertible on `W`
  have : IsIso ((W.extendByZeroAdjunction D).unit.app (W.sheafRestrict.obj F) ≫
      W.sheafRestrict.map ((W.extendByZeroAdjunction D).counit.app F)) := by
    rw [(W.extendByZeroAdjunction D).right_triangle_components F]; exact IsIso.id _
  have := IsIso.of_isIso_comp_left ((W.extendByZeroAdjunction D).unit.app _)
    (W.sheafRestrict.map ((W.extendByZeroAdjunction D).counit.app F))
  exact (NatIso.isIso_map_iff (sheafRestrictionCompositionIso h) _).1
    (inferInstanceAs (IsIso ((restrictAlongInclusion h).map (W.sheafRestrict.map _))))

/-- For open subsets `V ≤ W`, the morphism `j_{V!} j_V^* F → j_{W!} j_W^* F` between the extensions
by zero of the restrictions of a sheaf `F`: the unique one whose composite with the counit of `W`
is the counit of `V` (`TopologicalSpace.Opens.extendByZeroRestrictMap_comp_counit`). -/
noncomputable def extendByZeroRestrictMap {V W : Opens X} (h : V ≤ W) (F : X.Sheaf D) :
    (V.extendByZero D).obj (V.sheafRestrict.obj F) ⟶
      (W.extendByZero D).obj (W.sheafRestrict.obj F) :=
  have := isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app h F
  ((V.extendByZeroAdjunction D).homEquiv _ _).symm
    (inv (V.sheafRestrict.map ((W.extendByZeroAdjunction D).counit.app F)))

/-- Two morphisms `j_{V!} j_V^* F → j_{W!} j_W^* F`, for `V ≤ W`, agree if their composites with
the counit `j_{W!} j_W^* F → F` agree. -/
theorem extendByZero_obj_sheafRestrict_hom_ext {V W : Opens X} (h : V ≤ W) {F : X.Sheaf D}
    {f g : (V.extendByZero D).obj (V.sheafRestrict.obj F) ⟶
      (W.extendByZero D).obj (W.sheafRestrict.obj F)}
    (hfg : f ≫ (W.extendByZeroAdjunction D).counit.app F =
      g ≫ (W.extendByZeroAdjunction D).counit.app F) : f = g := by
  have := isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app h F
  apply ((V.extendByZeroAdjunction D).homEquiv _ _).injective
  rw [← cancel_mono (V.sheafRestrict.map ((W.extendByZeroAdjunction D).counit.app F)),
    ← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_right, hfg]

/-- The morphism `j_{V!} j_V^* F → j_{W!} j_W^* F`, followed by the counit of `W`, is the counit
of `V`. -/
@[reassoc (attr := simp)]
theorem extendByZeroRestrictMap_comp_counit {V W : Opens X} (h : V ≤ W) (F : X.Sheaf D) :
    extendByZeroRestrictMap h F ≫ (W.extendByZeroAdjunction D).counit.app F =
      (V.extendByZeroAdjunction D).counit.app F := by
  have := isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app h F
  apply ((V.extendByZeroAdjunction D).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, extendByZeroRestrictMap, Equiv.apply_symm_apply,
    IsIso.inv_hom_id, Adjunction.homEquiv_apply, Adjunction.right_triangle_components]

end TopologicalSpace.Opens

namespace TopologicalSpace.Opens

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C] [HasColimits C]
  {X : TopCat.{v}} [HasSheafify (Opens.grothendieckTopology X) C] (U : Opens X)

/-- At a point of `U`, the counit `j_! j^* F → F` of extension by zero along `U` is an isomorphism
on stalks. -/
theorem isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app (F : X.Sheaf C) {x : X}
    (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map
      ((U.extendByZeroAdjunction C).counit.app F).hom) :=
  have := isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app (le_refl U) F
  U.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map _ hx

/-- At a point `x` of `U`, the stalk at `x` of `j_! j^* F`, the extension by zero of the
restriction of `F` to `U`, is the stalk of `F`, by the counit of extension by zero along `U`. -/
noncomputable def extendByZeroRestrictStalkIso (F : X.Sheaf C) {x : X} (hx : x ∈ U) :
    ((U.extendByZero C).obj (U.sheafRestrict.obj F)).presheaf.stalk x ≅ F.presheaf.stalk x :=
  have := U.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
  asIso ((TopCat.Presheaf.stalkFunctor C x).map ((U.extendByZeroAdjunction C).counit.app F).hom)

theorem extendByZeroRestrictStalkIso_hom (F : X.Sheaf C) {x : X} (hx : x ∈ U) :
    (U.extendByZeroRestrictStalkIso F hx).hom =
      (TopCat.Presheaf.stalkFunctor C x).map ((U.extendByZeroAdjunction C).counit.app F).hom :=
  @asIso_hom _ _ _ _ _ (U.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx)

/-- For open subsets `V ≤ W` and a point `x` of `V`, the morphism
`TopologicalSpace.Opens.extendByZeroRestrictMap` on the stalks at `x`, followed by the
identification of the stalk of `j_{W!} j_W^* F` with that of `F`, is the identification of the
stalk of `j_{V!} j_V^* F` with that of `F`. -/
@[reassoc (attr := simp)]
theorem stalkFunctor_map_extendByZeroRestrictMap_comp_extendByZeroRestrictStalkIso_hom
    {V W : Opens X} (h : V ≤ W) (F : X.Sheaf C) {x : X} (hx : x ∈ V) :
    (TopCat.Presheaf.stalkFunctor C x).map (extendByZeroRestrictMap h F).hom ≫
        (W.extendByZeroRestrictStalkIso F (h hx)).hom =
      (V.extendByZeroRestrictStalkIso F hx).hom := by
  rw [extendByZeroRestrictStalkIso_hom, extendByZeroRestrictStalkIso_hom, ← Functor.map_comp,
    ← ObjectProperty.FullSubcategory.comp_hom, extendByZeroRestrictMap_comp_counit]

/-- For open subsets `V ≤ W`, the morphism `j_{V!} j_V^* F → j_{W!} j_W^* F` is an isomorphism on
the stalks at the points of `V`. -/
theorem isIso_stalkFunctor_map_extendByZeroRestrictMap {V W : Opens X} (h : V ≤ W)
    (F : X.Sheaf C) {x : X} (hx : x ∈ V) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map (extendByZeroRestrictMap h F).hom) := by
  have : IsIso ((TopCat.Presheaf.stalkFunctor C x).map (extendByZeroRestrictMap h F).hom ≫
      (W.extendByZeroRestrictStalkIso F (h hx)).hom) := by
    rw [stalkFunctor_map_extendByZeroRestrictMap_comp_extendByZeroRestrictStalkIso_hom h F hx]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (W.extendByZeroRestrictStalkIso F (h hx)).hom

/-- **A sheaf supported on an open subset is the extension by zero of its restriction.** For a
sheaf `F` on `X`, with values in a concrete category whose forgetful functor preserves limits and
filtered colimits and reflects isomorphisms, if the stalks of `F` vanish at every point outside an
open subset `U`, then the counit `j_! j^* F → F` of the adjunction between extension by zero and
restriction along the inclusion `j` of `U` is an isomorphism. -/
theorem isIso_extendByZeroAdjunction_counit_app {FC : C → C → Type*} {CC : C → Type v}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC] [HasLimits C]
    [PreservesLimits (CategoryTheory.forget C)]
    [PreservesFilteredColimits (CategoryTheory.forget C)]
    [(CategoryTheory.forget C).ReflectsIsomorphisms] {F : X.Sheaf C}
    (hF : ∀ x ∉ U, IsZero (F.presheaf.stalk x)) :
    IsIso ((U.extendByZeroAdjunction C).counit.app F) := by
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2 fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact U.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
  · exact ⟨0, (U.isZero_stalk_extendByZero_obj _ hx).eq_of_src _ _, (hF x hx).eq_of_src _ _⟩

end TopologicalSpace.Opens

namespace TopCat.Sheaf

open TopologicalSpace.Opens

variable {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D] {X : TopCat.{u}}
  [HasSheafify (Opens.grothendieckTopology X) D]

/-- The functor `V ↦ j_{V!} j_V^* F` on the open subsets of `X`, sending `V` to the extension by
zero of the restriction of the sheaf `F` to `V`, and an inclusion `V ≤ W` to the morphism
`TopologicalSpace.Opens.extendByZeroRestrictMap`. -/
@[expose]
noncomputable def extendByZeroRestrictFunctor (F : X.Sheaf D) : Opens X ⥤ X.Sheaf D where
  obj V := (V.extendByZero D).obj (V.sheafRestrict.obj F)
  map f := extendByZeroRestrictMap (leOfHom f) F
  map_id V := extendByZero_obj_sheafRestrict_hom_ext le_rfl (by simp)
  map_comp f g := extendByZero_obj_sheafRestrict_hom_ext (leOfHom (f ≫ g)) (by simp)

@[simp]
theorem extendByZeroRestrictFunctor_obj (F : X.Sheaf D) (V : Opens X) :
    (extendByZeroRestrictFunctor F).obj V = (V.extendByZero D).obj (V.sheafRestrict.obj F) :=
  (rfl)

@[simp]
theorem extendByZeroRestrictFunctor_map (F : X.Sheaf D) {V W : Opens X} (f : V ⟶ W) :
    (extendByZeroRestrictFunctor F).map f = extendByZeroRestrictMap (leOfHom f) F :=
  (rfl)

end TopCat.Sheaf
