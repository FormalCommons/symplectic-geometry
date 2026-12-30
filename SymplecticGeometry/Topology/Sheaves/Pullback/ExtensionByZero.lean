/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
public import SymplecticGeometry.Topology.Sheaves.Stalks
import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks

/-!
# The sheaf pullback and extension by zero from an open subset

Let `c : L ⟶ Y` be a continuous map, `G` a sheaf on `Y` with values in a concrete category such as
modules over a ring, and `V` an open subset of `Y`, with preimage `c⁻¹ V` in `L`. Write `j_! j^*`
for the extension by zero of the restriction to an open subset
(`TopCat.Sheaf.extendByZeroRestrictFunctor`) and `c^*` for the sheaf pullback
`TopCat.Sheaf.pullback`. This file builds an isomorphism
`c^* (j_{V!} j_V^* G) ≅ j_{c⁻¹V!} j_{c⁻¹V}^* (c^* G)`
(`TopCat.Sheaf.pullbackExtendByZeroRestrictIso`).

The proof goes through stalks. The stalk of `c^* (j_{V!} j_V^* G)` at a point `x` of `L` is that
of `j_{V!} j_V^* G` at `c x` (`TopCat.Sheaf.stalkPullbackIso`), so it vanishes when `x ∉ c⁻¹ V`
(`TopCat.Sheaf.isZero_stalk_pullback_obj_extendByZeroRestrictFunctor_obj`). At the points of
`c⁻¹ V` the pullback of the counit `j_{V!} j_V^* G → G` is an isomorphism on stalks, so it
restricts to an isomorphism on `c⁻¹ V`
(`TopCat.Sheaf.isIso_sheafRestrict_map_pullback_map_extendByZeroAdjunction_counit_app`).
`TopologicalSpace.Opens.isoExtendByZeroObj` then gives the isomorphism.

It is characterized by the counits: its inverse followed by `c^*` of the counit of `V` at `G` is
the counit of `c⁻¹ V` at `c^* G`
(`TopCat.Sheaf.pullbackExtendByZeroRestrictIso_inv_comp_pullback_map_counit`, and the form
`TopCat.Sheaf.pullbackExtendByZeroRestrictIso_hom_comp_counit`). On the stalk at a point `x` of
`c⁻¹ V`, where both sides have the stalk of `G` at `c x`
(`TopologicalSpace.Opens.extendByZeroRestrictStalkIso`, `TopCat.Sheaf.stalkPullbackIso`), it is
the identity (`TopCat.Sheaf.stalkFunctor_map_pullbackExtendByZeroRestrictIso_hom`).

## References

* [R. Hartshorne, *Algebraic Geometry*, Exercise II.1.19][Hartshorne1977], for extension by zero.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u v

namespace TopCat.Sheaf

open TopologicalSpace.Opens

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC] [HasZeroObject C]
  [HasColimits C] [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms] {L Y : TopCat.{v}}
  [HasSheafify (Opens.grothendieckTopology Y) C]
  (c : L ⟶ Y) (G : Y.Sheaf C) (V : Opens Y)

/-- The stalks of the pullback `c^* (j_! j^* G)` of the extension by zero from an open subset `V`
vanish at the points outside `c⁻¹ V`. -/
theorem isZero_stalk_pullback_obj_extendByZeroRestrictFunctor_obj {x : L}
    (hx : x ∉ (Opens.map c).obj V) :
    IsZero (((pullback C c).obj ((extendByZeroRestrictFunctor G).obj V)).presheaf.stalk x) :=
  (V.isZero_stalk_extendByZero_obj _ hx).of_iso (stalkPullbackIso _ c _ x).symm

/-- At a point of `c⁻¹ V`, the pullback along `c` of the counit `j_! j^* G → G` of extension by
zero from `V` is an isomorphism on stalks. -/
theorem isIso_stalkFunctor_map_pullback_map_extendByZeroAdjunction_counit_app {x : L}
    (hx : x ∈ (Opens.map c).obj V) :
    IsIso ((Presheaf.stalkFunctor C x).map
      ((pullback C c).map ((V.extendByZeroAdjunction C).counit.app G)).hom) :=
  have := V.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app G hx
  isIso_stalkFunctor_map_pullback_map c _ x

/-- The pullback along `c` of the counit `j_! j^* G → G` of extension by zero from `V` restricts
to an isomorphism on `c⁻¹ V`. -/
theorem isIso_sheafRestrict_map_pullback_map_extendByZeroAdjunction_counit_app :
    IsIso (((Opens.map c).obj V).sheafRestrict.map
      ((pullback C c).map ((V.extendByZeroAdjunction C).counit.app G))) :=
  ((Opens.map c).obj V).isIso_sheafRestrict_map_of_isIso_stalkFunctor_map _
    fun _ hx ↦ isIso_stalkFunctor_map_pullback_map_extendByZeroAdjunction_counit_app c G V hx

variable [HasSheafify (Opens.grothendieckTopology L) C]

/-- The sheaf pullback along a continuous map `c : L ⟶ Y` commutes with extension by zero from an
open subset: for a sheaf `G` on `Y` and an open subset `V` of `Y`, the isomorphism
`c^* (j_{V!} j_V^* G) ≅ j_{c⁻¹V!} j_{c⁻¹V}^* (c^* G)`. -/
noncomputable def pullbackExtendByZeroRestrictIso :
    (pullback C c).obj ((extendByZeroRestrictFunctor G).obj V) ≅
      (extendByZeroRestrictFunctor ((pullback C c).obj G)).obj ((Opens.map c).obj V) :=
  have := isIso_sheafRestrict_map_pullback_map_extendByZeroAdjunction_counit_app c G V
  ((Opens.map c).obj V).isoExtendByZeroObj
    (fun _ hx ↦ isZero_stalk_pullback_obj_extendByZeroRestrictFunctor_obj c G V hx)
    (asIso (((Opens.map c).obj V).sheafRestrict.map
      ((pullback C c).map ((V.extendByZeroAdjunction C).counit.app G))))

/-- The inverse of `c^* (j_{V!} j_V^* G) ≅ j_{c⁻¹V!} j_{c⁻¹V}^* (c^* G)`, followed by the pullback
along `c` of the counit of extension by zero from `V` at `G`, is the counit of extension by zero
from `c⁻¹ V` at `c^* G`. -/
@[reassoc (attr := simp)]
theorem pullbackExtendByZeroRestrictIso_inv_comp_pullback_map_counit :
    (pullbackExtendByZeroRestrictIso c G V).inv ≫
        (pullback C c).map ((V.extendByZeroAdjunction C).counit.app G) =
      (((Opens.map c).obj V).extendByZeroAdjunction C).counit.app ((pullback C c).obj G) :=
  have := isIso_sheafRestrict_map_pullback_map_extendByZeroAdjunction_counit_app c G V
  ((Opens.map c).obj V).isoExtendByZeroObj_inv_comp_eq_counit _ _ _ (asIso_hom _).symm

/-- The isomorphism `c^* (j_{V!} j_V^* G) ≅ j_{c⁻¹V!} j_{c⁻¹V}^* (c^* G)`, followed by the counit
of extension by zero from `c⁻¹ V` at `c^* G`, is the pullback along `c` of the counit of extension
by zero from `V` at `G`. -/
@[reassoc (attr := simp)]
theorem pullbackExtendByZeroRestrictIso_hom_comp_counit :
    (pullbackExtendByZeroRestrictIso c G V).hom ≫
        (((Opens.map c).obj V).extendByZeroAdjunction C).counit.app ((pullback C c).obj G) =
      (pullback C c).map ((V.extendByZeroAdjunction C).counit.app G) := by
  rw [← pullbackExtendByZeroRestrictIso_inv_comp_pullback_map_counit, Iso.hom_inv_id_assoc]

/-- On stalks at a point `x` of `c⁻¹ V`, the isomorphism
`c^* (j_{V!} j_V^* G) ≅ j_{c⁻¹V!} j_{c⁻¹V}^* (c^* G)` is the identity of the stalk of `G` at `c x`:
read the stalk of the source as that of `j_{V!} j_V^* G` at `c x` (`stalkPullbackIso`) and then
as that of `G` (`extendByZeroRestrictStalkIso`), and the stalk of the target as that of `c^* G`
at `x` (`extendByZeroRestrictStalkIso`) and then as that of `G` at `c x` (`stalkPullbackIso`). -/
theorem stalkFunctor_map_pullbackExtendByZeroRestrictIso_hom {x : L} (hx : c x ∈ V) :
    (stalkPullbackIso _ c _ x).hom ≫
        (Presheaf.stalkFunctor C x).map (pullbackExtendByZeroRestrictIso c G V).hom.hom ≫
        (((Opens.map c).obj V).extendByZeroRestrictStalkIso ((pullback C c).obj G)
          (Opens.mem_map.2 hx)).hom ≫
        (stalkPullbackIso _ c G x).inv =
      (V.extendByZeroRestrictStalkIso G hx).hom := by
  rw [extendByZeroRestrictStalkIso_hom, extendByZeroRestrictStalkIso_hom,
    ← Functor.map_comp_assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    pullbackExtendByZeroRestrictIso_hom_comp_counit, ← stalkPullbackIso_hom_naturality_assoc]
  -- the counit lands in `(𝟭 _).obj G`, which `Functor.id_obj` rewrites to `G`
  simp only [Functor.id_obj, Iso.hom_inv_id, Category.comp_id]

end TopCat.Sheaf
