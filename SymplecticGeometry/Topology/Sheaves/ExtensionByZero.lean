/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.ExtensionByZero
import SymplecticGeometry.Topology.Sheaves.Restrict

/-!
# Sheaves that are extensions by zero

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

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.1.19.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u v

namespace TopologicalSpace.Opens

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C] [HasColimits C]
  {X : TopCat.{v}} [HasSheafify (Opens.grothendieckTopology X) C] (U : Opens X)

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
  · -- the unit is invertible, so the triangle identity makes the restricted counit invertible
    have : IsIso ((U.extendByZeroAdjunction C).unit.app (U.sheafRestrict.obj F) ≫
        U.sheafRestrict.map ((U.extendByZeroAdjunction C).counit.app F)) := by
      rw [(U.extendByZeroAdjunction C).right_triangle_components F]; exact IsIso.id _
    have := IsIso.of_isIso_comp_left ((U.extendByZeroAdjunction C).unit.app _)
      (U.sheafRestrict.map ((U.extendByZeroAdjunction C).counit.app F))
    exact U.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map _ hx
  · exact ⟨0, (U.isZero_stalk_extendByZero_obj _ hx).eq_of_src _ _, (hF x hx).eq_of_src _ _⟩

end TopologicalSpace.Opens
