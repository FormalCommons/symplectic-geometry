/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Presheaves on a space: restriction maps and the pullback along an open map

Since the category of open subsets of a space is thin, the restriction maps of a presheaf along
`U ⟶ V` and back along `V ⟶ U` compose to the identity (`TopCat.Presheaf.map_comp_map_eq_id`).
This cancels restrictions along equalities of opens whose objects are written in two ways that
`rw` and `simp` do not identify, such as through a pushforward and through preimages.

For an open map `f : X ⟶ Y`, Mathlib's `IsOpenMap.pullbackIso` identifies the sections of the
presheaf pullback `f⁻¹ ℱ` over an open `V` of `X` with the sections of `ℱ` over `f(V)`. Composed
with the unit `ℱ ⟶ f_* f⁻¹ ℱ` of the presheaf pullback, it gives the restriction maps of `ℱ`
along `f(f⁻¹ U) ⊆ U`
(`IsOpenMap.pullbackPushforwardAdjunction_unit_app_app_comp_pullbackIso_hom_app_app`). The proof
reads the unit as a leg of the pointwise left Kan extension, by Tau Ceti's
`TopCat.Presheaf.pullbackPushforwardAdjunction_unit_app_app_comp_map`.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace TopCat.Presheaf

/-- Restricting the sections of a presheaf along `i : U ⟶ V` and then back along `j : V ⟶ U`
is the identity. -/
@[reassoc]
theorem map_comp_map_eq_id {X : TopCat.{u}} {C : Type*} [Category* C] (P : X.Presheaf C)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (j : V ⟶ U) : P.map i ≫ P.map j = 𝟙 _ := by
  rw [← P.map_comp, Subsingleton.elim (i ≫ j) (𝟙 U), P.map_id]

end TopCat.Presheaf

/-- For an open map `f : X ⟶ Y` and a presheaf `ℱ` on `Y`, the unit `ℱ ⟶ f_* f⁻¹ ℱ` of the
presheaf pullback at an open `U` of `Y`, followed by Mathlib's identification
`IsOpenMap.pullbackIso` of `(f⁻¹ ℱ)(f⁻¹ U)` with `ℱ(f(f⁻¹ U))`, is the restriction map of `ℱ`
along `f(f⁻¹ U) ⊆ U`. -/
theorem IsOpenMap.pullbackPushforwardAdjunction_unit_app_app_comp_pullbackIso_hom_app_app
    {C : Type v} [Category.{u} C] [Limits.HasColimits C] {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : IsOpenMap f) (ℱ : Y.Presheaf C) (U : Opens Y) :
    ((TopCat.Presheaf.pullbackPushforwardAdjunction C f).unit.app ℱ).app (op U) ≫
        (hf.pullbackIso.hom.app ℱ).app (op ((Opens.map f).obj U)) =
      ℱ.map (hf.adjunction.counit.app U).op := by
  -- `U` with the identity of `f⁻¹ U`, as an object of the diagram whose colimit is `(f⁻¹ ℱ)(f⁻¹ U)`
  let j : CostructuredArrow (Opens.map f).op (op ((Opens.map f).obj U)) :=
    CostructuredArrow.mk (Y := op U) (𝟙 _)
  have e : ((TopCat.Presheaf.pullbackPushforwardAdjunction C f).unit.app ℱ).app (op U) =
      ((Functor.LeftExtension.mk ((Opens.map f).op.leftKanExtension ℱ)
        ((Opens.map f).op.leftKanExtensionUnit ℱ)).coconeAt
        (op ((Opens.map f).obj U))).ι.app j := by
    simpa [j] using TopCat.Presheaf.pullbackPushforwardAdjunction_unit_app_app_comp_map f ℱ j
  rw [IsOpenMap.pullbackIso_hom_app_app]
  unfold TopCat.Presheaf.pullbackObjObjOfImageOpen
  dsimp only [unop_op]
  rw [e]
  refine (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom _ _ j).trans ?_
  rw [Limits.coconeOfDiagramTerminal_ι_app]
  -- both sides are `ℱ.map` of a morphism between the same two opens, and opens form a preorder
  rfl

end
