/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Basic
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites
import SymplecticGeometry.Topology.Sheaves.Restrict.Basic

/-!
# Restricting the sheaf of locally constant functions to an open subset

For an open subset `U` of a topological space `X`, the restriction to `U` of the sheaf of
`k`-modules of locally constant `M`-valued functions on `X` is the sheaf of locally constant
`M`-valued functions on `U`. Over an open `V ⊆ U`, the restricted sheaf has the locally constant
functions on the image of `V` in `X` as sections, and the isomorphism composes them with the
homeomorphism from `V` onto that image (`Topology.IsEmbedding.homeomorphImage`).

## Main definitions

* `TopCat.locallyConstantModuleCatSheafRestrictIso X k M U`: the isomorphism from the restriction
  to `U` of `TopCat.locallyConstantModuleCatSheaf X k M` to
  `TopCat.locallyConstantModuleCatSheaf (TopCat.of U) k M`.

## Main results

* `TopCat.locallyConstantModuleCatSheafRestrictIso_hom_hom_app_objEquiv` and
  `TopCat.locallyConstantModuleCatSheafRestrictIso_inv_hom_app_objEquiv`: what the isomorphism and
  its inverse do to a section, given as a locally constant function through
  `TopCat.locallyConstantModuleCatSheafObjEquiv`.

## Implementation notes

The lemmas on sections are not `simp` lemmas: `simp` does not find them in its index on terms
built with `TopologicalSpace.Opens.sheafRestrict`, though `rw` uses them.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u v w

namespace TopCat

variable {X : TopCat.{v}} {k : Type u} [Ring k] {M : Type w} [AddCommGroup M] [Module k M]
  {U : Opens X}

/-- The component on `V` of `locallyConstantModuleCatSheafRestrictIso`, as a linear equivalence. -/
private def restrictObjEquiv (V : (Opens U)ᵒᵖ) :
    (U.sheafRestrict.obj (locallyConstantModuleCatSheaf X k M)).obj.obj V ≃ₗ[k]
      (locallyConstantModuleCatSheaf (TopCat.of U) k M).presheaf.obj V :=
  (locallyConstantModuleCatSheafObjEquiv X k M
      (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V.unop))).symm ≪≫ₗ
    LocallyConstant.congrLeftₗ k (IsEmbedding.subtypeVal.homeomorphImage (V.unop : Set U)).symm ≪≫ₗ
    locallyConstantModuleCatSheafObjEquiv (TopCat.of U) k M V

private theorem restrictObjEquiv_apply (V : (Opens U)ᵒᵖ)
    (t : (U.sheafRestrict.obj (locallyConstantModuleCatSheaf X k M)).obj.obj V) :
    restrictObjEquiv V t = locallyConstantModuleCatSheafObjEquiv (TopCat.of U) k M V
      (((locallyConstantModuleCatSheafObjEquiv X k M
        (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V.unop))).symm t).comap
          (IsEmbedding.subtypeVal.homeomorphImage (V.unop : Set U)).toContinuousMap) :=
  (rfl)

private theorem restrictObjEquiv_symm_apply (V : (Opens U)ᵒᵖ)
    (t : (locallyConstantModuleCatSheaf (TopCat.of U) k M).presheaf.obj V) :
    (restrictObjEquiv V).symm t =
      locallyConstantModuleCatSheafObjEquiv X k M
          (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V.unop))
        (((locallyConstantModuleCatSheafObjEquiv (TopCat.of U) k M V).symm t).comap
          (IsEmbedding.subtypeVal.homeomorphImage (V.unop : Set U)).symm.toContinuousMap) :=
  (rfl)

private theorem restrictObjEquiv_naturality {V W : (Opens U)ᵒᵖ} (i : V ⟶ W)
    (t : (U.sheafRestrict.obj (locallyConstantModuleCatSheaf X k M)).obj.obj V) :
    restrictObjEquiv W ((U.sheafRestrict.obj (locallyConstantModuleCatSheaf X k M)).obj.map i t) =
      (locallyConstantModuleCatSheaf (TopCat.of U) k M).presheaf.map i (restrictObjEquiv V t) := by
  -- read the restriction map of `U.sheafRestrict.obj _` as one of the sheaf on `X`, through the
  -- `eqToHom`s of `Opens.sheafRestrict_obj_obj_obj'`, which act on sections as identities
  rw [restrictObjEquiv_apply, restrictObjEquiv_apply, locallyConstantModuleCatSheaf_map_objEquiv,
    ← U.eqToHom_sheafRestrict_obj_obj_obj'_apply _ W.unop
      ((U.sheafRestrict.obj (locallyConstantModuleCatSheaf X k M)).obj.map i t),
    ← i.op_unop, Opens.eqToHom_sheafRestrict_obj_obj_obj'_sheafRestrict_obj_obj_map_apply,
    locallyConstantModuleCatSheafObjEquiv_symm_map, Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply]
  exact congrArg _ (LocallyConstant.ext fun _ ↦ rfl)

variable (X k M U) in
/-- The restriction to an open `U ⊆ X` of the sheaf of `k`-modules of locally constant `M`-valued
functions on `X` is the sheaf of locally constant `M`-valued functions on `U`. Its component on an
open `V ⊆ U` sends a locally constant function on the image of `V` in `X` to its composition with
the homeomorphism from `V` onto that image. -/
def locallyConstantModuleCatSheafRestrictIso :
    U.sheafRestrict.obj (locallyConstantModuleCatSheaf X k M) ≅
      locallyConstantModuleCatSheaf (TopCat.of U) k M :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <|
    NatIso.ofComponents (fun V ↦ (restrictObjEquiv V).toModuleIso) fun i ↦ by
      ext t
      -- both sides apply a component after or before a map, by composition in `ModuleCat`
      exact restrictObjEquiv_naturality i t

private theorem restrictIso_hom_hom_app (V : (Opens U)ᵒᵖ)
    (t : (U.sheafRestrict.obj (locallyConstantModuleCatSheaf X k M)).obj.obj V) :
    (locallyConstantModuleCatSheafRestrictIso X k M U).hom.hom.app V t = restrictObjEquiv V t :=
  (rfl)

private theorem restrictIso_inv_hom_app (V : (Opens U)ᵒᵖ)
    (t : (locallyConstantModuleCatSheaf (TopCat.of U) k M).presheaf.obj V) :
    (locallyConstantModuleCatSheafRestrictIso X k M U).inv.hom.app V t =
      (restrictObjEquiv V).symm t :=
  (rfl)

/-- On an open `V ⊆ U`, the isomorphism `locallyConstantModuleCatSheafRestrictIso` sends the
section of a locally constant function `f` on the image of `V` in `X` to the section of `f`
composed with the homeomorphism from `V` onto its image. -/
theorem locallyConstantModuleCatSheafRestrictIso_hom_hom_app_objEquiv (V : (Opens U)ᵒᵖ)
    (f : LocallyConstant (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V.unop) M) :
    (locallyConstantModuleCatSheafRestrictIso X k M U).hom.hom.app V
        (locallyConstantModuleCatSheafObjEquiv X k M
          (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V.unop)) f) =
      locallyConstantModuleCatSheafObjEquiv (TopCat.of U) k M V
        (f.comap (IsEmbedding.subtypeVal.homeomorphImage (V.unop : Set U)).toContinuousMap) :=
  (restrictIso_hom_hom_app V _).trans <| (restrictObjEquiv_apply V _).trans <|
    congrArg (fun g ↦ locallyConstantModuleCatSheafObjEquiv (TopCat.of U) k M V
      (LocallyConstant.comap
        (IsEmbedding.subtypeVal.homeomorphImage (V.unop : Set U)).toContinuousMap g))
      (LinearEquiv.symm_apply_apply _ f)

/-- The function of the image of a section `t` over the image of `V` in `X` under
`locallyConstantModuleCatSheafRestrictIso` is the function of `t` composed with the homeomorphism
from `V` onto its image. -/
theorem locallyConstantModuleCatSheafObjEquiv_symm_restrictIso_hom_hom_app (V : (Opens U)ᵒᵖ)
    (t : (U.sheafRestrict.obj (locallyConstantModuleCatSheaf X k M)).obj.obj V) :
    (locallyConstantModuleCatSheafObjEquiv (TopCat.of U) k M V).symm
        ((locallyConstantModuleCatSheafRestrictIso X k M U).hom.hom.app V t) =
      ((locallyConstantModuleCatSheafObjEquiv X k M
          (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V.unop))).symm t).comap
        (IsEmbedding.subtypeVal.homeomorphImage (V.unop : Set U)).toContinuousMap :=
  (congrArg _ ((restrictIso_hom_hom_app V t).trans (restrictObjEquiv_apply V t))).trans
    (LinearEquiv.symm_apply_apply _ _)

/-- On an open `V ⊆ U`, the inverse of `locallyConstantModuleCatSheafRestrictIso` sends the
section of a locally constant function `g` on `V` to the section of `g` composed with the inverse
of the homeomorphism from `V` onto its image in `X`. -/
theorem locallyConstantModuleCatSheafRestrictIso_inv_hom_app_objEquiv (V : (Opens U)ᵒᵖ)
    (g : LocallyConstant V.unop M) :
    (locallyConstantModuleCatSheafRestrictIso X k M U).inv.hom.app V
        (locallyConstantModuleCatSheafObjEquiv (TopCat.of U) k M V g) =
      locallyConstantModuleCatSheafObjEquiv X k M
          (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V.unop))
        (g.comap (IsEmbedding.subtypeVal.homeomorphImage (V.unop : Set U)).symm.toContinuousMap) :=
  (restrictIso_inv_hom_app V _).trans <| (restrictObjEquiv_symm_apply V _).trans <|
    congrArg (fun g ↦ locallyConstantModuleCatSheafObjEquiv X k M
      (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V.unop)) (LocallyConstant.comap
        (IsEmbedding.subtypeVal.homeomorphImage (V.unop : Set U)).symm.toContinuousMap g))
      (LinearEquiv.symm_apply_apply _ g)

/-- The function of the image of a section `t` over `V` under the inverse of
`locallyConstantModuleCatSheafRestrictIso` is the function of `t` composed with the inverse of the
homeomorphism from `V` onto its image in `X`. -/
theorem locallyConstantModuleCatSheafObjEquiv_symm_restrictIso_inv_hom_app (V : (Opens U)ᵒᵖ)
    (t : (locallyConstantModuleCatSheaf (TopCat.of U) k M).presheaf.obj V) :
    (locallyConstantModuleCatSheafObjEquiv X k M
          (op (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V.unop))).symm
        ((locallyConstantModuleCatSheafRestrictIso X k M U).inv.hom.app V t) =
      ((locallyConstantModuleCatSheafObjEquiv (TopCat.of U) k M V).symm t).comap
        (IsEmbedding.subtypeVal.homeomorphImage (V.unop : Set U)).symm.toContinuousMap :=
  (congrArg _ ((restrictIso_inv_hom_app V t).trans (restrictObjEquiv_symm_apply V t))).trans
    (LinearEquiv.symm_apply_apply _ _)

end TopCat

end
