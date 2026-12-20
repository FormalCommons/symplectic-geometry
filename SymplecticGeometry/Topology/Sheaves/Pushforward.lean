/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Sites.Equivalence
import TauCeti.Topology.Sheaves.Homeomorph

/-!
# Sections of the pushforward of a sheaf

For a continuous map `f : X ⟶ Y` and a sheaf `F` on `X`, the sections of the pushforward `f_* F`
over an open set `U` of `Y` are, by definition, the sections of `F` over `f⁻¹ U`. This file names
that identification, and that of the underlying presheaves, so that statements which mix the two
objects typecheck without unfolding `TopCat.Sheaf.pushforward`.

## Main declarations

* `TopCat.Sheaf.pushforwardObjObjIso`: the identification of the sections of `f_* F` over `U` with
  those of `F` over `f⁻¹ U`, whose two components are identities
  (`TopCat.Sheaf.pushforwardObjObjIso_hom_def`, `TopCat.Sheaf.pushforwardObjObjIso_inv_def`), and
  its naturality in `U` (`TopCat.Sheaf.pushforwardObjObjIso_hom_naturality`) and in the sheaf
  (`TopCat.Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom`).
* `TopCat.Sheaf.pushforwardObjIso`: the identification of the underlying presheaf of `f_* F` with
  the pushforward of the underlying presheaf of `F`.
* `TopCat.Sheaf.fullyFaithfulPushforwardOfIso`: the pushforward of sheaves along an isomorphism of
  spaces is fully faithful. It is the functor of Mathlib's equivalence of sheaf categories
  `CategoryTheory.Equivalence.sheafCongr` for the equivalence of the categories of open subsets
  given by the homeomorphism, which Tau Ceti's instance `Homeomorph.opensCongr_isDenseSubsite`
  makes available.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace TopCat.Sheaf

section Pushforward

variable {C : Type*} [Category* C] {X Y : TopCat.{u}}

/-- The sections of the pushforward `f_* F` of a sheaf over `U` are the sections of `F` over
`f⁻¹ U`. The two objects are equal by definition; the isomorphism names the identification, so
that statements that mix them typecheck without unfolding `TopCat.Sheaf.pushforward`. -/
def pushforwardObjObjIso (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    ((pushforward C f).obj F).obj.obj (op U) ≅ F.obj.obj (op ((Opens.map f).obj U)) :=
  Iso.refl _

/-- The identification `pushforwardObjObjIso` is the identity of the sections of `F` over
`f⁻¹ U`. -/
theorem pushforwardObjObjIso_hom_def (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjObjIso f F U).hom = 𝟙 (F.obj.obj (op ((Opens.map f).obj U))) := (rfl)

/-- The inverse of the identification `pushforwardObjObjIso` is the identity of the sections of
`F` over `f⁻¹ U`. -/
theorem pushforwardObjObjIso_inv_def (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjObjIso f F U).inv = 𝟙 (F.obj.obj (op ((Opens.map f).obj U))) := (rfl)

/-- The underlying presheaf of the pushforward `f_* F` of a sheaf is the pushforward of the
underlying presheaf of `F`. The two are equal by definition; the isomorphism names the
identification, so that a morphism into the sheaf `f_* F` can be composed into a morphism of
presheaves into `f_* F.obj` without unfolding `TopCat.Sheaf.pushforward`. -/
def pushforwardObjIso (f : X ⟶ Y) (F : X.Sheaf C) :
    ((pushforward C f).obj F).obj ≅ (Presheaf.pushforward C f).obj F.obj :=
  Iso.refl _

/-- On sections over `U`, the identification `TopCat.Sheaf.pushforwardObjIso` is
`TopCat.Sheaf.pushforwardObjObjIso`. -/
theorem pushforwardObjIso_hom_app (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjIso f F).hom.app (op U) = (pushforwardObjObjIso f F U).hom :=
  (rfl)

/-- The identification of the sections of `f_* F` over `U` with those of `F` over `f⁻¹ U` is
natural: it takes the restriction maps of `f_* F` to those of `F`. -/
@[reassoc]
theorem pushforwardObjObjIso_hom_naturality (f : X ⟶ Y) (F : X.Sheaf C) {U V : Opens Y}
    (i : op U ⟶ op V) :
    ((pushforward C f).obj F).obj.map i ≫ (pushforwardObjObjIso f F V).hom =
      (pushforwardObjObjIso f F U).hom ≫ F.obj.map ((Opens.map f).op.map i) := by
  simp [pushforwardObjObjIso_hom_def]

/-- The identification `TopCat.Sheaf.pushforwardObjObjIso` is natural in the sheaf: it takes the
component over `U` of the pushforward of a morphism `α` to the component of `α` over `f⁻¹ U`. -/
@[reassoc]
theorem pushforward_map_hom_app_comp_pushforwardObjObjIso_hom (f : X ⟶ Y) {F F' : X.Sheaf C}
    (α : F ⟶ F') (U : Opens Y) :
    ((pushforward C f).map α).hom.app (op U) ≫ (pushforwardObjObjIso f F' U).hom =
      (pushforwardObjObjIso f F U).hom ≫ α.hom.app (op ((Opens.map f).obj U)) :=
  -- both sides are the component of `α` over `f⁻¹ U`, up to identities that hold only after
  -- unfolding the pushforward
  (Category.comp_id _).trans (Category.id_comp _).symm

end Pushforward

variable {X Y : TopCat.{u}}

/-- The pushforward of sheaves along an isomorphism `H : X ≅ Y` of topological spaces is fully
faithful. -/
noncomputable def fullyFaithfulPushforwardOfIso (H : X ≅ Y) (C : Type*) [Category* C] :
    (pushforward C H.hom).FullyFaithful :=
  -- the functor of `sheafCongr` for the homeomorphism is the pushforward, by definition
  ((homeoOfIso H).opensCongr.equivalence.sheafCongr (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) C).fullyFaithfulFunctor.ofIso (Iso.refl _)

end TopCat.Sheaf

end
