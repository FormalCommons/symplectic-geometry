/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors

/-!
# Sections of the pushforward of a sheaf

For a continuous map `f : X ⟶ Y` and a sheaf `F` on `X`, the sections of the pushforward `f_* F`
over an open set `U` of `Y` are, by definition, the sections of `F` over `f⁻¹ U`. This file names
that identification, so that statements which mix the two objects typecheck without unfolding
`TopCat.Sheaf.pushforward`.

## Main declarations

* `TopCat.Sheaf.pushforwardObjObjIso`: the identification of the sections of `f_* F` over `U` with
  those of `F` over `f⁻¹ U`, whose two components are identities
  (`TopCat.Sheaf.pushforwardObjObjIso_hom_def`, `TopCat.Sheaf.pushforwardObjObjIso_inv_def`), and
  its naturality in `U` (`TopCat.Sheaf.pushforwardObjObjIso_hom_naturality`).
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

/-- The identification of the sections of `f_* F` over `U` with those of `F` over `f⁻¹ U` is
natural: it takes the restriction maps of `f_* F` to those of `F`. -/
@[reassoc]
theorem pushforwardObjObjIso_hom_naturality (f : X ⟶ Y) (F : X.Sheaf C) {U V : Opens Y}
    (i : op U ⟶ op V) :
    ((pushforward C f).obj F).obj.map i ≫ (pushforwardObjObjIso f F V).hom =
      (pushforwardObjObjIso f F U).hom ≫ F.obj.map ((Opens.map f).op.map i) := by
  simp [pushforwardObjObjIso_hom_def]

end Pushforward

end TopCat.Sheaf

end
