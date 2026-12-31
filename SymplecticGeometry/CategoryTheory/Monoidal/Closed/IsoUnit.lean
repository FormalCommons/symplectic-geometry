/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic

import SymplecticGeometry.CategoryTheory.Monoidal.Closed.InternalCurrying
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# The internal hom out of an object isomorphic to the unit

In a monoidal category `C`, the internal hom functor `ihom (𝟙_ C)` is isomorphic to the identity
functor by Mathlib's `CategoryTheory.MonoidalClosed.unitNatIso`. For an isomorphism
`e : X ≅ 𝟙_ C` with `X` closed, composing it with Tau Ceti's transport of internal homs along
`e.symm` (`CategoryTheory.Iso.ihomCongrLeft`) gives an isomorphism of functors `𝟭 C ≅ ihom X`,
whose component at `Y` is the curry of `e.hom ▷ Y ≫ λ_ Y`. In particular `ihom X` then preserves
epimorphisms. (It preserves monomorphisms for every closed `X`, being a right adjoint.)

## Main declarations

* `CategoryTheory.MonoidalClosed.unitNatIsoOfIsoUnit`: the isomorphism `𝟭 C ≅ ihom X` for
  `e : X ≅ 𝟙_ C`.
* `CategoryTheory.MonoidalClosed.unitNatIsoOfIsoUnit_hom_app`,
  `CategoryTheory.MonoidalClosed.unitNatIsoOfIsoUnit_inv_app`: the components of it and of its
  inverse.
* `CategoryTheory.MonoidalClosed.preservesEpimorphisms_ihom_of_iso_unit`: `ihom X` preserves
  epimorphisms.
-/

public section

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [Closed (𝟙_ C)] {X : C} [Closed X]

/-- For an isomorphism `e : X ≅ 𝟙_ C`, the isomorphism of functors `𝟭 C ≅ ihom X`:
`MonoidalClosed.unitNatIso : 𝟭 C ≅ ihom (𝟙_ C)` followed by precomposition with `e.hom`. -/
noncomputable def unitNatIsoOfIsoUnit (e : X ≅ 𝟙_ C) : 𝟭 C ≅ ihom X :=
  unitNatIso ≪≫ e.symm.ihomCongrLeft

lemma unitNatIsoOfIsoUnit_hom (e : X ≅ 𝟙_ C) :
    (unitNatIsoOfIsoUnit e).hom = unitNatIso.hom ≫ pre e.hom := by
  rw [unitNatIsoOfIsoUnit, Iso.trans_hom, Iso.ihomCongrLeft_hom, Iso.symm_inv]

lemma unitNatIsoOfIsoUnit_inv (e : X ≅ 𝟙_ C) :
    (unitNatIsoOfIsoUnit e).inv = pre e.inv ≫ unitNatIso.inv := by
  rw [unitNatIsoOfIsoUnit, Iso.trans_inv, Iso.ihomCongrLeft_inv, Iso.symm_hom]

/-- The component at `Y` of `unitNatIsoOfIsoUnit e : 𝟭 C ⟶ ihom X` is the curry of
`e.hom ▷ Y ≫ λ_ Y : X ⊗ Y ⟶ Y`. -/
@[simp]
lemma unitNatIsoOfIsoUnit_hom_app (e : X ≅ 𝟙_ C) (Y : C) :
    (unitNatIsoOfIsoUnit e).hom.app Y = curry (e.hom ▷ Y ≫ (λ_ Y).hom) := by
  simp only [unitNatIsoOfIsoUnit_hom, NatTrans.comp_app, unitNatIso_hom_app, curry_pre_app,
    Functor.id_obj]

/-- The component at `Y` of `(unitNatIsoOfIsoUnit e).inv : ihom X ⟶ 𝟭 C` is
`(λ_ _).inv ≫ e.inv ▷ _ ≫ (ihom.ev X).app Y`. -/
@[simp]
lemma unitNatIsoOfIsoUnit_inv_app (e : X ≅ 𝟙_ C) (Y : C) :
    (unitNatIsoOfIsoUnit e).inv.app Y =
      (λ_ ((ihom X).obj Y)).inv ≫ e.inv ▷ (ihom X).obj Y ≫ (ihom.ev X).app Y := by
  rw [unitNatIsoOfIsoUnit_inv, NatTrans.comp_app, unitNatIso_inv_app,
    leftUnitor_inv_naturality_assoc, id_tensor_pre_app_comp_ev]

/-- For `X ≅ 𝟙_ C`, the functor `ihom X` preserves epimorphisms, being isomorphic to the
identity. -/
theorem preservesEpimorphisms_ihom_of_iso_unit (e : X ≅ 𝟙_ C) : (ihom X).PreservesEpimorphisms :=
  Functor.PreservesEpimorphisms.of_iso (unitNatIsoOfIsoUnit e)

end CategoryTheory.MonoidalClosed

end
