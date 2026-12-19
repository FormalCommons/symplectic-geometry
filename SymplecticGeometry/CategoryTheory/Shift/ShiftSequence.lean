/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftSequence

/-!
# A shift sequence at a shift by zero

For a functor `F : C ⥤ A` with a shift sequence, the identification `X ≅ X⟦a⟧` for `a = 0`
(`CategoryTheory.shiftFunctorZero'`), mapped by `F.shift i`, and the isomorphism
`F.shift i (X⟦a⟧) ≅ F.shift i X` of the shift sequence cancel
(`CategoryTheory.Functor.shift_map_shiftFunctorZero'_inv_app_comp_shiftIso_hom_app`). Mathlib's
`CategoryTheory.Functor.shiftIso_zero_hom_app` is the case where `a` is the literal `0`.
-/

public section

namespace CategoryTheory.Functor

variable {C A : Type*} [Category* C] [Category* A] (F : C ⥤ A) {M : Type*} [AddMonoid M]
  [HasShift C M] [F.ShiftSequence M]

/-- For `a = 0`, the map by `F.shift i` of the identification `X ≅ X⟦a⟧`, followed by the
isomorphism `F.shift i (X⟦a⟧) ≅ F.shift i X` of the shift sequence, is the identity. -/
@[reassoc]
lemma shift_map_shiftFunctorZero'_inv_app_comp_shiftIso_hom_app (a : M) (ha : a = 0) (i : M)
    (hi : a + i = i) (X : C) :
    (F.shift i).map ((shiftFunctorZero' C a ha).inv.app X) ≫ (F.shiftIso a i i hi).hom.app X =
      𝟙 _ := by
  subst ha
  rw [shiftIso_zero_hom_app, shiftFunctorZero'_eq_shiftFunctorZero, ← Functor.map_comp,
    Iso.inv_hom_id_app, Functor.map_id]

end CategoryTheory.Functor
