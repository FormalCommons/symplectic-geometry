/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered

/-!
# Injectivity of the maps into a filtered colimit of types

For a functor `F : J ⥤ Type*` on a filtered category `J`, Mathlib's
`CategoryTheory.Functor.ιColimitType_eq_iff_of_isFiltered'` says when two elements of `F.obj j`
have the same image in `F.ColimitType`: some map `j ⟶ k` identifies them. So when every map
`F.map f` is injective, each map `F.ιColimitType j` into the colimit type is injective.

## Main results

* `CategoryTheory.Functor.ιColimitType_injective_of_isFiltered`: in a filtered diagram of types
  whose maps are injective, the maps into the colimit type are injective.
-/

public section

namespace CategoryTheory.Functor

variable {J : Type*} [Category* J] [IsFiltered J] (F : J ⥤ Type*)

/-- In a filtered diagram of types whose maps are injective, the maps into the colimit of the
types are injective. -/
theorem ιColimitType_injective_of_isFiltered
    (hF : ∀ ⦃j k : J⦄ (f : j ⟶ k), Function.Injective (F.map f)) (j : J) :
    Function.Injective (F.ιColimitType j) := fun _ _ h => by
  obtain ⟨_, f, h⟩ := (F.ιColimitType_eq_iff_of_isFiltered' _ _).1 h
  exact hF f h

end CategoryTheory.Functor
