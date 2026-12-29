/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import TauCeti.CategoryTheory.Shift.ShiftMap

/-!
# Cohomology of a complex shifted by zero

For a cochain complex `K` indexed by `ℤ`, the identification `K ≅ K⟦a⟧` for `a = 0`
(`CochainComplex.shiftFunctorZero'`) and the identification `H^i(K⟦a⟧) ≅ H^i(K)` of the shift
sequence of the cohomology functors cancel on cohomology
(`CochainComplex.homologyMap_shiftFunctorZero'_inv_app_comp_shiftIso_hom_app`). This is
deduced from Tau Ceti's `CategoryTheory.Functor.shiftMap_eq_map_comp_shiftFunctorZero'` for the
cohomology functors, with the identification `CochainComplex.shiftFunctorZero'` of cochain
complexes in place of the general `CategoryTheory.shiftFunctorZero'`.
-/

public section

open CategoryTheory

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C]
  (K : CochainComplex C ℤ)

/-- The map induced on cohomology by the identification `K ≅ K⟦a⟧` for `a = 0`, followed by the
identification `H^i(K⟦a⟧) ≅ H^i(K)` of the shift sequence of the cohomology functors, is the
identity. -/
@[reassoc]
lemma homologyMap_shiftFunctorZero'_inv_app_comp_shiftIso_hom_app (a : ℤ) (ha : a = 0) (i : ℤ)
    (hi : a + i = i) :
    HomologicalComplex.homologyMap ((shiftFunctorZero' C a ha).inv.app K) i ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso a i i hi).hom.app
          K = 𝟙 _ := by
  subst ha
  rw [← shiftFunctorZero_eq, ← CategoryTheory.shiftFunctorZero'_eq_shiftFunctorZero]
  have h := Functor.shiftMap_eq_map_comp_shiftFunctorZero'
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0)
    ((CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) (0 : ℤ) rfl).inv.app K) rfl i
  rw [Iso.inv_hom_id_app] at h
  -- `homologyMap f i` is `((homologyFunctor C _ 0).shift i).map f`
  -- (`CochainComplex.homologyFunctor_shift`), and `Functor.shiftMap f i i _` is that map followed
  -- by the `shiftIso` of the shift sequence
  exact h.trans (CategoryTheory.Functor.map_id _ _)

end CochainComplex
