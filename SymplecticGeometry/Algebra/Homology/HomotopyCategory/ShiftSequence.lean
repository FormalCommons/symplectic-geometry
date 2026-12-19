/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import SymplecticGeometry.CategoryTheory.Shift.ShiftSequence

/-!
# Cohomology of a complex shifted by zero

For a cochain complex `K` indexed by `ℤ`, the identification `K ≅ K⟦a⟧` for `a = 0`
(`CochainComplex.shiftFunctorZero'`) and the identification `H^i(K⟦a⟧) ≅ H^i(K)` of the shift
sequence of the cohomology functors cancel on cohomology
(`CochainComplex.homologyMap_shiftFunctorZero'_inv_app_comp_shiftIso_hom_app`). This is
`CategoryTheory.Functor.shift_map_shiftFunctorZero'_inv_app_comp_shiftIso_hom_app` for the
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
  -- `homologyMap f i` is `((homologyFunctor C _ 0).shift i).map f`
  -- (`CochainComplex.homologyFunctor_shift`)
  exact Functor.shift_map_shiftFunctorZero'_inv_app_comp_shiftIso_hom_app
    (HomologicalComplex.homologyFunctor C _ 0) 0 rfl i hi K

end CochainComplex
