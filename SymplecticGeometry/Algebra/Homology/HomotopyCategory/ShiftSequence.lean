/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.Shift.ShiftMap

/-!
# Cohomology of shifted complexes

For a cochain complex `K` indexed by `ℤ`, the identification `K ≅ K⟦a⟧` for `a = 0`
(`CochainComplex.shiftFunctorZero'`) and the identification `H^i(K⟦a⟧) ≅ H^i(K)` of the shift
sequence of the cohomology functors cancel on cohomology
(`CochainComplex.homologyMap_shiftFunctorZero'_inv_app_comp_shiftIso_hom_app`). This is
deduced from Tau Ceti's `CategoryTheory.Functor.shiftMap_eq_map_comp_shiftFunctorZero'` for the
cohomology functors, with the identification `CochainComplex.shiftFunctorZero'` of cochain
complexes in place of the general `CategoryTheory.shiftFunctorZero'`.

A functor `F` that preserves homology commutes with the identifications `H^a(K⟦n⟧) ≅ H^a'(K)`,
through Tau Ceti's comparison `CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`
and the commutation of `F` with the shift
(`CochainComplex.map_shiftIso_hom_app_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app`).
It is Mathlib's `ShortComplex.mapHomologyIso_inv_naturality` for the maps of short complexes
`CochainComplex.shiftShortComplexFunctorIso` that define these identifications.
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
  rw [Functor.shiftMap, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id] at h
  -- `homologyMap f i` is `((homologyFunctor C _ 0).shift i).map f`
  -- (`CochainComplex.homologyFunctor_shift`)
  exact h

variable {D : Type*} [Category* D] [Preadditive D] [CategoryWithHomology D] (F : C ⥤ D)
  [F.Additive] [F.PreservesHomology]

/-- A functor `F` that preserves homology commutes with the identification
`H^a(K⟦n⟧) ≅ H^a'(K)`, `n + a = a'`, of the shift sequence of the cohomology functors: through the
comparisons `F.mapHomologicalComplexCompHomologyFunctorIso` of `F` applied to cohomology with the
cohomology of `F` applied termwise, `F` of the identification for `K` is the map induced by the
commutation `(F K)⟦n⟧ ≅ F (K⟦n⟧)` of `F` with the shift, followed by the identification for
`F K`. -/
@[reassoc]
lemma map_shiftIso_hom_app_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app
    (n a a' : ℤ) (ha' : n + a = a') :
    F.map (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n a a'
        ha').hom.app K) ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℤ) a').inv.app K =
      (F.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℤ) a).inv.app (K⟦n⟧) ≫
        HomologicalComplex.homologyMap
          (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app K) a ≫
        ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shiftIso n a a'
          ha').hom.app ((F.mapHomologicalComplex _).obj K) := by
  simp only [Functor.shiftIso, Functor.ShiftSequence.shiftIso, ShiftSequence.shiftIso_hom_app,
    Functor.mapHomologicalComplexCompHomologyFunctorIso_inv_app]
  rw [ShortComplex.mapHomologyIso_inv_naturality]
  congr 1
  rw [HomologicalComplex.homologyMap, ← ShortComplex.homologyMap_comp]
  congr 1
  -- every component of both maps of short complexes is `F` of an identification `K.XIsoOfEq`
  have hX : ∀ (i j : ℤ) (h : i = j),
      F.map (K.XIsoOfEq h).hom = (((F.mapHomologicalComplex _).obj K).XIsoOfEq h).hom := by
    rintro i _ rfl
    simp
  ext <;> simp [Functor.mapHomologicalComplex_commShiftIso_hom_app_f, hX]

end CochainComplex
