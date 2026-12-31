/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Tactic.Ring

/-!
# Restricting a shifted cochain complex to chain degrees

A cochain complex `K` indexed by `ℤ` is read as a chain complex indexed by `ℕ` in the degrees
`N - •` by restricting it along `ComplexShape.embeddingUpIntLE N`. When `N + n = N'`, the shift
`K⟦-n⟧` read in the degrees `N' - •` has the same terms as `K` read in the degrees `N - •`, since
`N' - i - n = N - i`, but the shift multiplies the differential by `(-1)^n`. The two chain
complexes are therefore isomorphic through the sign `(-1)^(n * i)` in chain degree `i`, naturally
in `K`: `CochainComplex.shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso`.

This is the counterpart, for restriction, of Tau Ceti's
`CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift`, which compares the extensions of a chain
complex along `embeddingUpIntLE N'` and along `embeddingUpIntLE N` followed by a shift. The
signed components and the check of the differentials follow Tau Ceti's
`CochainComplex.restrictionAddIsoShift`.
-/

public section

open CategoryTheory ComplexShape

namespace CochainComplex

variable (C : Type*) [Category* C] [Preadditive C] {N N' : ℤ} (n : ℤ)

/-- **Reading a shifted cochain complex in chain degrees.** For `N + n = N'`, the restriction of
`K⟦-n⟧` along `ComplexShape.embeddingUpIntLE N'` is isomorphic to the restriction of `K` along
`ComplexShape.embeddingUpIntLE N`, naturally in `K`: in chain degree `i` both terms are
`K^(N - i)`, and the isomorphism is `(-1)^(n * i)` times the identification of the two. -/
noncomputable def shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso (h : N + n = N') :
    CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-n) ⋙
        (embeddingUpIntLE N').restrictionFunctor C ≅
      (embeddingUpIntLE N).restrictionFunctor C :=
  NatIso.ofComponents
    (fun K ↦ HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ (n * i).negOnePow • K.XIsoOfEq (show N' - (i : ℤ) + -n = N - i by omega))
      (fun i j hij ↦ by
        obtain rfl : i = j + 1 := hij.symm
        dsimp [HomologicalComplex.restriction]
        simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
          ← Int.negOnePow_add, HomologicalComplex.XIsoOfEq_hom_comp_d,
          HomologicalComplex.d_comp_XIsoOfEq_hom]
        congr 1
        exact (Int.negOnePow_eq_iff _ _).2 ⟨n, by ring⟩))
    (fun f ↦ by
      ext i
      dsimp [HomologicalComplex.restrictionMap]
      simp [HomologicalComplex.XIsoOfEq_hom_naturality])

/-- In chain degree `i`, the comparison of the restrictions of `K⟦-n⟧` and of `K` is `(-1)^(n * i)`
times the identification `K^(N' - i - n) = K^(N - i)`. -/
@[simp]
theorem shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso_hom_app_f (h : N + n = N')
    (K : CochainComplex C ℤ) (i : ℕ) :
    ((shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso C n h).hom.app K).f i =
      (n * i).negOnePow • (K.XIsoOfEq (show N' - (i : ℤ) + -n = N - i by omega)).hom :=
  (rfl)

end CochainComplex
