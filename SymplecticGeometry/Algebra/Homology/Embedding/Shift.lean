/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import TauCeti.Algebra.Homology.Embedding.Restriction.Shift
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
`CochainComplex.restrictionAddIsoShift`. The file also gives the inverse of Tau Ceti's
comparison in each degree, `CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift_inv_app_f`, the
counterpart of its `extendFunctorEmbeddingUpIntLEIsoShift_hom_app_f`.

Read in chain degrees and followed by
`CochainComplex.shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso`, Tau Ceti's comparison is
the constant sign `(-1)^(n * N')` times the identification of both restrictions with the chain
complex itself
(`CochainComplex.restrictionMap_extendFunctorEmbeddingUpIntLEIsoShift_hom_app_comp`).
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
      (fun i ↦ (n * i).negOnePow •
        ((K⟦-n⟧).restrictionXIso (embeddingUpIntLE N') (embeddingUpIntLE_f N' i) ≪≫
          K.shiftFunctorObjXIso (-n) _ (N - i) (by omega) ≪≫
          (K.restrictionXIso (embeddingUpIntLE N) (embeddingUpIntLE_f N i)).symm))
      (fun i j hij ↦ by
        obtain rfl : i = j + 1 := hij.symm
        simp only [Functor.comp_obj, Embedding.restrictionFunctor_obj,
          HomologicalComplex.restriction_d_eq _ _ (embeddingUpIntLE_f N' (j + 1))
            (embeddingUpIntLE_f N' j),
          HomologicalComplex.restriction_d_eq _ _ (embeddingUpIntLE_f N (j + 1))
            (embeddingUpIntLE_f N j),
          shiftFunctor_obj_d', shiftFunctorObjXIso, Iso.trans_hom, Iso.symm_hom,
          Preadditive.smul_iso_hom, Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
          ← Int.negOnePow_add, Category.assoc, Iso.inv_hom_id_assoc,
          HomologicalComplex.XIsoOfEq_hom_comp_d_assoc,
          HomologicalComplex.d_comp_XIsoOfEq_hom_assoc]
        congr 1
        exact (Int.negOnePow_eq_iff _ _).2 ⟨n, by push_cast; ring_nf⟩))
    (fun f ↦ by
      ext i
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.comp_map,
        Embedding.restrictionFunctor_map, Embedding.restrictionFunctor_map,
        HomologicalComplex.restrictionMap_f' _ _ (embeddingUpIntLE_f N' i),
        HomologicalComplex.restrictionMap_f' _ _ (embeddingUpIntLE_f N i)]
      simp [shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_hom_naturality_assoc])

/-- In chain degree `i`, the comparison of the restrictions of `K⟦-n⟧` and of `K` is `(-1)^(n * i)`
times the identification of the term of `K⟦-n⟧` in degree `N' - i` with the term of `K` in degree
`N - i`. -/
@[simp]
theorem shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso_hom_app_f (h : N + n = N')
    (K : CochainComplex C ℤ) (i : ℕ) :
    ((shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso C n h).hom.app K).f i =
      (n * i).negOnePow •
        ((K⟦-n⟧).restrictionXIso (embeddingUpIntLE N') (embeddingUpIntLE_f N' i)).hom ≫
          (K.shiftFunctorObjXIso (-n) _ (N - i) (by omega)).hom ≫
          (K.restrictionXIso (embeddingUpIntLE N) (embeddingUpIntLE_f N i)).inv := by
  simp [shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso]

/-- In chain degree `i`, the inverse comparison is `(-1)^(n * i)` times the inverse
identification. -/
@[simp]
theorem shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso_inv_app_f (h : N + n = N')
    (K : CochainComplex C ℤ) (i : ℕ) :
    ((shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso C n h).inv.app K).f i =
      (n * i).negOnePow •
        (K.restrictionXIso (embeddingUpIntLE N) (embeddingUpIntLE_f N i)).hom ≫
          (K.shiftFunctorObjXIso (-n) _ (N - i) (by omega)).inv ≫
          ((K⟦-n⟧).restrictionXIso (embeddingUpIntLE N') (embeddingUpIntLE_f N' i)).inv := by
  simp [shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso, Preadditive.smul_iso_inv]

section Extend

variable [Limits.HasZeroObject C] {n₀ n₀' : ℤ} (k : ℤ)

/-- In the degree `q = n₀' - i`, the inverse of Tau Ceti's comparison
`CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift` of the reading of `K` in the degrees
`n₀' - •` with the shifted reading in the degrees `n₀ - •` is `(-1)^(q * k)` times the composite of
the identifications of both terms with `K_i`. -/
theorem extendFunctorEmbeddingUpIntLEIsoShift_inv_app_f (h : n₀' + k = n₀)
    (K : ChainComplex C ℕ) {i : ℕ} {q : ℤ} (hq : (embeddingUpIntLE n₀').f i = q)
    (hq' : (embeddingUpIntLE n₀).f i = q + k) :
    ((extendFunctorEmbeddingUpIntLEIsoShift C k h).inv.app K).f q =
      (q * k).negOnePow •
        (shiftFunctorObjXIso (K.extend (embeddingUpIntLE n₀)) k q _ rfl).hom ≫
          (K.extendXIso _ hq').hom ≫ (K.extendXIso _ hq).inv := by
  rw [← Iso.app_inv, ← HomologicalComplex.Hom.isoApp_inv]
  refine Iso.inv_ext ?_
  rw [HomologicalComplex.Hom.isoApp_hom, Iso.app_hom,
    extendFunctorEmbeddingUpIntLEIsoShift_hom_app_f _ _ _ _ hq hq']
  simp [shiftFunctorObjXIso, smul_smul]

/-- **The two comparisons with the shift, in chain degrees.** For `N + n = N'` and a chain complex
`K` indexed by `ℕ`, reading in the chain degrees `N' - •` Tau Ceti's comparison
`extendFunctorEmbeddingUpIntLEIsoShift` of the extension of `K` along `embeddingUpIntLE N'` with
the shift by `-n` of its extension along `embeddingUpIntLE N`, followed by
`shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso`, is `(-1)^(n * N')` times the
identification of both restrictions with `K` itself. In chain degree `j` the first carries the
sign `(-1)^(n * (N' - j))` and the second `(-1)^(n * j)`. -/
theorem restrictionMap_extendFunctorEmbeddingUpIntLEIsoShift_hom_app_comp (h : N + n = N')
    (K : ChainComplex C ℕ) :
    HomologicalComplex.restrictionMap
        ((extendFunctorEmbeddingUpIntLEIsoShift C (-n) (n' := N') (n := N) (by omega)).hom.app K)
        (embeddingUpIntLE N') ≫
      (shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso C n h).hom.app
        (K.extend (embeddingUpIntLE N)) =
    (n * N').negOnePow •
      ((Embedding.extendFunctorCompRestrictionFunctorIso C (embeddingUpIntLE N')).hom.app K ≫
        (Embedding.extendFunctorCompRestrictionFunctorIso C (embeddingUpIntLE N)).inv.app K) := by
  ext j
  rw [HomologicalComplex.comp_f, HomologicalComplex.restrictionMap_f' _ _ (embeddingUpIntLE_f N' j),
    extendFunctorEmbeddingUpIntLEIsoShift_hom_app_f C (-n) _ K (embeddingUpIntLE_f N' j)
      (by rw [embeddingUpIntLE_f]; omega),
    shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso_hom_app_f]
  simp only [Embedding.extendFunctorCompRestrictionFunctorIso_hom_app_f,
    Embedding.extendFunctorCompRestrictionFunctorIso_inv_app_f, HomologicalComplex.comp_f,
    HomologicalComplex.units_smul_f_apply, shiftFunctorObjXIso, smul_smul, ← Int.negOnePow_add,
    Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc]
  congr 1
  · exact (Int.negOnePow_eq_iff _ _).2 ⟨n * j - n * N', by ring⟩
  · -- All the identifications are `eqToHom`s between terms of the extensions of `K`, some of
    -- them typed through the unfolded terms, so they are composed by `key` rather than by `simp`.
    have key : ∀ {X₀ X₁ X₂ X₃ X₄ Y₁ : C} (a₁ : X₀ = X₁) (a₂ : X₁ = X₂) (a₃ : X₂ = X₃)
        (a₄ : X₃ = X₄) (b₁ : X₀ = Y₁) (b₂ : Y₁ = X₄),
        eqToHom a₁ ≫ eqToHom a₂ ≫ eqToHom a₃ ≫ eqToHom a₄ = eqToHom b₁ ≫ eqToHom b₂ := by
      intros; subst_vars; simp
    simp only [HomologicalComplex.restrictionXIso, HomologicalComplex.extendXIso,
      HomologicalComplex.extend.XIso, HomologicalComplex.XIsoOfEq, eqToIso.hom, eqToIso.inv,
      eqToHom_trans]
    exact key _ _ _ _ _ _

end Extend

end CochainComplex
