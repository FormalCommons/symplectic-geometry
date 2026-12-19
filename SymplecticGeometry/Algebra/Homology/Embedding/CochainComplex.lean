/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import TauCeti.Algebra.Homology.Embedding.CochainComplex

/-!
# Canonical truncations of cochain complexes bounded above in cohomology

The canonical truncation `K.truncGE a` of a cochain complex `K` indexed by `ℤ` has the cohomology
of `K` in degrees `≥ a` and none below. So if the cohomology of `K` vanishes above `b`, so does
that of `K.truncGE a` (`CochainComplex.isLE_truncGE`). This is the counterpart, for cohomology,
of Tau Ceti's `CochainComplex.isStrictlyLE_truncGE`, which is about the terms of the complex.

The double truncation `(K.truncGE n).truncLE n` is concentrated in degree `n`, where its term is
the cohomology `H^n(K)` (`CochainComplex.truncLETruncGEXIsoHomology`), naturally in `K`. This
composes Tau Ceti's `CochainComplex.truncLEXIsoHomology`, for the complex `K.truncGE n`, with the
isomorphism that `K ⟶ K.truncGE n` induces on cohomology in degree `n`.

For a complex `K` strictly bounded below by `n`, Tau Ceti's
`CochainComplex.truncLEXIsoHomology` identifies the degree `n` term of `K.truncLE n` with
`H^n(K)`; followed by the inclusion of the truncation, its inverse is the inclusion of `H^n(K)`,
the cycles in degree `n`, into `K.X n` (`CochainComplex.truncLEXIsoHomology_inv_comp_ιTruncLE_f`).

For a functor `F : J ⥤ A ⥤ CochainComplex C ℤ`, the instance
`CochainComplex.isStrictlyLE_comp_evaluation_obj_obj` passes a bound `≤ N` on the terms of
`(F.obj j).obj a` to `(F ⋙ (evaluation A _).obj a).obj j`, so that instance search finds it after
evaluation.
-/

public section

open CategoryTheory Limits

namespace CochainComplex

/-- The values of a functor `F : J ⥤ A ⥤ CochainComplex C ℤ` followed by evaluation at `a` are
strictly supported in degrees `≤ N` when the values `(F.obj j).obj a` are. -/
instance isStrictlyLE_comp_evaluation_obj_obj {C : Type*} [Category* C] [HasZeroMorphisms C]
    {J A : Type*} [Category* J] [Category* A] (F : J ⥤ A ⥤ CochainComplex C ℤ) (a : A) (j : J)
    (N : ℤ) [((F.obj j).obj a).IsStrictlyLE N] :
    ((F ⋙ (evaluation A _).obj a).obj j).IsStrictlyLE N :=
  inferInstanceAs (((F.obj j).obj a).IsStrictlyLE N)

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The canonical truncation `K.truncGE a` of a complex whose cohomology vanishes above `b` has no
cohomology above `b` either. -/
instance isLE_truncGE (K : CochainComplex C ℤ) [∀ i, K.HasHomology i] (a b : ℤ) [K.IsLE b] :
    (K.truncGE a).IsLE b := by
  rw [isLE_iff]
  intro i hi
  rcases le_or_gt a i with h | h
  · have := K.quasiIsoAt_πTruncGE a i h
    exact (exactAt_iff_of_quasiIsoAt (K.πTruncGE a) i).1
      (K.exactAt_of_isLE b i hi)
  · exact (K.truncGE a).exactAt_of_isGE a i h

/-- For a complex strictly bounded below by `n`, the inverse of
`CochainComplex.truncLEXIsoHomology` followed by the inclusion of the truncation in degree `n`
is the inclusion of `H^n(K)`, the cycles in degree `n`, into `K.X n`. -/
@[reassoc]
lemma truncLEXIsoHomology_inv_comp_ιTruncLE_f (K : CochainComplex C ℤ) [∀ i, K.HasHomology i]
    (n : ℤ) [K.IsStrictlyGE n] (i : ℤ) (hi : i + 1 = n) :
    (K.truncLEXIsoHomology n).inv ≫ (K.ιTruncLE n).f n =
      (K.isoHomologyπ i n (by simp; omega)
        ((K.isZero_of_isStrictlyGE n i (by omega)).eq_of_src _ _)).inv ≫ K.iCycles n := by
  rw [Iso.inv_comp_eq, ← cancel_epi ((K.truncLE n).iCycles n),
    iCycles_truncLEXIsoHomology_hom_assoc,
    HomologicalComplex.homologyπ_naturality_assoc, HomologicalComplex.isoHomologyπ_hom_inv_id_assoc,
    HomologicalComplex.cyclesMap_i]

section Abelian

variable {C : Type*} [Category* C] [Abelian C]

/-- The term in degree `n` of the double truncation `(K.truncGE n).truncLE n` is the cohomology
`H^n(K)`. -/
noncomputable def truncLETruncGEXIsoHomology (K : CochainComplex C ℤ) (n : ℤ) :
    ((K.truncGE n).truncLE n).X n ≅ K.homology n :=
  have := K.quasiIsoAt_πTruncGE n n le_rfl
  (K.truncGE n).truncLEXIsoHomology n ≪≫
    (asIso (HomologicalComplex.homologyMap (K.πTruncGE n) n)).symm

/-- The isomorphism `CochainComplex.truncLETruncGEXIsoHomology` is natural. -/
@[reassoc]
lemma truncLETruncGEXIsoHomology_hom_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    (HomologicalComplex.truncLEMap (HomologicalComplex.truncGEMap φ _) _).f n ≫
        (L.truncLETruncGEXIsoHomology n).hom =
      (K.truncLETruncGEXIsoHomology n).hom ≫ HomologicalComplex.homologyMap φ n := by
  have := K.quasiIsoAt_πTruncGE n n le_rfl
  have := L.quasiIsoAt_πTruncGE n n le_rfl
  simp only [truncLETruncGEXIsoHomology, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    truncLEXIsoHomology_hom_naturality_assoc, Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  exact congrArg (HomologicalComplex.homologyMap · n) (HomologicalComplex.πTruncGE_naturality φ _)

end Abelian

end CochainComplex

end
