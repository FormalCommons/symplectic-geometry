/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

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

For a complex `K` strictly bounded below by `n`, the cycles in degree `n` are `H^n(K)`, and
`CochainComplex.homologyToX` is the resulting inclusion `H^n(K) ⟶ K.X n`. It is a mono, it
extends the inclusion of the cycles along `homologyπ`
(`CochainComplex.homologyπ_comp_homologyToX`), its composite with the differential is zero
(`CochainComplex.homologyToX_d`), and it is natural in `K`
(`CochainComplex.homologyMap_comp_homologyToX`), by Tau Ceti's
`HomologicalComplex.isoHomologyπ_inv_naturality`. Tau Ceti's `CochainComplex.truncLEXIsoHomology`
identifies the degree `n` term of `K.truncLE n` with `H^n(K)`; followed by the inclusion of the
truncation, its inverse is `CochainComplex.homologyToX`
(`CochainComplex.truncLEXIsoHomology_inv_comp_ιTruncLE_f`). For a complex indexed by `ℕ`,
extended to `ℤ` by zero, `CochainComplex.homologyToX` in degree `0` is the inclusion of the cycles
of the original complex (`CochainComplex.homologyToX_extend_comp_extendXIso_hom`).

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

section HasZeroMorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- For a complex `K` strictly bounded below by `n`, the inclusion `H^n(K) ⟶ K.X n`: the inverse
of the identification of the cycles in degree `n` with `H^n(K)`, which holds as `K.X (n - 1)` is
zero, followed by the inclusion of the cycles. -/
noncomputable def homologyToX (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n]
    [K.HasHomology n] : K.homology n ⟶ K.X n :=
  (K.isoHomologyπ (n - 1) n (by simp)
    ((K.isZero_of_isStrictlyGE n (n - 1)).eq_of_src _ _)).inv ≫ K.iCycles n

lemma homologyToX_def (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] [K.HasHomology n] :
    K.homologyToX n = (K.isoHomologyπ (n - 1) n (by simp)
      ((K.isZero_of_isStrictlyGE n (n - 1)).eq_of_src _ _)).inv ≫ K.iCycles n :=
  (rfl)

/-- The projection of the cycles onto `H^n(K)`, followed by `CochainComplex.homologyToX`, is the
inclusion of the cycles into `K.X n`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_homologyToX (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n]
    [K.HasHomology n] : K.homologyπ n ≫ K.homologyToX n = K.iCycles n := by
  simp [homologyToX_def]

/-- The inclusion `CochainComplex.homologyToX` of `H^n(K)` into `K.X n` lands in the cycles: its
composite with the differential is zero. -/
@[reassoc (attr := simp)]
lemma homologyToX_d (K : CochainComplex C ℤ) (n m : ℤ) [K.IsStrictlyGE n] [K.HasHomology n] :
    K.homologyToX n ≫ K.d n m = 0 := by
  simp [homologyToX_def]

instance (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] [K.HasHomology n] :
    Mono (K.homologyToX n) := by
  rw [homologyToX_def]
  infer_instance

/-- The inclusion `CochainComplex.homologyToX` of `H^n` into the degree `n` term is natural. -/
@[reassoc]
lemma homologyMap_comp_homologyToX {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ)
    [K.IsStrictlyGE n] [L.IsStrictlyGE n] [K.HasHomology n] [L.HasHomology n] :
    HomologicalComplex.homologyMap φ n ≫ L.homologyToX n = K.homologyToX n ≫ φ.f n := by
  rw [homologyToX_def, homologyToX_def, HomologicalComplex.isoHomologyπ_inv_naturality_assoc,
    HomologicalComplex.cyclesMap_i, Category.assoc]

end HasZeroMorphisms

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
is the inclusion `CochainComplex.homologyToX` of `H^n(K)` into `K.X n`. -/
@[reassoc]
lemma truncLEXIsoHomology_inv_comp_ιTruncLE_f (K : CochainComplex C ℤ) [∀ i, K.HasHomology i]
    (n : ℤ) [K.IsStrictlyGE n] :
    (K.truncLEXIsoHomology n).inv ≫ (K.ιTruncLE n).f n = K.homologyToX n := by
  rw [homologyToX_def, Iso.inv_comp_eq, ← cancel_epi ((K.truncLE n).iCycles n),
    iCycles_truncLEXIsoHomology_hom_assoc,
    HomologicalComplex.homologyπ_naturality_assoc, HomologicalComplex.isoHomologyπ_hom_inv_id_assoc,
    HomologicalComplex.cyclesMap_i]

/-- For a complex `K` indexed by `ℕ`, the inclusion `CochainComplex.homologyToX` of `H^0` into the
degree `0` term of its extension to `ℤ`, read in `K.X 0`, is the identification of `H^0` of the
extension with `H^0(K)`, followed by the identification of `H^0(K)` with the cycles of `K` in
degree `0` and by the inclusion of the cycles. -/
@[reassoc]
lemma homologyToX_extend_comp_extendXIso_hom (K : CochainComplex C ℕ)
    [K.HasHomology 0] [(K.extend ComplexShape.embeddingUpNat).HasHomology (0 : ℤ)] :
    homologyToX (K.extend ComplexShape.embeddingUpNat) 0 ≫
        (K.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom =
      (K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom ≫
        K.isoHomologyπ₀.inv ≫ K.iCycles 0 := by
  rw [← cancel_epi (K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).inv,
    Iso.inv_hom_id_assoc, ← cancel_epi (K.homologyπ 0),
    HomologicalComplex.homologyπ_extendHomologyIso_inv_assoc, homologyπ_comp_homologyToX_assoc,
    HomologicalComplex.extendCyclesIso_inv_iCycles_assoc, Iso.inv_hom_id, Category.comp_id]
  simp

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
