/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.TotalComplex
public import SymplecticGeometry.Algebra.Homology.Embedding.DownNatAdd.FromTauCeti
public import TauCeti.Algebra.Homology.TotalComplex.Basic
import SymplecticGeometry.Algebra.Homology.Embedding.DownNatAdd
import SymplecticGeometry.Algebra.Homology.TotalComplex.Basic
import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly

/-!
# Total complexes of first-quadrant double complexes concentrated in one column

Let `K` be a double complex indexed by `ℕ × ℕ` with homological differentials in both directions
(`HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)`), and suppose that its
columns `K.X i` vanish for `i ≠ i₀`. Then the total complex of `K` is the column `K.X i₀` placed
`i₀` degrees higher, that is, extended along Tau Ceti's embedding
`ComplexShape.embeddingDownNatAdd i₀ : n ↦ n + i₀`
(`HomologicalComplex₂.extendIsoTotalOfIsZero`). Its terms of degree `< i₀` vanish as soon as
the columns `< i₀` do (`HomologicalComplex₂.isZero_total_X_of_isZero_of_lt`), so it is exact there
(`HomologicalComplex₂.exactAt_total_of_isZero_of_lt`), and its homology in degree `i₀ + j` is that
of `K.X i₀` in degree `j` (`HomologicalComplex₂.homologyIsoTotalOfIsZero`).

Without any condition on the other columns, if `K.d (i₀ + 1) i₀ = 0` there is a chain map
`HomologicalComplex₂.totalToExtendOfDToEqZero` from the total complex of `K` to the column `i₀`
placed `i₀` degrees higher. On the term `(i₀, j)` it is `(-1) ^ (i₀ * j)` times the
identification of the extension with `(K.X i₀).X j`
(`HomologicalComplex₂.ιTotal_totalToExtendOfDToEqZero_f`), and it vanishes on the other columns
(`HomologicalComplex₂.ιTotal_totalToExtendOfDToEqZero_f_of_ne`). When the columns `i ≠ i₀`
vanish, it is the inverse of `extendIsoTotalOfIsZero`
(`HomologicalComplex₂.extendIsoTotalOfIsZero_inv`). In general it is the map of total complexes
induced by the projection of `K` onto the one-column double complex on `K.X i₀`
(`HomologicalComplex.toSingleOfDToEqZero`), followed by the inverse of `extendIsoTotalOfIsZero`
for that double complex and by the identification of its column with `K.X i₀`
(`HomologicalComplex.singleObjXSelf`) (`HomologicalComplex₂.totalToExtendOfDToEqZero_eq`).

The file begins with facts about a single complex indexed by `down ℕ`: the differentials out of
or into degree `i₀` vanish as soon as `K.d i₀ (i₀ - 1)`, respectively `K.d (i₀ + 1) i₀`, does
(`HomologicalComplex.d_eq_zero_of_d_sub_one_eq_zero`,
`HomologicalComplex.d_eq_zero_of_d_add_one_eq_zero`), and `K.d i₀ (i₀ - 1)` vanishes when every
term other than `K.X i₀` is zero (`HomologicalComplex.d_sub_one_eq_zero_of_isZero`). When
`K.d (i₀ + 1) i₀ = 0`, the identity of `K.X i₀` defines, by Mathlib's
`HomologicalComplex.mkHomToSingle`, the projection `HomologicalComplex.toSingleOfDToEqZero` of `K`
onto the complex concentrated in degree `i₀` on `K.X i₀`. Dually, when `K.d i₀ (i₀ - 1) = 0`, it
defines, by `HomologicalComplex.mkHomFromSingle`, the inclusion
`HomologicalComplex.fromSingleOfDFromEqZero` of that complex into `K`.

## Signs

On the column `i₀` the total differential is `(-1) ^ i₀` times the differential of `K.X i₀`, the
sign `ComplexShape.ε₂` of `down ℕ` being `(-1) ^ i` on the column `i`. So the inclusions
`HomologicalComplex₂.ιTotal` of the terms `(K.X i₀).X j` do not form a chain map when `i₀` is
odd. The isomorphism `extendIsoTotalOfIsZero` is `(-1) ^ (i₀ * j)` times the inclusion in degree
`i₀ + j` (`HomologicalComplex₂.extendXIso_inv_extendIsoTotalOfIsZero_hom_f`); these signs satisfy
`(-1) ^ (i₀ * (j + 1)) = (-1) ^ (i₀ * j) * (-1) ^ i₀`.

## Proof

This is the analogue for `down ℕ` of Tau Ceti's `HomologicalComplex₂.shiftIsoTotalOfIsZero`, for
cochain double complexes indexed by `ℤ × ℤ`, and its proof follows that one: in each degree the
comparison map is an isomorphism by Tau Ceti's `HomologicalComplex₂.isIso_ιTotal_of_isZero`.
There the comparison map commutes with the differentials because the horizontal part of the total
differential lands in a zero column; here a weaker condition suffices, as explained below, and
the comparison map is built from the total complex to the extended column,
by `ChainComplex.liftExtendDownNatAdd` from its components in the degrees `≥ i₀`. These
components are defined, by Mathlib's `HomologicalComplex₂.totalDesc`, for any `K`: on the
term `(i₀, j)` they are `(-1) ^ (i₀ * j)` times the identity and they vanish on the other
columns. They commute with the differentials as soon as `K.d (i₀ + 1) i₀ = 0`, since the
horizontal part of the total differential then never lands in the column `i₀`; this gives
`totalToExtendOfDToEqZero`, and `extendIsoTotalOfIsZero` is its inverse when the other
columns vanish. For `i₀ = 0` the components of `totalToExtendOfDToEqZero` correspond, under
`HomologicalComplex.extendXIso`, to those of Tau Ceti's augmentation
`HomologicalComplex₂.totalAugmentation` of the identity of `K.X 0`. So, for an augmentation
`ε : K.X 0 ⟶ E`, the projection followed by `ε` is `totalAugmentation` of `ε` in each degree
(`HomologicalComplex₂.totalToExtendOfDToEqZero_zero_f_extendXIso_hom_comp`) and in homology
(`HomologicalComplex₂.homologyMap_totalAugmentation`).
-/

public section

open CategoryTheory Limits ComplexShape

namespace HomologicalComplex

variable {V : Type*} [Category* V] [HasZeroMorphisms V] (K : HomologicalComplex V (down ℕ))
  (i₀ : ℕ)

/-- If the differential `K.d (i₀ + 1) i₀` of a complex indexed by `down ℕ` vanishes, then so does
every differential `K.d k i₀`. -/
lemma d_eq_zero_of_d_add_one_eq_zero (h : K.d (i₀ + 1) i₀ = 0) (k : ℕ) (hk : (down ℕ).Rel k i₀) :
    K.d k i₀ = 0 := by
  obtain rfl : i₀ + 1 = k := hk
  exact h

/-- If the differential `K.d i₀ (i₀ - 1)` of a complex indexed by `down ℕ` vanishes, then so does
every differential `K.d i₀ k`. -/
lemma d_eq_zero_of_d_sub_one_eq_zero (h : K.d i₀ (i₀ - 1) = 0) (k : ℕ) (hk : (down ℕ).Rel i₀ k) :
    K.d i₀ k = 0 := by
  obtain rfl : k + 1 = i₀ := hk
  simpa using h

/-- If the terms `K.X i` with `i ≠ i₀` of a complex indexed by `down ℕ` vanish, then so does the
differential `K.d i₀ (i₀ - 1)`: for `i₀ = 0` it is not a differential of `down ℕ`, and otherwise
its target is zero. -/
lemma d_sub_one_eq_zero_of_isZero (hK : ∀ i, i ≠ i₀ → IsZero (K.X i)) : K.d i₀ (i₀ - 1) = 0 := by
  rcases Nat.eq_zero_or_pos i₀ with rfl | hi
  · exact K.shape _ _ (by simp)
  · exact (hK _ (by omega)).eq_of_tgt _ _

/-- If the terms `K.X i` with `i ≠ i₀` of a complex indexed by `down ℕ` vanish, then so does the
differential `K.d (i₀ + 1) i₀`, whose source is zero. -/
lemma d_add_one_eq_zero_of_isZero (hK : ∀ i, i ≠ i₀ → IsZero (K.X i)) : K.d (i₀ + 1) i₀ = 0 :=
  (hK _ (by omega)).eq_of_src _ _

variable [HasZeroObject V]

/-- If the differential `K.d (i₀ + 1) i₀` of a complex indexed by `down ℕ` vanishes, the
projection of `K` onto the complex concentrated in degree `i₀` on `K.X i₀`: Mathlib's
`HomologicalComplex.mkHomToSingle` of the identity of `K.X i₀`. -/
noncomputable def toSingleOfDToEqZero (h : K.d (i₀ + 1) i₀ = 0) :
    K ⟶ (single V (down ℕ) i₀).obj (K.X i₀) :=
  mkHomToSingle (𝟙 _) fun i hi ↦ by simp [K.d_eq_zero_of_d_add_one_eq_zero i₀ h i hi]

lemma toSingleOfDToEqZero_def (h : K.d (i₀ + 1) i₀ = 0) :
    K.toSingleOfDToEqZero i₀ h =
      mkHomToSingle (𝟙 _) fun i hi ↦ by simp [K.d_eq_zero_of_d_add_one_eq_zero i₀ h i hi] :=
  (rfl)

/-- In degree `i₀`, the projection `toSingleOfDToEqZero` is the identification of `K.X i₀` with
the term of degree `i₀` of the complex concentrated there. -/
@[simp]
lemma toSingleOfDToEqZero_f (h : K.d (i₀ + 1) i₀ = 0) :
    (K.toSingleOfDToEqZero i₀ h).f i₀ = (singleObjXSelf (down ℕ) i₀ (K.X i₀)).inv := by
  simp [toSingleOfDToEqZero_def]

/-- If the differential `K.d i₀ (i₀ - 1)` of a complex indexed by `down ℕ` vanishes, the
inclusion into `K` of the complex concentrated in degree `i₀` on `K.X i₀`: Mathlib's
`HomologicalComplex.mkHomFromSingle` of the identity of `K.X i₀`. -/
noncomputable def fromSingleOfDFromEqZero (h : K.d i₀ (i₀ - 1) = 0) :
    (single V (down ℕ) i₀).obj (K.X i₀) ⟶ K :=
  mkHomFromSingle (𝟙 _) fun k hk ↦ by simp [K.d_eq_zero_of_d_sub_one_eq_zero i₀ h k hk]

lemma fromSingleOfDFromEqZero_def (h : K.d i₀ (i₀ - 1) = 0) :
    K.fromSingleOfDFromEqZero i₀ h =
      mkHomFromSingle (𝟙 _) fun k hk ↦ by simp [K.d_eq_zero_of_d_sub_one_eq_zero i₀ h k hk] :=
  (rfl)

/-- In degree `i₀`, the inclusion `fromSingleOfDFromEqZero` is the identification of the term of
degree `i₀` of the complex concentrated there with `K.X i₀`. -/
@[simp]
lemma fromSingleOfDFromEqZero_f (h : K.d i₀ (i₀ - 1) = 0) :
    (K.fromSingleOfDFromEqZero i₀ h).f i₀ = (singleObjXSelf (down ℕ) i₀ (K.X i₀)).hom := by
  simp [fromSingleOfDFromEqZero_def]

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C]
  (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) [K.HasTotal (down ℕ)] (i₀ : ℕ)

/-- The terms of degree `n < i₀` of the total complex of a first-quadrant double complex whose
columns `i < i₀` vanish are zero. -/
lemma isZero_total_X_of_isZero_of_lt (hK : ∀ i, i < i₀ → IsZero (K.X i)) {n : ℕ} (hn : n < i₀) :
    IsZero ((K.total (down ℕ)).X n) :=
  K.isZero_total_X n fun i j h ↦
    (HomologicalComplex.eval C _ j).map_isZero (hK i (by simp at h; omega))

/-- The terms of degree `n < i₀` of the total complex of a first-quadrant double complex whose
columns `i < i₀` vanish are zero, so the total complex is exact there. -/
lemma exactAt_total_of_isZero_of_lt (hK : ∀ i, i < i₀ → IsZero (K.X i)) {n : ℕ} (hn : n < i₀) :
    (K.total (down ℕ)).ExactAt n :=
  .of_isZero (K.isZero_total_X_of_isZero_of_lt i₀ hK hn)

/-- If the differential `K.d i₀ (i₀ - 1)` vanishes, then so does the horizontal part of the total
differential on the column `i₀`. -/
lemma d₁_eq_zero_of_d_sub_one_eq_zero (h : K.d i₀ (i₀ - 1) = 0) (j n : ℕ) :
    K.d₁ (down ℕ) i₀ j n = 0 := by
  by_cases hr : (down ℕ).Rel i₀ ((down ℕ).next i₀)
  · simp [d₁_eq' _ _ hr, K.d_eq_zero_of_d_sub_one_eq_zero i₀ h _ hr]
  · exact d₁_eq_zero _ _ _ _ _ hr

/-- If `K.d i₀ (i₀ - 1) = 0`, a cycle of the column `i₀` in degree `j`, followed by the inclusion
of the term `(i₀, j)`, is a cycle of the total complex in degree `i₀ + j`. -/
@[reassoc (attr := simp)]
lemma iCycles_ιTotal_d (h : K.d i₀ (i₀ - 1) = 0) (j n m : ℕ) (hn : i₀ + j = n)
    [(K.X i₀).HasHomology j] :
    (K.X i₀).iCycles j ≫ K.ιTotal (down ℕ) i₀ j n hn ≫ (K.total (down ℕ)).d n m = 0 := by
  rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂, K.d₁_eq_zero_of_d_sub_one_eq_zero i₀ h,
    zero_add]
  by_cases hj : (down ℕ).Rel j ((down ℕ).next j)
  · rw [d₂_eq' _ _ _ hj]
    simp
  · rw [d₂_eq_zero _ _ _ _ _ hj, comp_zero]

section Projection

/-- The degree `j + i₀` component of `totalToExtendOfDToEqZero`, read in the column `i₀`: on the
term `(i₀, j)` it is `(-1) ^ (i₀ * j)` times the identity, and it vanishes on the other
columns. -/
private noncomputable def totalToXf (j : ℕ) : (K.total (down ℕ)).X (j + i₀) ⟶ (K.X i₀).X j :=
  K.totalDesc fun i j' hij ↦
    if hi : i = i₀ then
      ((-1 : ℤˣ) ^ (i₀ * j)) • eqToHom (by
        subst hi
        obtain rfl : j' = j := by simp at hij; omega
        rfl)
    else 0

@[reassoc]
private lemma ιTotal_totalToXf (j : ℕ) :
    K.ιTotal (down ℕ) i₀ j (j + i₀) (add_comm _ _) ≫ K.totalToXf i₀ j =
      ((-1 : ℤˣ) ^ (i₀ * j)) • 𝟙 _ := by
  simp [totalToXf]

@[reassoc]
private lemma ιTotal_totalToXf_of_ne {i : ℕ} (hi : i ≠ i₀) (j' j : ℕ) (hij : i + j' = j + i₀) :
    K.ιTotal (down ℕ) i j' (j + i₀) hij ≫ K.totalToXf i₀ j = 0 := by
  simp [totalToXf, hi]

private lemma ιTotalOrZero_totalToXf_of_ne {i : ℕ} (hi : i ≠ i₀) (j' j : ℕ) :
    K.ιTotalOrZero (down ℕ) i j' (j + i₀) ≫ K.totalToXf i₀ j = 0 := by
  by_cases hij : i + j' = j + i₀
  · rw [K.ιTotalOrZero_eq _ _ _ _ hij, K.ιTotal_totalToXf_of_ne i₀ hi _ _ hij]
  · rw [K.ιTotalOrZero_eq_zero _ _ _ _ hij, zero_comp]

/-- Away from the column `i₀`, the vertical part of the total differential followed by
`totalToXf` vanishes. -/
private lemma d₂_totalToXf_of_ne {i : ℕ} (hi : i ≠ i₀) (j' j : ℕ) :
    K.d₂ (down ℕ) i j' (j + i₀) ≫ K.totalToXf i₀ j = 0 := by
  by_cases hr : (down ℕ).Rel j' ((down ℕ).next j')
  · rw [d₂_eq' _ _ _ hr, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
      K.ιTotalOrZero_totalToXf_of_ne i₀ hi, comp_zero, smul_zero]
  · rw [d₂_eq_zero _ _ _ _ _ hr, zero_comp]

variable (h : K.d (i₀ + 1) i₀ = 0)

include h in
/-- If `K.d (i₀ + 1) i₀ = 0`, the horizontal part of the total differential followed by
`totalToXf` vanishes: it lands in the column `i₀` only from the column `i₀ + 1`. -/
private lemma d₁_totalToXf (i j' j : ℕ) : K.d₁ (down ℕ) i j' (j + i₀) ≫ K.totalToXf i₀ j = 0 := by
  by_cases hr : (down ℕ).Rel i ((down ℕ).next i)
  · obtain ⟨i', hi'⟩ : ∃ i', (down ℕ).Rel i i' := ⟨_, hr⟩
    rw [d₁_eq' _ _ hi', Units.smul_def, Preadditive.zsmul_comp, Category.assoc]
    by_cases hi : i' = i₀
    · subst hi
      rw [K.d_eq_zero_of_d_add_one_eq_zero i' h i hi']
      simp
    · rw [K.ιTotalOrZero_totalToXf_of_ne i₀ hi, comp_zero, smul_zero]
  · rw [d₁_eq_zero _ _ _ _ _ hr, zero_comp]

include h in
/-- If `K.d (i₀ + 1) i₀ = 0`, the components `totalToXf` commute with the differentials. -/
private lemma totalToXf_comm (j : ℕ) :
    (K.total (down ℕ)).d (j + 1 + i₀) (j + i₀) ≫ K.totalToXf i₀ j =
      K.totalToXf i₀ (j + 1) ≫ (K.X i₀).d (j + 1) j := by
  ext i j' hij
  rw [total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc,
    K.d₁_totalToXf i₀ h, zero_add]
  by_cases hi : i = i₀
  · subst hi
    obtain rfl : j' = j + 1 := by dsimp at hij; omega
    rw [d₂_eq K _ i (show (down ℕ).Rel (j + 1) j by simp) (j + i) (by dsimp; omega)]
    rw [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, K.ιTotal_totalToXf i,
      K.ιTotal_totalToXf_assoc i]
    simp [Units.smul_def, smul_smul, ← pow_add, mul_add, add_comm]
  · rw [K.d₂_totalToXf_of_ne i₀ hi, K.ιTotal_totalToXf_of_ne_assoc i₀ hi, zero_comp]

variable [HasZeroObject C]

/-- If `K.d (i₀ + 1) i₀ = 0`, the projection of the total complex of `K` onto its column `i₀`,
placed `i₀` degrees higher, given by `ChainComplex.liftExtendDownNatAdd`. On the term `(i₀, j)`
it is `(-1) ^ (i₀ * j)` times the identification of the extension in degree `i₀ + j` with
`(K.X i₀).X j` (`ιTotal_totalToExtendOfDToEqZero_f`), and it vanishes on the other columns
(`ιTotal_totalToExtendOfDToEqZero_f_of_ne`). -/
noncomputable def totalToExtendOfDToEqZero :
    K.total (down ℕ) ⟶ (K.X i₀).extend (embeddingDownNatAdd i₀) :=
  ChainComplex.liftExtendDownNatAdd i₀ (K.totalToXf i₀) (K.totalToXf_comm i₀ h)

/-- On the term `(i₀, j)`, the projection `totalToExtendOfDToEqZero` is `(-1) ^ (i₀ * j)` times
the identification of the extended column in degree `i₀ + j` with `(K.X i₀).X j`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalToExtendOfDToEqZero_f (j n : ℕ) (hn : i₀ + j = n) :
    K.ιTotal (down ℕ) i₀ j n hn ≫ (K.totalToExtendOfDToEqZero i₀ h).f n =
      ((-1 : ℤˣ) ^ (i₀ * j)) •
        ((K.X i₀).extendXIso (embeddingDownNatAdd i₀) (by simp [← hn, add_comm])).inv := by
  obtain rfl : n = j + i₀ := by omega
  rw [totalToExtendOfDToEqZero, ChainComplex.liftExtendDownNatAdd_f, K.ιTotal_totalToXf_assoc]
  simp

/-- On a term `(i, j)` with `i ≠ i₀`, the projection `totalToExtendOfDToEqZero` vanishes. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalToExtendOfDToEqZero_f_of_ne {i : ℕ} (hi : i ≠ i₀) (j n : ℕ) (hn : i + j = n) :
    K.ιTotal (down ℕ) i j n hn ≫ (K.totalToExtendOfDToEqZero i₀ h).f n = 0 := by
  by_cases hn' : i₀ ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + i₀ := ⟨n - i₀, by omega⟩
    rw [totalToExtendOfDToEqZero, ChainComplex.liftExtendDownNatAdd_f,
      K.ιTotal_totalToXf_of_ne_assoc i₀ hi, zero_comp]
  · exact ((K.X i₀).isZero_extend_embeddingDownNatAdd_X (by omega)).eq_of_tgt _ _

end Projection

section Augmentation

variable [HasZeroObject C] (h : K.d 1 0 = 0) {E : ChainComplex C ℕ} (ε : K.X 0 ⟶ E)
  (hε : K.d 1 0 ≫ ε = 0)

/-- If `K.d 1 0 = 0`, then in each degree, the projection `totalToExtendOfDToEqZero` onto the
column `0`, read in `K.X 0` and followed by an augmentation `ε : K.X 0 ⟶ E`, is Tau Ceti's
augmentation `totalAugmentation` of the total complex by `ε`. -/
@[reassoc]
lemma totalToExtendOfDToEqZero_zero_f_extendXIso_hom_comp (n : ℕ) :
    (K.totalToExtendOfDToEqZero 0 h).f n ≫
        ((K.X 0).extendXIso (embeddingDownNatAdd 0) (by simp)).hom ≫ ε.f n =
      (K.totalAugmentation ε hε).f n := by
  refine total.hom_ext _ fun p q hpq ↦ ?_
  rcases p with _ | p
  · obtain rfl : q = n := by simpa using hpq
    simp
  · simp

/-- If `K.d 1 0 = 0`, the map that Tau Ceti's augmentation `totalAugmentation` of the total
complex by `ε : K.X 0 ⟶ E` induces in homology is the map induced by the projection
`totalToExtendOfDToEqZero` onto the column `0`, followed by Mathlib's identification
`HomologicalComplex.extendHomologyIso` of the homology of the extended column with that of
`K.X 0`, and by the map that `ε` induces in homology. -/
lemma homologyMap_totalAugmentation [CategoryWithHomology C] (n : ℕ) :
    HomologicalComplex.homologyMap (K.totalAugmentation ε hε) n =
      HomologicalComplex.homologyMap (K.totalToExtendOfDToEqZero 0 h) n ≫
        ((K.X 0).extendHomologyIso (embeddingDownNatAdd 0) (by simp)).hom ≫
          HomologicalComplex.homologyMap ε n :=
  ChainComplex.homologyMap_eq_homologyMap_comp_extendHomologyIso_hom_comp_homologyMap _ _ _ n
    (totalToExtendOfDToEqZero_zero_f_extendXIso_hom_comp K h ε hε n).symm

end Augmentation

variable (hK : ∀ i, i ≠ i₀ → IsZero (K.X i))

include hK

/-- The inclusion of the term `(i₀, j)` is an isomorphism onto the term of degree `i₀ + j` of the
total complex. -/
private noncomputable def xIso (j n : ℕ) (h : i₀ + j = n) :
    (K.X i₀).X j ≅ (K.total (down ℕ)).X n :=
  have := K.isIso_ιTotal_of_isZero (down ℕ) i₀ hK (fun _ _ h ↦ by simpa using h) h
  asIso (K.ιTotal (down ℕ) i₀ j n h)

/-- If the columns `i ≠ i₀` vanish, `totalToXf` is `(-1) ^ (i₀ * j)` times the inverse of
`xIso`. -/
private lemma totalToXf_eq_of_isZero (j : ℕ) :
    K.totalToXf i₀ j = ((-1 : ℤˣ) ^ (i₀ * j)) • (K.xIso i₀ hK j (j + i₀) (add_comm _ _)).inv := by
  rw [← cancel_epi (K.xIso i₀ hK j (j + i₀) (add_comm _ _)).hom]
  simp [xIso, ιTotal_totalToXf, Units.smul_def]

variable [HasZeroObject C]

private lemma isIso_totalToExtendOfDToEqZero :
    IsIso (K.totalToExtendOfDToEqZero i₀ (K.d_add_one_eq_zero_of_isZero i₀ hK)) := by
  have (n : ℕ) :
      IsIso ((K.totalToExtendOfDToEqZero i₀ (K.d_add_one_eq_zero_of_isZero i₀ hK)).f n) := by
    by_cases hn : n < i₀
    · exact isIso_of_source_target_iso_zero _
        (K.isZero_total_X_of_isZero_of_lt i₀ (fun i hi ↦ hK i (by omega)) hn).isoZero
        ((K.X i₀).isZero_extend_embeddingDownNatAdd_X hn).isoZero
    · rw [totalToExtendOfDToEqZero,
        ChainComplex.isIso_liftExtendDownNatAdd_f_iff _ _ _ (Nat.sub_add_cancel (not_lt.1 hn)),
        K.totalToXf_eq_of_isZero i₀ hK, ← Iso.symm_hom, ← Preadditive.smul_iso_hom]
      infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The total complex of a first-quadrant double complex whose columns `i ≠ i₀` vanish is the
column `i₀` placed `i₀` degrees higher. Its inverse is the projection `totalToExtendOfDToEqZero`
(`HomologicalComplex₂.extendIsoTotalOfIsZero_inv`). In degree `i₀ + j` the isomorphism is
`(-1) ^ (i₀ * j)` times the inclusion of the term `(i₀, j)`
(`HomologicalComplex₂.extendXIso_inv_extendIsoTotalOfIsZero_hom_f`). -/
noncomputable def extendIsoTotalOfIsZero :
    (K.X i₀).extend (embeddingDownNatAdd i₀) ≅ K.total (down ℕ) :=
  have := K.isIso_totalToExtendOfDToEqZero i₀ hK
  (asIso (K.totalToExtendOfDToEqZero i₀ (K.d_add_one_eq_zero_of_isZero i₀ hK))).symm

/-- The inverse of `extendIsoTotalOfIsZero` is the projection `totalToExtendOfDToEqZero` of the
total complex onto the column `i₀`. -/
lemma extendIsoTotalOfIsZero_inv :
    (K.extendIsoTotalOfIsZero i₀ hK).inv =
      K.totalToExtendOfDToEqZero i₀ (K.d_add_one_eq_zero_of_isZero i₀ hK) := by
  simp [extendIsoTotalOfIsZero]

/-- On the term `(i₀, j)`, the inverse of `extendIsoTotalOfIsZero` is `(-1) ^ (i₀ * j)` times the
identification of the extended column in degree `i₀ + j` with `(K.X i₀).X j`. -/
@[reassoc (attr := simp)]
lemma ιTotal_extendIsoTotalOfIsZero_inv_f (j n : ℕ) (h : i₀ + j = n) :
    K.ιTotal (down ℕ) i₀ j n h ≫ (K.extendIsoTotalOfIsZero i₀ hK).inv.f n =
      ((-1 : ℤˣ) ^ (i₀ * j)) •
        ((K.X i₀).extendXIso (embeddingDownNatAdd i₀) (by simp [← h, add_comm])).inv := by
  rw [extendIsoTotalOfIsZero_inv, ιTotal_totalToExtendOfDToEqZero_f]

/-- In degree `i₀ + j`, the isomorphism `extendIsoTotalOfIsZero` is `(-1) ^ (i₀ * j)` times the
inclusion of the term `(i₀, j)` into the total complex. -/
@[reassoc (attr := simp)]
lemma extendXIso_inv_extendIsoTotalOfIsZero_hom_f (j n : ℕ) (h : i₀ + j = n) :
    ((K.X i₀).extendXIso (embeddingDownNatAdd i₀) (by simp [← h, add_comm])).inv ≫
        (K.extendIsoTotalOfIsZero i₀ hK).hom.f n =
      ((-1 : ℤˣ) ^ (i₀ * j)) • K.ιTotal (down ℕ) i₀ j n h := by
  rw [← cancel_mono ((K.extendIsoTotalOfIsZero i₀ hK).inv.f n), Category.assoc,
    ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f, Category.comp_id]
  simp [Units.smul_def, ιTotal_extendIsoTotalOfIsZero_inv_f, smul_smul, ← mul_pow]

variable [CategoryWithHomology C]

/-- The homology of the column `i₀` in degree `j` is the homology in degree `n = i₀ + j` of the
total complex of a first-quadrant double complex whose columns `i ≠ i₀` vanish: Mathlib's
`HomologicalComplex.extendHomologyIso` followed by the map that `extendIsoTotalOfIsZero` induces in
homology. -/
noncomputable def homologyIsoTotalOfIsZero (j n : ℕ) (h : i₀ + j = n) :
    (K.X i₀).homology j ≅ (K.total (down ℕ)).homology n :=
  ((K.X i₀).extendHomologyIso (embeddingDownNatAdd i₀) (by simp [← h, add_comm])).symm ≪≫
    (HomologicalComplex.homologyFunctor C _ n).mapIso (K.extendIsoTotalOfIsZero i₀ hK)

lemma homologyIsoTotalOfIsZero_hom (j n : ℕ) (h : i₀ + j = n) :
    (K.homologyIsoTotalOfIsZero i₀ hK j n h).hom =
      ((K.X i₀).extendHomologyIso (embeddingDownNatAdd i₀) (by simp [← h, add_comm])).inv ≫
        HomologicalComplex.homologyMap (K.extendIsoTotalOfIsZero i₀ hK).hom n := by
  simp [homologyIsoTotalOfIsZero]

/-- The isomorphism `homologyIsoTotalOfIsZero` sends the class of a cycle of the column `i₀` in
degree `j` to `(-1) ^ (i₀ * j)` times the class of its image under the inclusion of the term
`(i₀, j)` into the total complex. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyIsoTotalOfIsZero_hom (j n : ℕ) (h : i₀ + j = n) :
    (K.X i₀).homologyπ j ≫ (K.homologyIsoTotalOfIsZero i₀ hK j n h).hom =
      ((-1 : ℤˣ) ^ (i₀ * j)) • ((K.total (down ℕ)).liftCycles
        ((K.X i₀).iCycles j ≫ K.ιTotal (down ℕ) i₀ j n h) _ rfl
        (by rw [Category.assoc,
          K.iCycles_ιTotal_d i₀ (K.d_sub_one_eq_zero_of_isZero i₀ hK) j _ _ h]) ≫
          (K.total (down ℕ)).homologyπ n) := by
  subst h
  rw [homologyIsoTotalOfIsZero_hom, HomologicalComplex.homologyπ_extendHomologyIso_inv_assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc, Units.smul_def,
    ← Preadditive.zsmul_comp]
  congr 1
  rw [← cancel_mono ((K.total (down ℕ)).iCycles (i₀ + j))]
  simp [Units.smul_def]

end HomologicalComplex₂

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (i₀ : ℕ) (h : K.d (i₀ + 1) i₀ = 0)

open HomologicalComplex

/-- The projection `totalToExtendOfDToEqZero` is the map of total complexes induced by the
projection `toSingleOfDToEqZero` of `K` onto the one-column double complex on `K.X i₀`, followed
by the inverse of `extendIsoTotalOfIsZero` for that double complex and by the identification of
its column with `K.X i₀`. -/
lemma totalToExtendOfDToEqZero_eq :
    K.totalToExtendOfDToEqZero i₀ h =
      total.map (K.toSingleOfDToEqZero i₀ h) (down ℕ) ≫
        (extendIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _)).inv ≫
          extendMap (singleObjXSelf (down ℕ) i₀ (K.X i₀)).hom (embeddingDownNatAdd i₀) := by
  ext n : 1
  ext i j hij
  by_cases hi : i = i₀
  · subst hi
    obtain rfl : i + j = n := hij
    simp only [ιTotal_totalToExtendOfDToEqZero_f, comp_f, ιTotal_map_assoc, toSingleOfDToEqZero_f,
      ιTotal_extendIsoTotalOfIsZero_inv_f_assoc]
    rw [extendMap_f _ _ (i := j) (by simp [add_comm])]
    simp
  · rw [ιTotal_totalToExtendOfDToEqZero_f_of_ne _ _ _ hi]
    simp [(isZero_single_obj_X _ _ _ _ hi).eq_of_tgt ((K.toSingleOfDToEqZero i₀ h).f i) 0]

end HomologicalComplex₂

end
