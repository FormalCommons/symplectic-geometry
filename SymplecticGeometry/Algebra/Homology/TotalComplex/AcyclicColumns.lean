/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.TotalComplex.DownNat
public import TauCeti.Algebra.Homology.TotalComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
/-!
# Total complexes of first-quadrant double complexes with acyclic columns

Let `K` be a double complex in an abelian category, indexed by `ℕ × ℕ` with homological
differentials in both directions (`HomologicalComplex₂ C (ComplexShape.down ℕ)
(ComplexShape.down ℕ)`), whose columns `K.X i` are acyclic for `i ≠ i₀`.

* `HomologicalComplex₂.exactAt_total_of_columns`,
  `HomologicalComplex₂.quasiIso_total_map_of_columns`: the forms for columns of Tau Ceti's
  `HomologicalComplex₂.exactAt_total_of_rows` and `HomologicalComplex₂.quasiIso_total_map_of_rows`,
  deduced from them through the flip of the double complex (Mathlib's
  `HomologicalComplex₂.totalFlipIso`, Tau Ceti's `HomologicalComplex₂.quasiIso_total_map_flip_iff`).
* `HomologicalComplex₂.exactAt_total_of_acyclic_of_lt`: the total complex is exact in every
  degree `n < i₀`; this needs only the columns `i < i₀` to be acyclic.
* `HomologicalComplex₂.quasiIso_total_map_mkHomToSingle`: if `K.d (i₀ + 1) i₀ = 0`, a
  quasi-isomorphism from the column `i₀` to a complex `A` defines, by Mathlib's
  `HomologicalComplex.mkHomToSingle`, a map from `K` to the double complex whose only column is
  `A`, in position `i₀`, and this map induces a quasi-isomorphism of total complexes. For the
  identity of `K.X i₀` it is the projection of `K` onto its column `i₀`;
  `HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero` is the resulting isomorphism from the
  homology of `K.X i₀` in degree `j` to that of the total complex in degree `i₀ + j`.
* `HomologicalComplex₂.quasiIso_total_map_mkHomFromSingle`: dually, if `K.d i₀ (i₀ - 1) = 0`, a
  quasi-isomorphism from `A` to the column `i₀` defines a map to `K`
  (`HomologicalComplex.mkHomFromSingle`) which induces a quasi-isomorphism of total complexes. For
  the identity of `K.X i₀` it is the inclusion of the column;
  `HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDFromEqZero` is the resulting isomorphism, which
  sends the class of a cycle of `K.X i₀` in degree `j` to `(-1) ^ (i₀ * j)` times the class of its
  image under `HomologicalComplex₂.ιTotal`
  (`HomologicalComplex₂.homologyπ_homologyIsoTotalOfAcyclicOfDFromEqZero_hom`); that image is a
  cycle by `HomologicalComplex₂.iCycles_ιTotal_d_of_d_eq_zero`.

The conditions on the differentials are what `mkHomToSingle` and `mkHomFromSingle` need: the
projection onto the column `i₀` is a map of double complexes when `K.d (i₀ + 1) i₀ = 0`, and the
inclusion of that column when `K.d i₀ (i₀ - 1) = 0`.

## Proof

Each of these maps is a quasi-isomorphism on every column: on the column `i₀` it is the given
quasi-isomorphism composed with an isomorphism, and on any other column it is a map between an
acyclic complex and zero (Tau Ceti's `HomologicalComplex.quasiIso_of_acyclic`). So it induces a
quasi-isomorphism of total complexes by `quasiIso_total_map_of_columns`. The homology of the
total complex of the one-column double complex is identified with that of its column by
`HomologicalComplex₂.homologyIsoTotalOfIsZero`.

## References

* [C. Weibel, *An Introduction to Homological Algebra*][Weibel1994], Section 2.7: the acyclic
  assembly lemma, whose relative form for rows is the Tau Ceti result used here.
-/

public section

open CategoryTheory Limits ComplexShape HomologicalComplex

namespace HomologicalComplex₂

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- If `K.d i₀ (i₀ - 1) = 0`, a cycle of the column `i₀` in degree `j`, followed by the inclusion
of the term `(i₀, j)`, is a cycle of the total complex in degree `i₀ + j`. -/
@[reassoc (attr := simp)]
lemma iCycles_ιTotal_d_of_d_eq_zero (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    [K.HasTotal (down ℕ)] (i₀ : ℕ) (h : K.d i₀ (i₀ - 1) = 0) (j n m : ℕ) (hn : i₀ + j = n)
    [(K.X i₀).HasHomology j] :
    (K.X i₀).iCycles j ≫ K.ιTotal (down ℕ) i₀ j n hn ≫ (K.total (down ℕ)).d n m = 0 := by
  have hd₁ : K.d₁ (down ℕ) i₀ j m = 0 := by
    by_cases hr : (down ℕ).Rel i₀ ((down ℕ).next i₀)
    · rw [d₁_eq' _ _ hr]
      rw [down_Rel] at hr
      have hk : ∀ k, k + 1 = i₀ → K.d i₀ k = 0 := by rintro k rfl; simpa using h
      simp [hk _ hr]
    · exact d₁_eq_zero _ _ _ _ _ hr
  rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂, hd₁, zero_add]
  by_cases hj : (down ℕ).Rel j ((down ℕ).next j)
  · rw [d₂_eq' _ _ _ hj]
    simp
  · rw [d₂_eq_zero _ _ _ _ _ hj, comp_zero]

end Preadditive

variable {C : Type*} [Category* C] [Abelian C]

/-- **Columns exact along a diagonal give a total complex exact in that degree.** If the column
`K.X p` of a first-quadrant double complex is exact in degree `q` whenever `p + q = n`, then the
total complex of `K` is exact in degree `n`. -/
theorem exactAt_total_of_columns (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (n : ℕ)
    (hK : ∀ p q, p + q = n → (K.X p).ExactAt q) :
    (K.total (down ℕ)).ExactAt n :=
  -- The row `q` of `K.flip` is, by definition, the column `K.X q`.
  (exactAt_total_of_rows K.flip n fun q p h ↦ hK p q (by omega)).of_iso (K.totalFlipIso _)

/-- **A map of first-quadrant double complexes which is a quasi-isomorphism on every column
induces a quasi-isomorphism of total complexes.** -/
theorem quasiIso_total_map_of_columns {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)}
    (φ : K ⟶ L) (hφ : ∀ p, QuasiIso (φ.f p)) :
    QuasiIso (total.map φ (down ℕ)) :=
  (quasiIso_total_map_flip_iff φ _).1 <| quasiIso_total_map_of_rows _ fun p ↦
    (quasiIso_flipFunctor_map_f_iff _ p).1
      ((quasiIso_flipFunctor_map_flipFunctor_map_f_iff φ p).2 (hφ p))

/-- The total complex of a first-quadrant double complex whose columns `i < i₀` are acyclic is
exact in every degree `n < i₀`. -/
theorem exactAt_total_of_acyclic_of_lt (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (i₀ : ℕ)
    (hK : ∀ i, i < i₀ → (K.X i).Acyclic) {n : ℕ} (hn : n < i₀) :
    (K.total (down ℕ)).ExactAt n :=
  exactAt_total_of_columns K n fun p q h ↦ hK p (by omega) q

variable (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (i₀ : ℕ)
  (hK : ∀ i, i ≠ i₀ → (K.X i).Acyclic)

section ToSingle

variable (h : K.d (i₀ + 1) i₀ = 0)

include hK in
/-- If `K.d (i₀ + 1) i₀ = 0` and the columns `i ≠ i₀` of `K` are acyclic, a quasi-isomorphism
`φ` from the column `i₀` to a complex `A` induces a quasi-isomorphism from the total complex of
`K` to that of the double complex whose only column is `A`, in position `i₀`. -/
theorem quasiIso_total_map_mkHomToSingle {A : ChainComplex C ℕ} (φ : K.X i₀ ⟶ A) [QuasiIso φ] :
    QuasiIso (total.map (mkHomToSingle φ (by rintro _ rfl; simp [h])) (down ℕ)) := by
  refine quasiIso_total_map_of_columns _ fun p ↦ ?_
  by_cases hp : p = i₀
  · subst hp
    rw [mkHomToSingle_f]
    infer_instance
  · exact quasiIso_of_acyclic _ (hK p hp) (acyclic_of_isZero _ (isZero_single_obj_X _ _ _ _ hp))

/-- If `K.d (i₀ + 1) i₀ = 0` and the columns `i ≠ i₀` of `K` are acyclic, the homology of the
column `i₀` in degree `j` is the homology of the total complex of `K` in degree `i₀ + j`. Its
inverse is induced by the projection of `K` onto its column `i₀`
(`homologyIsoTotalOfAcyclicOfDToEqZero_inv`). -/
noncomputable def homologyIsoTotalOfAcyclicOfDToEqZero (j : ℕ) :
    (K.X i₀).homology j ≅ (K.total (down ℕ)).homology (i₀ + j) :=
  have := K.quasiIso_total_map_mkHomToSingle i₀ hK h (𝟙 _)
  homologyMapIso (singleObjXSelf (down ℕ) i₀ (K.X i₀)).symm j ≪≫
    homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j ≪≫
    (asIso (homologyMap (total.map (mkHomToSingle (𝟙 _) (by rintro _ rfl; simp [h]))
      (down ℕ)) (i₀ + j))).symm

/-- The inverse of `homologyIsoTotalOfAcyclicOfDToEqZero` is the map induced in homology by the
projection of `K` onto its column `i₀`, followed by the identification of the homology of the
total complex of that one-column double complex with the homology of the column. -/
lemma homologyIsoTotalOfAcyclicOfDToEqZero_inv (j : ℕ) :
    (K.homologyIsoTotalOfAcyclicOfDToEqZero i₀ hK h j).inv =
      homologyMap (total.map (mkHomToSingle (𝟙 _) (by rintro _ rfl; simp [h])) (down ℕ))
          (i₀ + j) ≫
        (homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j).inv ≫
          homologyMap (singleObjXSelf (down ℕ) i₀ (K.X i₀)).hom j := by
  simp [homologyIsoTotalOfAcyclicOfDToEqZero]

end ToSingle

section FromSingle

variable (h : K.d i₀ (i₀ - 1) = 0)

include hK in
/-- If `K.d i₀ (i₀ - 1) = 0` and the columns `i ≠ i₀` of `K` are acyclic, a quasi-isomorphism
`φ` from a complex `A` to the column `i₀` induces a quasi-isomorphism from the total complex of the
double complex whose only column is `A`, in position `i₀`, to that of `K`. -/
theorem quasiIso_total_map_mkHomFromSingle {A : ChainComplex C ℕ} (φ : A ⟶ K.X i₀)
    [QuasiIso φ] :
    QuasiIso (total.map (mkHomFromSingle φ (by
      rintro k (rfl : k + 1 = i₀); rw [Nat.add_sub_cancel] at h; simp [h])) (down ℕ)) := by
  refine quasiIso_total_map_of_columns _ fun p ↦ ?_
  by_cases hp : p = i₀
  · subst hp
    rw [mkHomFromSingle_f]
    infer_instance
  · exact quasiIso_of_acyclic _ (acyclic_of_isZero _ (isZero_single_obj_X _ _ _ _ hp)) (hK p hp)

/-- If `K.d i₀ (i₀ - 1) = 0` and the columns `i ≠ i₀` of `K` are acyclic, the homology of the
column `i₀` in degree `j` is the homology of the total complex of `K` in degree `i₀ + j`, by the
map that the inclusion of the column `i₀` into `K` induces
(`homologyIsoTotalOfAcyclicOfDFromEqZero_hom`,
`homologyπ_homologyIsoTotalOfAcyclicOfDFromEqZero_hom`). -/
noncomputable def homologyIsoTotalOfAcyclicOfDFromEqZero (j : ℕ) :
    (K.X i₀).homology j ≅ (K.total (down ℕ)).homology (i₀ + j) :=
  have := K.quasiIso_total_map_mkHomFromSingle i₀ hK h (𝟙 _)
  homologyMapIso (singleObjXSelf (down ℕ) i₀ (K.X i₀)).symm j ≪≫
    homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j ≪≫
    asIso (homologyMap (total.map (mkHomFromSingle (𝟙 _) (by
      rintro k (rfl : k + 1 = i₀); rw [Nat.add_sub_cancel] at h; simp [h])) (down ℕ)) (i₀ + j))

/-- The isomorphism `homologyIsoTotalOfAcyclicOfDFromEqZero` is the identification of the
homology of the column `i₀` with that of the total complex of the one-column double complex,
followed by the map induced in homology by the inclusion of that double complex into `K`. -/
lemma homologyIsoTotalOfAcyclicOfDFromEqZero_hom (j : ℕ) :
    (K.homologyIsoTotalOfAcyclicOfDFromEqZero i₀ hK h j).hom =
      homologyMap (singleObjXSelf (down ℕ) i₀ (K.X i₀)).inv j ≫
        (homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j).hom ≫
          homologyMap (total.map (mkHomFromSingle (𝟙 _) (by
            rintro k (rfl : k + 1 = i₀); rw [Nat.add_sub_cancel] at h; simp [h])) (down ℕ))
            (i₀ + j) := by
  simp [homologyIsoTotalOfAcyclicOfDFromEqZero]

/-- The isomorphism `homologyIsoTotalOfAcyclicOfDFromEqZero` sends the class of a cycle of the
column `i₀` in degree `j` to `(-1) ^ (i₀ * j)` times the class of its image under the inclusion of
the term `(i₀, j)` into the total complex. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyIsoTotalOfAcyclicOfDFromEqZero_hom (j : ℕ) :
    (K.X i₀).homologyπ j ≫ (K.homologyIsoTotalOfAcyclicOfDFromEqZero i₀ hK h j).hom =
      ((-1 : ℤˣ) ^ (i₀ * j)) • ((K.total (down ℕ)).liftCycles
        ((K.X i₀).iCycles j ≫ K.ιTotal (down ℕ) i₀ j (i₀ + j) rfl) _ rfl
        (by rw [Category.assoc, K.iCycles_ιTotal_d_of_d_eq_zero i₀ h j _ _ rfl]) ≫
          (K.total (down ℕ)).homologyπ (i₀ + j)) := by
  rw [homologyIsoTotalOfAcyclicOfDFromEqZero_hom, homologyπ_naturality_assoc,
    homologyπ_homologyIsoTotalOfIsZero_hom_assoc, Units.smul_def, Units.smul_def,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, homologyπ_naturality]
  congr 1
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono ((K.total (down ℕ)).iCycles (i₀ + j))]
  simp

end FromSingle

end HomologicalComplex₂

end
