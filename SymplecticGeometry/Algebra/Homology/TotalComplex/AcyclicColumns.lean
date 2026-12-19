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
* `HomologicalComplex₂.quasiIso_total_map_mkHomToSingle`: a quasi-isomorphism `φ` from the
  column `i₀` to a complex `A` with `K.d i i₀ ≫ φ = 0` for all `i` defines, by Mathlib's
  `HomologicalComplex.mkHomToSingle`, a map from `K` to the double complex whose only column is
  `A`, in position `i₀`, and this map induces a quasi-isomorphism of total complexes. When
  `K.d (i₀ + 1) i₀ = 0`, the identity of `K.X i₀` gives the projection of `K` onto its column
  `i₀`; `HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero` is the resulting isomorphism
  from the homology of `K.X i₀` in degree `j` to that of the total complex in degree `i₀ + j`.
* `HomologicalComplex₂.totalToExtendOfDToEqZero`: when `K.d (i₀ + 1) i₀ = 0`, the projection of
  the total complex onto the column `i₀` placed `i₀` degrees higher, as a chain map, with no
  condition on the other columns. On the term `(i₀, j)` it is `(-1) ^ (i₀ * j)` times the
  identification of the extension with `(K.X i₀).X j`
  (`HomologicalComplex₂.ιTotal_totalToExtendOfDToEqZero_f`), and it vanishes on the other columns
  (`HomologicalComplex₂.ιTotal_totalToExtendOfDToEqZero_f_of_ne`). The inverse of
  `homologyIsoTotalOfAcyclicOfDToEqZero` is the map that it induces in homology, followed by
  Mathlib's `HomologicalComplex.extendHomologyIso`
  (`HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero_inv_eq`).
* `HomologicalComplex₂.quasiIso_total_map_mkHomFromSingle`: dually, a quasi-isomorphism `φ`
  from `A` to the column `i₀` with `φ ≫ K.d i₀ k = 0` for all `k` defines a map to `K`
  (`HomologicalComplex.mkHomFromSingle`) which induces a quasi-isomorphism of total complexes.
  When `K.d i₀ (i₀ - 1) = 0`, the identity of `K.X i₀` gives the inclusion of the column;
  `HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDFromEqZero` is the resulting isomorphism, which
  sends the class of a cycle of `K.X i₀` in degree `j` to `(-1) ^ (i₀ * j)` times the class of its
  image under `HomologicalComplex₂.ιTotal`
  (`HomologicalComplex₂.homologyπ_homologyIsoTotalOfAcyclicOfDFromEqZero_hom`); that image is a
  cycle by `HomologicalComplex₂.iCycles_ιTotal_d`.

The conditions on `φ` are those of `mkHomToSingle` and `mkHomFromSingle`. For the identity of
`K.X i₀` they follow from `K.d (i₀ + 1) i₀ = 0`, respectively `K.d i₀ (i₀ - 1) = 0`
(`HomologicalComplex.d_eq_zero_of_d_add_one_eq_zero`,
`HomologicalComplex.d_eq_zero_of_d_sub_one_eq_zero`, both in
`SymplecticGeometry.Algebra.Homology.TotalComplex.DownNat`).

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
/-- If the columns `i ≠ i₀` of `K` are acyclic, a quasi-isomorphism `φ` from the column `i₀` to a
complex `A` with `K.d i i₀ ≫ φ = 0` for all `i` induces a quasi-isomorphism from the total complex
of `K` to that of the double complex whose only column is `A`, in position `i₀`. -/
theorem quasiIso_total_map_mkHomToSingle {A : ChainComplex C ℕ} (φ : K.X i₀ ⟶ A) [QuasiIso φ]
    (hφ : ∀ i, (down ℕ).Rel i i₀ → K.d i i₀ ≫ φ = 0) :
    QuasiIso (total.map (mkHomToSingle φ hφ) (down ℕ)) := by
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
  have := K.quasiIso_total_map_mkHomToSingle i₀ hK (𝟙 _) fun i hi ↦ by
    simp [K.d_eq_zero_of_d_add_one_eq_zero i₀ h i hi]
  homologyMapIso (singleObjXSelf (down ℕ) i₀ (K.X i₀)).symm j ≪≫
    homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j ≪≫
    (asIso (homologyMap (total.map (mkHomToSingle (𝟙 _) fun i hi ↦ by
      simp [K.d_eq_zero_of_d_add_one_eq_zero i₀ h i hi])
      (down ℕ)) (i₀ + j))).symm

/-- The inverse of `homologyIsoTotalOfAcyclicOfDToEqZero` is the map induced in homology by the
projection of `K` onto its column `i₀`, followed by the identification of the homology of the
total complex of that one-column double complex with the homology of the column. -/
lemma homologyIsoTotalOfAcyclicOfDToEqZero_inv (j : ℕ) :
    (K.homologyIsoTotalOfAcyclicOfDToEqZero i₀ hK h j).inv =
      homologyMap (total.map (mkHomToSingle (𝟙 _) fun i hi ↦ by
          simp [K.d_eq_zero_of_d_add_one_eq_zero i₀ h i hi]) (down ℕ))
          (i₀ + j) ≫
        (homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j).inv ≫
          homologyMap (singleObjXSelf (down ℕ) i₀ (K.X i₀)).hom j := by
  simp [homologyIsoTotalOfAcyclicOfDToEqZero]

/-- If `K.d (i₀ + 1) i₀ = 0`, the projection of the total complex of `K` onto its column `i₀`,
placed `i₀` degrees higher: the map of total complexes induced by the projection of `K` onto the
one-column double complex on `K.X i₀`, followed by the inverse of `extendIsoTotalOfIsZero` for that
double complex and by the identification of its column with `K.X i₀`. On the term `(i₀, j)` it is
`(-1) ^ (i₀ * j)` times the identification of the extension in degree `i₀ + j` with `(K.X i₀).X j`
(`ιTotal_totalToExtendOfDToEqZero_f`), and it vanishes on the other columns
(`ιTotal_totalToExtendOfDToEqZero_f_of_ne`). -/
noncomputable def totalToExtendOfDToEqZero :
    K.total (down ℕ) ⟶ (K.X i₀).extend (embeddingDownNatAdd i₀) :=
  total.map (mkHomToSingle (𝟙 _) fun i hi ↦ by
      simp [K.d_eq_zero_of_d_add_one_eq_zero i₀ h i hi]) (down ℕ) ≫
    (extendIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _)).inv ≫
      extendMap (singleObjXSelf (down ℕ) i₀ (K.X i₀)).hom (embeddingDownNatAdd i₀)

lemma totalToExtendOfDToEqZero_def :
    K.totalToExtendOfDToEqZero i₀ h =
      total.map (mkHomToSingle (𝟙 _) fun i hi ↦ by
          simp [K.d_eq_zero_of_d_add_one_eq_zero i₀ h i hi]) (down ℕ) ≫
        (extendIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _)).inv ≫
          extendMap (singleObjXSelf (down ℕ) i₀ (K.X i₀)).hom (embeddingDownNatAdd i₀) :=
  (rfl)

/-- On the term `(i₀, j)`, the projection `totalToExtendOfDToEqZero` is `(-1) ^ (i₀ * j)` times
the identification of the extended column in degree `i₀ + j` with `(K.X i₀).X j`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalToExtendOfDToEqZero_f (j n : ℕ) (hn : i₀ + j = n) :
    K.ιTotal (down ℕ) i₀ j n hn ≫ (K.totalToExtendOfDToEqZero i₀ h).f n =
      ((-1 : ℤˣ) ^ (i₀ * j)) •
        ((K.X i₀).extendXIso (embeddingDownNatAdd i₀) (by simp [← hn, add_comm])).inv := by
  subst hn
  simp only [totalToExtendOfDToEqZero_def, comp_f, ιTotal_map_assoc, mkHomToSingle_f,
    Category.id_comp, ιTotal_extendIsoTotalOfIsZero_inv_f_assoc]
  rw [extendMap_f _ _ (i := j) (by simp [add_comm])]
  simp

/-- On a term `(i, j)` with `i ≠ i₀`, the projection `totalToExtendOfDToEqZero` vanishes. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalToExtendOfDToEqZero_f_of_ne {i : ℕ} (hi : i ≠ i₀) (j n : ℕ) (hn : i + j = n) :
    K.ιTotal (down ℕ) i j n hn ≫ (K.totalToExtendOfDToEqZero i₀ h).f n = 0 := by
  simp [totalToExtendOfDToEqZero_def, (isZero_single_obj_X _ _ _ _ hi).eq_of_tgt
    ((mkHomToSingle (𝟙 (K.X i₀)) _).f i) 0]

/-- The inverse of `homologyIsoTotalOfAcyclicOfDToEqZero` is the map induced in homology by the
projection `totalToExtendOfDToEqZero`, followed by Mathlib's identification
`HomologicalComplex.extendHomologyIso` of the homology of the extended column with that of
`K.X i₀`. -/
lemma homologyIsoTotalOfAcyclicOfDToEqZero_inv_eq (j : ℕ) :
    (K.homologyIsoTotalOfAcyclicOfDToEqZero i₀ hK h j).inv =
      homologyMap (K.totalToExtendOfDToEqZero i₀ h) (i₀ + j) ≫
        ((K.X i₀).extendHomologyIso (embeddingDownNatAdd i₀) (by simp [add_comm])).hom := by
  rw [homologyIsoTotalOfAcyclicOfDToEqZero_inv, totalToExtendOfDToEqZero_def, homologyMap_comp,
    homologyMap_comp, Category.assoc, Category.assoc, extendHomologyIso_hom_naturality]
  congr 1
  rw [← Category.assoc]
  congr 1
  refine Iso.inv_ext ?_
  rw [homologyIsoTotalOfIsZero_hom, Category.assoc, ← homologyMap_comp_assoc, Iso.hom_inv_id,
    homologyMap_id, Category.id_comp, Iso.inv_hom_id]

end ToSingle

section FromSingle

variable (h : K.d i₀ (i₀ - 1) = 0)

include hK in
/-- If the columns `i ≠ i₀` of `K` are acyclic, a quasi-isomorphism `φ` from a complex `A` to the
column `i₀` with `φ ≫ K.d i₀ k = 0` for all `k` induces a quasi-isomorphism from the total complex
of the double complex whose only column is `A`, in position `i₀`, to that of `K`. -/
theorem quasiIso_total_map_mkHomFromSingle {A : ChainComplex C ℕ} (φ : A ⟶ K.X i₀)
    [QuasiIso φ] (hφ : ∀ k, (down ℕ).Rel i₀ k → φ ≫ K.d i₀ k = 0) :
    QuasiIso (total.map (mkHomFromSingle φ hφ) (down ℕ)) := by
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
  have := K.quasiIso_total_map_mkHomFromSingle i₀ hK (𝟙 _) fun k hk ↦ by
    simp [K.d_eq_zero_of_d_sub_one_eq_zero i₀ h k hk]
  homologyMapIso (singleObjXSelf (down ℕ) i₀ (K.X i₀)).symm j ≪≫
    homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j ≪≫
    asIso (homologyMap (total.map (mkHomFromSingle (𝟙 _) fun k hk ↦ by
      simp [K.d_eq_zero_of_d_sub_one_eq_zero i₀ h k hk]) (down ℕ)) (i₀ + j))

/-- The isomorphism `homologyIsoTotalOfAcyclicOfDFromEqZero` is the identification of the
homology of the column `i₀` with that of the total complex of the one-column double complex,
followed by the map induced in homology by the inclusion of that double complex into `K`. -/
lemma homologyIsoTotalOfAcyclicOfDFromEqZero_hom (j : ℕ) :
    (K.homologyIsoTotalOfAcyclicOfDFromEqZero i₀ hK h j).hom =
      homologyMap (singleObjXSelf (down ℕ) i₀ (K.X i₀)).inv j ≫
        (homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j).hom ≫
          homologyMap (total.map (mkHomFromSingle (𝟙 _) fun k hk ↦ by
            simp [K.d_eq_zero_of_d_sub_one_eq_zero i₀ h k hk]) (down ℕ))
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
        (by rw [Category.assoc, K.iCycles_ιTotal_d i₀ h j _ _ rfl]) ≫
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
