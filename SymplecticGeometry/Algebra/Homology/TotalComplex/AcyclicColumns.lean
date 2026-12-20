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
  `K.d (i₀ + 1) i₀ = 0`, the identity of `K.X i₀` gives the projection
  `HomologicalComplex.toSingleOfDToEqZero` of `K` onto its column `i₀`, which induces a
  quasi-isomorphism of total complexes
  (`HomologicalComplex₂.quasiIso_total_map_toSingleOfDToEqZero`);
  `HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero` is the resulting isomorphism
  from the homology of `K.X i₀` in degree `j` to that of the total complex in degree
  `n = i₀ + j`.
* `HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero_inv_eq`: the inverse of
  `homologyIsoTotalOfAcyclicOfDToEqZero` is the map induced in homology by the projection
  `HomologicalComplex₂.totalToExtendOfDToEqZero` of the total complex onto the column `i₀`
  (defined in `SymplecticGeometry.Algebra.Homology.TotalComplex.DownNat`), followed by Mathlib's
  `HomologicalComplex.extendHomologyIso`.
* `HomologicalComplex₂.quasiIso_total_map_mkHomFromSingle`: dually, a quasi-isomorphism `φ`
  from `A` to the column `i₀` with `φ ≫ K.d i₀ k = 0` for all `k` defines a map to `K`
  (`HomologicalComplex.mkHomFromSingle`) which induces a quasi-isomorphism of total complexes.
  When `K.d i₀ (i₀ - 1) = 0`, the identity of `K.X i₀` gives the inclusion
  `HomologicalComplex.fromSingleOfDFromEqZero` of the column `i₀` into `K`, which induces a
  quasi-isomorphism of total complexes
  (`HomologicalComplex₂.quasiIso_total_map_fromSingleOfDFromEqZero`);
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

include hK in
/-- If `K.d (i₀ + 1) i₀ = 0` and the columns `i ≠ i₀` of `K` are acyclic, the projection
`toSingleOfDToEqZero` of `K` onto its column `i₀` induces a quasi-isomorphism of total
complexes. -/
theorem quasiIso_total_map_toSingleOfDToEqZero :
    QuasiIso (total.map (K.toSingleOfDToEqZero i₀ h) (down ℕ)) := by
  rw [toSingleOfDToEqZero_def]
  exact K.quasiIso_total_map_mkHomToSingle i₀ hK _ _

/-- If `K.d (i₀ + 1) i₀ = 0` and the columns `i ≠ i₀` of `K` are acyclic, the homology of the
column `i₀` in degree `j` is the homology of the total complex of `K` in degree `n = i₀ + j`. Its
inverse is induced by the projection of `K` onto its column `i₀`
(`homologyIsoTotalOfAcyclicOfDToEqZero_inv`). -/
noncomputable def homologyIsoTotalOfAcyclicOfDToEqZero (j n : ℕ) (hn : i₀ + j = n) :
    (K.X i₀).homology j ≅ (K.total (down ℕ)).homology n :=
  have := K.quasiIso_total_map_toSingleOfDToEqZero i₀ hK h
  homologyMapIso (singleObjXSelf (down ℕ) i₀ (K.X i₀)).symm j ≪≫
    homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j n hn ≪≫
    (asIso (homologyMap (total.map (K.toSingleOfDToEqZero i₀ h) (down ℕ)) n)).symm

/-- The inverse of `homologyIsoTotalOfAcyclicOfDToEqZero` is the map induced in homology by the
projection of `K` onto its column `i₀`, followed by the identification of the homology of the
total complex of that one-column double complex with the homology of the column. -/
lemma homologyIsoTotalOfAcyclicOfDToEqZero_inv (j n : ℕ) (hn : i₀ + j = n) :
    (K.homologyIsoTotalOfAcyclicOfDToEqZero i₀ hK h j n hn).inv =
      homologyMap (total.map (K.toSingleOfDToEqZero i₀ h) (down ℕ)) n ≫
        (homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j n hn).inv ≫
          homologyMap (singleObjXSelf (down ℕ) i₀ (K.X i₀)).hom j := by
  simp [homologyIsoTotalOfAcyclicOfDToEqZero]

/-- The inverse of `homologyIsoTotalOfAcyclicOfDToEqZero` is the map induced in homology by the
projection `totalToExtendOfDToEqZero`, followed by Mathlib's identification
`HomologicalComplex.extendHomologyIso` of the homology of the extended column with that of
`K.X i₀`. -/
lemma homologyIsoTotalOfAcyclicOfDToEqZero_inv_eq (j n : ℕ) (hn : i₀ + j = n) :
    (K.homologyIsoTotalOfAcyclicOfDToEqZero i₀ hK h j n hn).inv =
      homologyMap (K.totalToExtendOfDToEqZero i₀ h) n ≫
        ((K.X i₀).extendHomologyIso (embeddingDownNatAdd i₀) (by simp [← hn, add_comm])).hom := by
  rw [homologyIsoTotalOfAcyclicOfDToEqZero_inv, totalToExtendOfDToEqZero_eq, homologyMap_comp,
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

include hK in
/-- If `K.d i₀ (i₀ - 1) = 0` and the columns `i ≠ i₀` of `K` are acyclic, the inclusion
`fromSingleOfDFromEqZero` of the column `i₀` into `K` induces a quasi-isomorphism of total
complexes. -/
theorem quasiIso_total_map_fromSingleOfDFromEqZero :
    QuasiIso (total.map (K.fromSingleOfDFromEqZero i₀ h) (down ℕ)) := by
  rw [fromSingleOfDFromEqZero_def]
  exact K.quasiIso_total_map_mkHomFromSingle i₀ hK _ _

/-- If `K.d i₀ (i₀ - 1) = 0` and the columns `i ≠ i₀` of `K` are acyclic, the homology of the
column `i₀` in degree `j` is the homology of the total complex of `K` in degree `n = i₀ + j`, by
the map that the inclusion of the column `i₀` into `K` induces
(`homologyIsoTotalOfAcyclicOfDFromEqZero_hom`,
`homologyπ_homologyIsoTotalOfAcyclicOfDFromEqZero_hom`). -/
noncomputable def homologyIsoTotalOfAcyclicOfDFromEqZero (j n : ℕ) (hn : i₀ + j = n) :
    (K.X i₀).homology j ≅ (K.total (down ℕ)).homology n :=
  have := K.quasiIso_total_map_fromSingleOfDFromEqZero i₀ hK h
  homologyMapIso (singleObjXSelf (down ℕ) i₀ (K.X i₀)).symm j ≪≫
    homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j n hn ≪≫
    asIso (homologyMap (total.map (K.fromSingleOfDFromEqZero i₀ h) (down ℕ)) n)

/-- The isomorphism `homologyIsoTotalOfAcyclicOfDFromEqZero` is the identification of the
homology of the column `i₀` with that of the total complex of the one-column double complex,
followed by the map induced in homology by the inclusion `fromSingleOfDFromEqZero` of that double
complex into `K`. -/
lemma homologyIsoTotalOfAcyclicOfDFromEqZero_hom (j n : ℕ) (hn : i₀ + j = n) :
    (K.homologyIsoTotalOfAcyclicOfDFromEqZero i₀ hK h j n hn).hom =
      homologyMap (singleObjXSelf (down ℕ) i₀ (K.X i₀)).inv j ≫
        (homologyIsoTotalOfIsZero _ i₀ (fun _ ↦ isZero_single_obj_X _ _ _ _) j n hn).hom ≫
          homologyMap (total.map (K.fromSingleOfDFromEqZero i₀ h) (down ℕ)) n := by
  simp [homologyIsoTotalOfAcyclicOfDFromEqZero]

/-- The isomorphism `homologyIsoTotalOfAcyclicOfDFromEqZero` sends the class of a cycle of the
column `i₀` in degree `j` to `(-1) ^ (i₀ * j)` times the class of its image under the inclusion of
the term `(i₀, j)` into the total complex. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyIsoTotalOfAcyclicOfDFromEqZero_hom (j n : ℕ) (hn : i₀ + j = n) :
    (K.X i₀).homologyπ j ≫ (K.homologyIsoTotalOfAcyclicOfDFromEqZero i₀ hK h j n hn).hom =
      ((-1 : ℤˣ) ^ (i₀ * j)) • ((K.total (down ℕ)).liftCycles
        ((K.X i₀).iCycles j ≫ K.ιTotal (down ℕ) i₀ j n hn) _ rfl
        (by rw [Category.assoc, K.iCycles_ιTotal_d i₀ h j _ _ hn]) ≫
          (K.total (down ℕ)).homologyπ n) := by
  subst hn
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
