/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.Algebra.Homology.TotalComplex.UpInt
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
import Mathlib.Tactic.Ring
import SymplecticGeometry.Algebra.Homology.TotalComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Totals of bicomplexes commute with extension along embeddings

Let `K` be a bicomplex over complex shapes `c₁` and `c₂`, and let `e₁ : c₁.Embedding c₁'` and
`e₂ : c₂.Embedding c₂'` be embeddings of complex shapes. Extending every column of `K` along `e₂`
and then the complex of columns along `e₁` gives a bicomplex over `c₁'` and `c₂'`
(`HomologicalComplex₂.extendFunctor`), whose term in bidegree `(e₁.f i, e₂.f j)` is `(K.X i).X j`
(`HomologicalComplex₂.extendFunctorObjXXIso`) and whose other terms are zero.

Given total complex shapes `c₁₂` for `c₁, c₂` and `c₁₂'` for `c₁', c₂'`, and an embedding
`e₁₂ : c₁₂.Embedding c₁₂'`, the total complex of the extension of `K` is the extension along `e₁₂`
of the total complex of `K` (`HomologicalComplex₂.totalExtendIso`), as soon as `π` maps images to
images and the signs agree on images (`ComplexShape.Embedding.AreTotalCompatible`). No
hypothesis of the kind `ComplexShape.Embedding.IsRelIff` is needed.

## Signs

The signs `ε₂` need not agree on the images: they may differ by a factor `t j₁ / t j` along a
vertical differential from row `j` to row `j₁`, for a family of units `t : ι₂ → ℤˣ`, and then the
isomorphism multiplies the summand in bidegree `(i, j)` by `(t j)⁻¹`. This is needed for the
embeddings `ComplexShape.embeddingUpIntLE` of `down ℕ` into `up ℤ`: the sign `ε₂` of `down ℕ` in
bidegree `(i, j)` is `(-1) ^ i`, while that of `up ℤ` in bidegree `(N - i, M - j)` is
`(N - i).negOnePow`, so for odd `N` they differ, and
`ComplexShape.areTotalCompatible_embeddingUpIntLE` takes `t j = (N * j).negOnePow`.

## Main definitions

* `HomologicalComplex₂.extendFunctor`: the extension of bicomplexes along two embeddings.
* `ComplexShape.Embedding.AreTotalCompatible`: compatibility of three embeddings with total
  complex shapes, up to signs.
* `HomologicalComplex₂.totalExtendIso`: the isomorphism
  `(K.total c₁₂).extend e₁₂ ≅ ((extendFunctor C e₁ e₂).obj K).total c₁₂'`.
* `HomologicalComplex₂.extendColumnMap`: a morphism `E ⟶ K.X i` to a column of `K`, extended to a
  morphism from `E.extend e₂` to a column of the extension of `K`.

## Main results

* `HomologicalComplex₂.hasTotal_extendFunctor_obj`: the extension of `K` has a total complex if
  `K` has one; `HomologicalComplex₂.hasTotal_extendFunctor_obj_embeddingUpIntLE` is the instance
  for the embeddings `ComplexShape.embeddingUpIntLE`, and
  `HomologicalComplex₂.hasTotal_extendFunctor_obj_embeddingUpNat` the one for
  `ComplexShape.embeddingUpNat`.
* `HomologicalComplex₂.ιTotal_extendXIso_inv_totalExtendIso_hom_f`,
  `HomologicalComplex₂.ιTotal_totalExtendIso_inv_f`: the isomorphism on summands.
* `HomologicalComplex₂.totalExtendIso_hom_naturality`: its naturality in `K`.
* `HomologicalComplex₂.extendFunctor_obj_flipFunctor_obj_restriction_eq_stupidTrunc`:
  extending the flip of a bicomplex whose inner complexes are restricted along `e₁` gives a
  stupid truncation (`HomologicalComplex.stupidTrunc`).

## Cochain bicomplexes indexed by `ℕ`

For the embedding `ComplexShape.embeddingUpNat` of `up ℕ` into `up ℤ`, the signs of the total
complex shapes of `up ℕ` (Tau Ceti's `ComplexShape.ε_up_ℕ`) and of `up ℤ` agree, so
`ComplexShape.areTotalCompatible_embeddingUpNat` takes `t = 1`, and `totalExtendIso` then
identifies the extension to `ℤ` of the total complex of a first-quadrant cochain bicomplex with
the total complex over `up ℤ` of its extension, with no signs on the summands.
`HomologicalComplex₂.extendMap_totalCoaugmentation_comp_totalExtendIso_hom` shows that it carries
the extension of Tau Ceti's `HomologicalComplex₂.totalCoaugmentation` to
`HomologicalComplex₂.totalCoaugmentationUpInt` of the extended coaugmentation.

## References

The constructions are those of Joël Riou's Mathlib files `Mathlib.Algebra.Homology.TotalComplex`
and `Mathlib.Algebra.Homology.Embedding.Extend`.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  {ι₁ ι₂ ι₁' ι₂' : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
  {c₁' : ComplexShape ι₁'} {c₂' : ComplexShape ι₂'}

section Extend

variable (C) (e₁ : c₁.Embedding c₁') (e₂ : c₂.Embedding c₂')

/-- The extension of bicomplexes along embeddings `e₁ : c₁.Embedding c₁'` and
`e₂ : c₂.Embedding c₂'` of both complex shapes: each column is extended along `e₂`, and then
the resulting complex of columns is extended along `e₁`. Its term in bidegree `(e₁.f i, e₂.f j)`
is `(K.X i).X j` (`HomologicalComplex₂.extendFunctorObjXXIso`), and its other terms are zero. -/
@[expose, simps! obj map]
def extendFunctor : HomologicalComplex₂ C c₁ c₂ ⥤ HomologicalComplex₂ C c₁' c₂' :=
  (e₂.extendFunctor C).mapHomologicalComplex c₁ ⋙ e₁.extendFunctor (HomologicalComplex C c₂')

variable {C}

variable {e₁ e₂} (K L : HomologicalComplex₂ C c₁ c₂)

/-- The term of the extension of a bicomplex in bidegree `(e₁.f i, e₂.f j)` is `(K.X i).X j`. -/
def extendFunctorObjXXIso {i : ι₁} {j : ι₂} {i' : ι₁'} {j' : ι₂'} (hi : e₁.f i = i')
    (hj : e₂.f j = j') : (((extendFunctor C e₁ e₂).obj K).X i').X j' ≅ (K.X i).X j :=
  HomologicalComplex.Hom.isoApp
      ((((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K).extendXIso e₁ hi) j' ≪≫
    (K.X i).extendXIso e₂ hj

lemma extendFunctorObjXXIso_hom {i : ι₁} {j : ι₂} {i' : ι₁'} {j' : ι₂'} (hi : e₁.f i = i')
    (hj : e₂.f j = j') :
    (K.extendFunctorObjXXIso hi hj).hom =
      ((((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K).extendXIso e₁ hi).hom.f j' ≫
        ((K.X i).extendXIso e₂ hj).hom :=
  (rfl)

lemma extendFunctorObjXXIso_inv {i : ι₁} {j : ι₂} {i' : ι₁'} {j' : ι₂'} (hi : e₁.f i = i')
    (hj : e₂.f j = j') :
    (K.extendFunctorObjXXIso hi hj).inv =
      ((K.X i).extendXIso e₂ hj).inv ≫
        ((((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K).extendXIso e₁ hi).inv.f j' :=
  (rfl)

/-- The term of the extension of a bicomplex `K` in bidegree `(e₁.f i, e₂.f j)`, reached through
the extension along `e₁` of a map `φ` to the complex of the columns of `K` extended along `e₂`: on
the term of bidegree `(i, e₂.f j)` it is the component of `φ` followed by `extendXIso` of the
column `K.X i`. -/
lemma extendXIso_inv_f_extendMap_f_f_extendFunctorObjXXIso_hom
    {L : HomologicalComplex₂ C c₁ c₂'}
    (φ : L ⟶ ((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K) {i : ι₁} {j : ι₂} {i' : ι₁'}
    {j' : ι₂'} (hi : e₁.f i = i') (hj : e₂.f j = j') :
    (L.extendXIso e₁ hi).inv.f j' ≫ ((HomologicalComplex.extendMap φ e₁).f i').f j' ≫
        (K.extendFunctorObjXXIso hi hj).hom =
      (φ.f i).f j' ≫ ((K.X i).extendXIso e₂ hj).hom := by
  rw [HomologicalComplex.extendMap_f _ _ hi, extendFunctorObjXXIso_hom]
  simp only [HomologicalComplex.comp_f, Category.assoc, HomologicalComplex.inv_hom_id_f_assoc]

/-- `HomologicalComplex₂.extendXIso_inv_f_extendMap_f_f_extendFunctorObjXXIso_hom` followed by a
further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ h` on the left side.
lemma extendXIso_inv_f_extendMap_f_f_extendFunctorObjXXIso_hom_assoc
    {L : HomologicalComplex₂ C c₁ c₂'}
    (φ : L ⟶ ((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K) {i : ι₁} {j : ι₂} {i' : ι₁'}
    {j' : ι₂'} (hi : e₁.f i = i') (hj : e₂.f j = j') {Z : C} (h : _ ⟶ Z) :
    (L.extendXIso e₁ hi).inv.f j' ≫ ((HomologicalComplex.extendMap φ e₁).f i').f j' ≫
        (K.extendFunctorObjXXIso hi hj).hom ≫ h =
      (φ.f i).f j' ≫ ((K.X i).extendXIso e₂ hj).hom ≫ h :=
  (whisker_eq _ (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (extendXIso_inv_f_extendMap_f_f_extendFunctorObjXXIso_hom K φ hi hj) h).trans
      (Category.assoc _ _ _)

lemma isZero_extendFunctor_obj_X_X_of_fst (i' : ι₁') (hi : ∀ i, e₁.f i ≠ i') (j' : ι₂') :
    IsZero ((((extendFunctor C e₁ e₂).obj K).X i').X j') :=
  ((HomologicalComplex.eval _ _ j').map_isZero
    ((((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K).isZero_extend_X e₁ i' hi))

lemma isZero_extendFunctor_obj_X_X_of_snd (i' : ι₁') (j' : ι₂') (hj : ∀ j, e₂.f j ≠ j') :
    IsZero ((((extendFunctor C e₁ e₂).obj K).X i').X j') := by
  by_cases hi : ∃ i, e₁.f i = i'
  · obtain ⟨i, hi⟩ := hi
    exact ((K.X i).isZero_extend_X e₂ j' hj).of_iso
      ((HomologicalComplex.eval _ _ j').mapIso
        ((((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K).extendXIso e₁ hi))
  · exact K.isZero_extendFunctor_obj_X_X_of_fst i' (fun i h ↦ hi ⟨i, h⟩) j'

variable {K L}

@[reassoc]
lemma extendFunctorObjXXIso_hom_naturality (φ : K ⟶ L) {i : ι₁} {j : ι₂} {i' : ι₁'} {j' : ι₂'}
    (hi : e₁.f i = i') (hj : e₂.f j = j') :
    (((extendFunctor C e₁ e₂).map φ).f i').f j' ≫ (L.extendFunctorObjXXIso hi hj).hom =
      (K.extendFunctorObjXXIso hi hj).hom ≫ (φ.f i).f j := by
  unfold extendFunctor
  dsimp only [Functor.comp_obj, Functor.comp_map, ComplexShape.Embedding.extendFunctor_obj,
    ComplexShape.Embedding.extendFunctor_map]
  rw [extendFunctorObjXXIso_hom, extendFunctorObjXXIso_hom]
  rw [HomologicalComplex.extendMap_f _ e₁ hi]
  simp only [HomologicalComplex.comp_f, Category.assoc, Functor.mapHomologicalComplex_map_f,
    ComplexShape.Embedding.extendFunctor_map]
  simp [HomologicalComplex.extendMap_f _ e₂ hj]

variable (K)

/-- The horizontal differential of the extension of a bicomplex, between terms in the images
of the embeddings, is that of `K`. -/
@[reassoc]
lemma extendFunctorObjXXIso_inv_d_f {i i₁ : ι₁} {j : ι₂} {i' i₁' : ι₁'} {j' : ι₂'}
    (hi : e₁.f i = i') (hi₁ : e₁.f i₁ = i₁') (hj : e₂.f j = j') :
    (K.extendFunctorObjXXIso hi hj).inv ≫ (((extendFunctor C e₁ e₂).obj K).d i' i₁').f j' =
      (K.d i i₁).f j ≫ (K.extendFunctorObjXXIso hi₁ hj).inv := by
  unfold extendFunctor
  dsimp only [Functor.comp_obj, Functor.comp_map, ComplexShape.Embedding.extendFunctor_obj,
    ComplexShape.Embedding.extendFunctor_map]
  rw [extendFunctorObjXXIso_inv, extendFunctorObjXXIso_inv]
  rw [HomologicalComplex.extend_d_eq _ e₁ hi hi₁]
  simp only [HomologicalComplex.comp_f, Category.assoc, Functor.mapHomologicalComplex_obj_d,
    ComplexShape.Embedding.extendFunctor_map]
  rw [HomologicalComplex.inv_hom_id_f_assoc, HomologicalComplex.extendMap_f _ e₂ hj]
  simp

/-- The vertical differential of the extension of a bicomplex, between terms in the images
of the embeddings, is that of `K`. -/
@[reassoc]
lemma extendFunctorObjXXIso_inv_X_d {i : ι₁} {j j₁ : ι₂} {i' : ι₁'} {j' j₁' : ι₂'}
    (hi : e₁.f i = i') (hj : e₂.f j = j') (hj₁ : e₂.f j₁ = j₁') :
    (K.extendFunctorObjXXIso hi hj).inv ≫ (((extendFunctor C e₁ e₂).obj K).X i').d j' j₁' =
      (K.X i).d j j₁ ≫ (K.extendFunctorObjXXIso hi hj₁).inv := by
  unfold extendFunctor
  dsimp only [Functor.comp_obj, Functor.comp_map, ComplexShape.Embedding.extendFunctor_obj,
    ComplexShape.Embedding.extendFunctor_map]
  rw [extendFunctorObjXXIso_inv, extendFunctorObjXXIso_inv]
  rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, ← Category.assoc]
  congr 1
  simp [HomologicalComplex.extend_d_eq _ e₂ hj hj₁]

@[reassoc]
lemma extendFunctorObjXXIso_inv_naturality (φ : K ⟶ L) {i : ι₁} {j : ι₂} {i' : ι₁'}
    {j' : ι₂'} (hi : e₁.f i = i') (hj : e₂.f j = j') :
    (K.extendFunctorObjXXIso hi hj).inv ≫ (((extendFunctor C e₁ e₂).map φ).f i').f j' =
      (φ.f i).f j ≫ (L.extendFunctorObjXXIso hi hj).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, extendFunctorObjXXIso_hom_naturality]

/-- The horizontal differential of the extension of a bicomplex vanishes on the columns
`e₁.f i` such that `K` has no horizontal differential out of the column `i`. -/
lemma extendFunctor_obj_d_eq_zero {i : ι₁} {i' : ι₁'} (hi : e₁.f i = i')
    (hr : ¬ c₁.Rel i (c₁.next i)) (i₁' : ι₁') :
    ((extendFunctor C e₁ e₂).obj K).d i' i₁' = 0 := by
  unfold extendFunctor
  dsimp only [Functor.comp_obj, Functor.comp_map, ComplexShape.Embedding.extendFunctor_obj,
    ComplexShape.Embedding.extendFunctor_map]
  exact HomologicalComplex.extend_d_from_eq_zero _ e₁ i' i₁' i hi hr

/-- The vertical differential of the extension of a bicomplex vanishes on the terms
`(e₁.f i, e₂.f j)` such that `K` has no vertical differential out of the row `j`. -/
lemma extendFunctor_obj_X_d_eq_zero {i : ι₁} {j : ι₂} {i' : ι₁'} {j' : ι₂'} (hi : e₁.f i = i')
    (hj : e₂.f j = j') (hr : ¬ c₂.Rel j (c₂.next j)) (j₁' : ι₂') :
    (((extendFunctor C e₁ e₂).obj K).X i').d j' j₁' = 0 := by
  unfold extendFunctor
  dsimp only [Functor.comp_obj, Functor.comp_map, ComplexShape.Embedding.extendFunctor_obj,
    ComplexShape.Embedding.extendFunctor_map]
  rw [← cancel_epi (((((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K).extendXIso e₁
    hi).inv.f j'), comp_zero, HomologicalComplex.Hom.comm]
  dsimp only [Functor.mapHomologicalComplex_obj_X, ComplexShape.Embedding.extendFunctor_obj]
  rw [HomologicalComplex.extend_d_from_eq_zero _ e₂ j' j₁' j hj hr, zero_comp]

variable (e₁ e₂) in
/-- Restricting the inner complexes of a bicomplex `K` along `e₁`, flipping, and extending along
`e₁` and `e₂` gives the stupid truncation along `e₁` of the flip of `K` with its columns extended
along `e₂`. Both sides are, by definition, the same bicomplex. -/
lemma extendFunctor_obj_flipFunctor_obj_restriction_eq_stupidTrunc [e₁.IsRelIff]
    (K : HomologicalComplex₂ C c₂ c₁') :
    (extendFunctor C e₁ e₂).obj ((flipFunctor C _ _).obj
        (((e₁.restrictionFunctor C).mapHomologicalComplex c₂).obj K)) =
      (((e₂.extendFunctor C).mapHomologicalComplex c₁').obj
        ((flipFunctor C _ _).obj K)).stupidTrunc e₁ :=
  rfl

section ColumnMap

variable {K} {E : HomologicalComplex C c₂}

variable (e₁ e₂) in
/-- A morphism `φ : E ⟶ K.X i` to a column of a bicomplex `K` gives, after extension along `e₂`,
a morphism from `E.extend e₂` to the column `e₁.f i` of the extension of `K`. -/
def extendColumnMap {i : ι₁} {i' : ι₁'} (hi : e₁.f i = i') (φ : E ⟶ K.X i) :
    E.extend e₂ ⟶ ((extendFunctor C e₁ e₂).obj K).X i' :=
  HomologicalComplex.extendMap φ e₂ ≫
    ((((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K).extendXIso e₁ hi).inv

lemma extendColumnMap_def {i : ι₁} {i' : ι₁'} (hi : e₁.f i = i') (φ : E ⟶ K.X i) :
    extendColumnMap e₁ e₂ hi φ =
      HomologicalComplex.extendMap φ e₂ ≫
        ((((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K).extendXIso e₁ hi).inv :=
  (rfl)

/-- In degree `e₂.f j`, the extension of a morphism to a column is its component in degree `j`. -/
@[reassoc]
lemma extendXIso_inv_extendColumnMap_f {i : ι₁} {i' : ι₁'} (hi : e₁.f i = i') (φ : E ⟶ K.X i)
    {j : ι₂} {j' : ι₂'} (hj : e₂.f j = j') :
    (E.extendXIso e₂ hj).inv ≫ (extendColumnMap e₁ e₂ hi φ).f j' =
      φ.f j ≫ (K.extendFunctorObjXXIso hi hj).inv := by
  rw [extendFunctorObjXXIso_inv, extendColumnMap_def, HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ _ hj, Category.assoc]
  exact (Iso.inv_hom_id_assoc (E.extendXIso e₂ hj) _).trans (Category.assoc _ _ _)

@[simp]
lemma extendColumnMap_zero {i : ι₁} {i' : ι₁'} (hi : e₁.f i = i') :
    extendColumnMap e₁ e₂ hi (0 : E ⟶ K.X i) = 0 := by
  ext j'
  by_cases hj : ∃ j, e₂.f j = j'
  · obtain ⟨j, hj⟩ := hj
    rw [← cancel_epi (E.extendXIso e₂ hj).inv, extendXIso_inv_extendColumnMap_f]
    simp
  · exact (E.isZero_extend_X e₂ j' (fun j h ↦ hj ⟨j, h⟩)).eq_of_src _ _

/-- The extension of a morphism to a column, followed by the horizontal differential of the
extension of `K`, is the extension of the morphism followed by the horizontal differential
of `K`. -/
@[reassoc]
lemma extendColumnMap_comp_d {i i₁ : ι₁} {i' i₁' : ι₁'} (hi : e₁.f i = i') (hi₁ : e₁.f i₁ = i₁')
    (φ : E ⟶ K.X i) :
    extendColumnMap e₁ e₂ hi φ ≫ ((extendFunctor C e₁ e₂).obj K).d i' i₁' =
      extendColumnMap e₁ e₂ hi₁ (φ ≫ K.d i i₁) := by
  ext j'
  by_cases hj : ∃ j, e₂.f j = j'
  · obtain ⟨j, hj⟩ := hj
    rw [← cancel_epi (E.extendXIso e₂ hj).inv, HomologicalComplex.comp_f,
      extendXIso_inv_extendColumnMap_f_assoc, extendFunctorObjXXIso_inv_d_f _ hi hi₁,
      extendXIso_inv_extendColumnMap_f, HomologicalComplex.comp_f, Category.assoc]
  · exact (E.isZero_extend_X e₂ j' (fun j h ↦ hj ⟨j, h⟩)).eq_of_src _ _

/-- The extension of a morphism to a column that the horizontal differential of `K` kills is
killed by the horizontal differential of the extension of `K`. -/
lemma extendColumnMap_comp_d_eq_zero {i i₁ : ι₁} {i' i₁' : ι₁'} (hi : e₁.f i = i')
    (hi₁ : e₁.f i₁ = i₁') (φ : E ⟶ K.X i) (hφ : φ ≫ K.d i i₁ = 0) :
    extendColumnMap e₁ e₂ hi φ ≫ ((extendFunctor C e₁ e₂).obj K).d i' i₁' = 0 := by
  rw [extendColumnMap_comp_d hi hi₁, hφ, extendColumnMap_zero]

end ColumnMap

end Extend

section Total

variable {ι₁₂ ι₁₂' : Type*} {c₁₂ : ComplexShape ι₁₂} {c₁₂' : ComplexShape ι₁₂'}
  [TotalComplexShape c₁ c₂ c₁₂] [TotalComplexShape c₁' c₂' c₁₂']

/-- Embeddings `e₁`, `e₂`, `e₁₂` of the shapes of two total complex shapes are compatible with
the signs `t : ι₂ → ℤˣ` if `π` maps the images of `e₁` and `e₂` to the image of `e₁₂` as `π`
does, the signs `ε₁` agree on the images where `c₁` has a relation, and the signs `ε₂` agree on
them up to the factor `t`: `ε₂ (e₁.f i, e₂.f j) * t j₁ = t j * ε₂ (i, j)` when
`c₂.Rel j j₁`. Then multiplying the summand of a bicomplex in bidegree `(i, j)` by `(t j)⁻¹`
identifies the extension of its total complex with the total complex of its extension
(`HomologicalComplex₂.totalExtendIso`). -/
structure _root_.ComplexShape.Embedding.AreTotalCompatible (e₁ : c₁.Embedding c₁')
    (e₂ : c₂.Embedding c₂') (e₁₂ : c₁₂.Embedding c₁₂') (t : ι₂ → ℤˣ) : Prop where
  π_f_f (i : ι₁) (j : ι₂) :
    ComplexShape.π c₁' c₂' c₁₂' (e₁.f i, e₂.f j) = e₁₂.f (ComplexShape.π c₁ c₂ c₁₂ (i, j))
  ε₁_f_f {i i₁ : ι₁} (_ : c₁.Rel i i₁) (j : ι₂) :
    ComplexShape.ε₁ c₁' c₂' c₁₂' (e₁.f i, e₂.f j) = ComplexShape.ε₁ c₁ c₂ c₁₂ (i, j)
  ε₂_f_f (i : ι₁) {j j₁ : ι₂} (_ : c₂.Rel j j₁) :
    ComplexShape.ε₂ c₁' c₂' c₁₂' (e₁.f i, e₂.f j) * t j₁ = t j * ComplexShape.ε₂ c₁ c₂ c₁₂ (i, j)

variable {e₁ : c₁.Embedding c₁'} {e₂ : c₂.Embedding c₂'} {e₁₂ : c₁₂.Embedding c₁₂'}
  {t : ι₂ → ℤˣ} (h : e₁.AreTotalCompatible e₂ e₁₂ t)
  (K L : HomologicalComplex₂ C c₁ c₂)

include h in
lemma isZero_extendFunctor_obj_X_X_of_π (i' : ι₁') (j' : ι₂')
    (hk : ∀ n, ComplexShape.π c₁' c₂' c₁₂' (i', j') ≠ e₁₂.f n) :
    IsZero ((((extendFunctor C e₁ e₂).obj K).X i').X j') := by
  by_cases hi : ∃ i, e₁.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    by_cases hj : ∃ j, e₂.f j = j'
    · obtain ⟨j, rfl⟩ := hj
      exact (hk _ (h.π_f_f i j)).elim
    · exact K.isZero_extendFunctor_obj_X_X_of_snd _ _ (fun j hj' ↦ hj ⟨j, hj'⟩)
  · exact K.isZero_extendFunctor_obj_X_X_of_fst _ (fun i hi' ↦ hi ⟨i, hi'⟩) _

include h in
/-- For compatible embeddings, a bidegree `(i, j)` whose image lies in total degree `e₁₂.f n` lies
in total degree `n`. -/
lemma _root_.ComplexShape.Embedding.AreTotalCompatible.π_eq {i : ι₁} {j : ι₂} {n : ι₁₂}
    {n' : ι₁₂'} (hn : e₁₂.f n = n')
    (hk : ComplexShape.π c₁' c₂' c₁₂' (e₁.f i, e₂.f j) = n') :
    ComplexShape.π c₁ c₂ c₁₂ (i, j) = n :=
  e₁₂.injective_f (by rw [← h.π_f_f, hk, hn])

variable [DecidableEq ι₁₂] [K.HasTotal c₁₂]

open Classical in
/-- The cofan exhibiting `(K.total c₁₂).X n` as the coproduct of the terms of the extension of
`K` in the total degree `e₁₂.f n`: the summand in bidegree `(e₁.f i, e₂.f j)` is sent by `t j`
times the inclusion of the summand `(K.X i).X j`, and the other summands, which are zero, by
zero. -/
@[expose, implicit_reducible] def totalExtendCofan {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n') :
    ((extendFunctor C e₁ e₂).obj K).toGradedObject.CofanMapObjFun
      (ComplexShape.π c₁' c₂' c₁₂') n' :=
  Cofan.mk ((K.total c₁₂).X n) (fun ⟨⟨i', j'⟩, hk⟩ ↦
    if hi : ∃ i, e₁.f i = i' then
      if hj : ∃ j, e₂.f j = j' then
        t hj.choose • ((K.extendFunctorObjXXIso hi.choose_spec hj.choose_spec).hom ≫
          K.ιTotal c₁₂ hi.choose hj.choose n
            (h.π_eq hn (by rw [hi.choose_spec, hj.choose_spec]; exact hk)))
      else 0
    else 0)

lemma totalExtendCofan_inj {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n') (i : ι₁) (j : ι₂)
    {i' : ι₁'} {j' : ι₂'} (hi : e₁.f i = i') (hj : e₂.f j = j')
    (hk : (i', j') ∈ ComplexShape.π c₁' c₂' c₁₂' ⁻¹' {n'}) :
    (K.totalExtendCofan h hn).inj ⟨⟨i', j'⟩, hk⟩ =
      t j • ((K.extendFunctorObjXXIso hi hj).hom ≫
        K.ιTotal c₁₂ i j n
          (h.π_eq hn (by rw [hi, hj]; exact Set.mem_singleton_iff.1 (Set.mem_preimage.1 hk)))) := by
  subst hi hj
  have key : ∀ (i₀ : ι₁) (j₀ : ι₂) (hi₀ : e₁.f i₀ = e₁.f i) (hj₀ : e₂.f j₀ = e₂.f j)
      (hπ : ComplexShape.π c₁ c₂ c₁₂ (i₀, j₀) = n),
      t j₀ • ((K.extendFunctorObjXXIso hi₀ hj₀).hom ≫ K.ιTotal c₁₂ i₀ j₀ n hπ) =
        t j • ((K.extendFunctorObjXXIso (e₁ := e₁) (e₂ := e₂) rfl rfl).hom ≫
          K.ιTotal c₁₂ i j n
            (h.π_eq hn (Set.mem_singleton_iff.1 (Set.mem_preimage.1 hk)))) := by
    intro i₀ j₀ hi₀ hj₀ _
    obtain rfl := e₁.injective_f hi₀
    obtain rfl := e₂.injective_f hj₀
    rfl
  simp only [totalExtendCofan, cofan_mk_inj]
  split_ifs with hi hj
  · exact key _ _ _ _ _
  · exact absurd ⟨j, rfl⟩ hj
  · exact absurd ⟨i, rfl⟩ hi

/-- `HomologicalComplex₂.totalExtendCofan` is a colimit cofan. -/
def isColimitTotalExtendCofan {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n') :
    IsColimit (K.totalExtendCofan h hn) :=
  Cofan.IsColimit.mk _
    (fun s ↦ K.totalDesc fun i j hij ↦
      (t j)⁻¹ • ((K.extendFunctorObjXXIso (e₁ := e₁) (e₂ := e₂) rfl rfl).inv ≫
      s.inj ⟨⟨e₁.f i, e₂.f j⟩, by simp [h.π_f_f, hij, hn]⟩))
    (fun s x ↦ by
      obtain ⟨⟨i', j'⟩, hk⟩ := x
      by_cases hi : ∃ i, e₁.f i = i'
      · obtain ⟨i, rfl⟩ := hi
        by_cases hj : ∃ j, e₂.f j = j'
        · obtain ⟨j, rfl⟩ := hj
          rw [totalExtendCofan_inj h K hn i j rfl rfl]
          simp only [Linear.units_smul_comp, Category.assoc, ι_totalDesc,
            Linear.comp_units_smul, Iso.hom_inv_id_assoc, smul_smul, mul_inv_cancel, one_smul]
        · exact (K.isZero_extendFunctor_obj_X_X_of_snd _ _
            (fun j hj' ↦ hj ⟨j, hj'⟩)).eq_of_src _ _
      · exact (K.isZero_extendFunctor_obj_X_X_of_fst _ (fun i hi' ↦ hi ⟨i, hi'⟩) _).eq_of_src _ _)
    (fun s m hm ↦ by
      refine total.hom_ext (K := K) (c₁₂ := c₁₂) (fun i j hij ↦ ?_)
      have hk : (e₁.f i, e₂.f j) ∈ ComplexShape.π c₁' c₂' c₁₂' ⁻¹' {n'} := by
        simp [h.π_f_f, hij, hn]
      rw [ι_totalDesc, ← hm ⟨⟨e₁.f i, e₂.f j⟩, hk⟩, totalExtendCofan_inj h K hn i j rfl rfl,
        Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, inv_mul_cancel, one_smul,
        Category.assoc, Iso.inv_hom_id_assoc])

omit [DecidableEq ι₁₂] in
include h in
/-- The extension of a bicomplex has a total complex if `K` has one. -/
lemma hasTotal_extendFunctor_obj :
    ((extendFunctor C e₁ e₂).obj K).HasTotal c₁₂' := fun n' ↦ by
  classical
  by_cases hn : ∃ n, e₁₂.f n = n'
  · obtain ⟨n, hn⟩ := hn
    exact ⟨_, K.isColimitTotalExtendCofan h hn⟩
  · refine ⟨Cofan.mk 0 (fun _ ↦ 0), Cofan.IsColimit.mk _ (fun _ ↦ 0) (fun s ⟨⟨i', j'⟩, hk⟩ ↦ ?_)
      (fun s m _ ↦ (isZero_zero C).eq_of_src _ _)⟩
    exact (K.isZero_extendFunctor_obj_X_X_of_π h i' j'
      (fun n hn' ↦ hn ⟨n, by rw [← hn', hk]⟩)).eq_of_src _ _

variable [DecidableEq ι₁₂'] [((extendFunctor C e₁ e₂).obj K).HasTotal c₁₂']

/-- The term of the total complex of the extension of `K` in a degree `e₁₂.f n` is the term of
the total complex of `K` in degree `n`. -/
def totalExtendXIso {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n') :
    (((extendFunctor C e₁ e₂).obj K).total c₁₂').X n' ≅ (K.total c₁₂).X n :=
  (GradedObject.CofanMapObjFun.iso (K.isColimitTotalExtendCofan h hn)).symm

@[reassoc]
lemma ιTotal_totalExtendXIso_hom {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n') (i : ι₁) (j : ι₂)
    {i' : ι₁'} {j' : ι₂'} (hi : e₁.f i = i') (hj : e₂.f j = j')
    (hk : ComplexShape.π c₁' c₂' c₁₂' (i', j') = n') :
    ((extendFunctor C e₁ e₂).obj K).ιTotal c₁₂' i' j' n' hk ≫
        (K.totalExtendXIso h hn).hom =
      t j • ((K.extendFunctorObjXXIso hi hj).hom ≫
        K.ιTotal c₁₂ i j n (h.π_eq hn (by rw [hi, hj, hk]))) := by
  rw [totalExtendXIso, Iso.symm_hom, ιTotal]
  exact (GradedObject.CofanMapObjFun.ιMapObj_iso_inv _ _ _).trans
    (K.totalExtendCofan_inj h hn i j hi hj hk)

@[reassoc]
lemma ιTotal_totalExtendXIso_inv {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n') (i : ι₁) (j : ι₂)
    (hij : ComplexShape.π c₁ c₂ c₁₂ (i, j) = n) {i' : ι₁'} {j' : ι₂'} (hi : e₁.f i = i')
    (hj : e₂.f j = j') :
    K.ιTotal c₁₂ i j n hij ≫ (K.totalExtendXIso h hn).inv =
      (t j)⁻¹ • ((K.extendFunctorObjXXIso hi hj).inv ≫
        ((extendFunctor C e₁ e₂).obj K).ιTotal c₁₂' i' j' n'
          (by rw [← hi, ← hj, h.π_f_f, hij, hn])) := by
  rw [Iso.comp_inv_eq, Linear.units_smul_comp, Category.assoc,
    ιTotal_totalExtendXIso_hom h K hn i j hi hj,
    Linear.comp_units_smul, Iso.inv_hom_id_assoc, smul_smul, inv_mul_cancel, one_smul]

omit [DecidableEq ι₁₂] [K.HasTotal c₁₂] in
include h in
/-- The total complex of the extension of `K` vanishes outside the image of `e₁₂`. -/
lemma isZero_total_extendFunctor_obj_X (n' : ι₁₂') (hn : ∀ n, e₁₂.f n ≠ n') :
    IsZero ((((extendFunctor C e₁ e₂).obj K).total c₁₂').X n') :=
  isZero_total_X _ _ fun i' j' hk ↦
    K.isZero_extendFunctor_obj_X_X_of_π h i' j' fun n hn' ↦ hn n (by rw [← hn', hk])

include h in
/-- The horizontal differentials of `K` and of its extension agree through
`HomologicalComplex₂.totalExtendXIso`, up to the sign `t j`. -/
@[reassoc]
lemma d₁_totalExtendXIso_inv {m : ι₁₂} {m' : ι₁₂'} (hm : e₁₂.f m = m') (i : ι₁)
    (j : ι₂) {i' : ι₁'} {j' : ι₂'} (hi : e₁.f i = i') (hj : e₂.f j = j') :
    K.d₁ c₁₂ i j m ≫ (K.totalExtendXIso h hm).inv =
      (t j)⁻¹ • ((K.extendFunctorObjXXIso hi hj).inv ≫
        ((extendFunctor C e₁ e₂).obj K).d₁ c₁₂' i' j' m') := by
  subst hi hj
  by_cases hr : c₁.Rel i (c₁.next i)
  · rw [d₁_eq' _ _ hr, d₁_eq' _ _ (e₁.rel hr), h.ε₁_f_f hr]
    by_cases hπ : ComplexShape.π c₁ c₂ c₁₂ (c₁.next i, j) = m
    · rw [ιTotalOrZero_eq _ _ _ _ _ hπ, ιTotalOrZero_eq _ _ _ _ _ (by rw [h.π_f_f, hπ, hm])]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
        ιTotal_totalExtendXIso_inv h K hm _ _ _ rfl rfl,
        extendFunctorObjXXIso_inv_d_f_assoc K rfl rfl rfl, smul_smul,
        mul_comm]
    · rw [ιTotalOrZero_eq_zero _ _ _ _ _ hπ, ιTotalOrZero_eq_zero _ _ _ _ _
        (fun h' ↦ hπ (h.π_eq hm h'))]
      simp
  · rw [d₁_eq_zero _ _ _ _ _ hr, d₁, K.extendFunctor_obj_d_eq_zero rfl hr]
    simp

include h in
/-- The vertical differentials of `K` and of its extension agree through
`HomologicalComplex₂.totalExtendXIso`, up to the signs `t`. -/
@[reassoc]
lemma d₂_totalExtendXIso_inv {m : ι₁₂} {m' : ι₁₂'} (hm : e₁₂.f m = m') (i : ι₁)
    (j : ι₂) {i' : ι₁'} {j' : ι₂'} (hi : e₁.f i = i') (hj : e₂.f j = j') :
    K.d₂ c₁₂ i j m ≫ (K.totalExtendXIso h hm).inv =
      (t j)⁻¹ • ((K.extendFunctorObjXXIso hi hj).inv ≫
        ((extendFunctor C e₁ e₂).obj K).d₂ c₁₂' i' j' m') := by
  subst hi hj
  by_cases hr : c₂.Rel j (c₂.next j)
  · rw [d₂_eq' _ _ _ hr, d₂_eq' _ _ _ (e₂.rel hr)]
    by_cases hπ : ComplexShape.π c₁ c₂ c₁₂ (i, c₂.next j) = m
    · rw [ιTotalOrZero_eq _ _ _ _ _ hπ, ιTotalOrZero_eq _ _ _ _ _ (by rw [h.π_f_f, hπ, hm])]
      have hε : ComplexShape.ε₂ c₁ c₂ c₁₂ (i, j) * (t (c₂.next j))⁻¹ =
          (t j)⁻¹ * ComplexShape.ε₂ c₁' c₂' c₁₂' (e₁.f i, e₂.f j) := by
        rw [eq_comm, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h.ε₂_f_f i hr, mul_assoc,
          mul_inv_cancel, mul_one]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
        ιTotal_totalExtendXIso_inv h K hm _ _ _ rfl rfl,
        extendFunctorObjXXIso_inv_X_d_assoc K rfl rfl rfl, smul_smul,
        hε]
    · rw [ιTotalOrZero_eq_zero _ _ _ _ _ hπ, ιTotalOrZero_eq_zero _ _ _ _ _
        (fun h' ↦ hπ (h.π_eq hm h'))]
      simp
  · rw [d₂_eq_zero _ _ _ _ _ hr, d₂, K.extendFunctor_obj_X_d_eq_zero rfl rfl hr]
    simp

include h in
/-- `HomologicalComplex₂.totalExtendXIso` commutes with the differentials. -/
@[reassoc]
lemma totalExtendXIso_inv_d {n m : ι₁₂} {n' m' : ι₁₂'} (hn : e₁₂.f n = n') (hm : e₁₂.f m = m') :
    (K.totalExtendXIso h hn).inv ≫ (((extendFunctor C e₁ e₂).obj K).total c₁₂').d n' m' =
      (K.total c₁₂).d n m ≫ (K.totalExtendXIso h hm).inv := by
  ext i j hij
  simp only [total_d, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, ι_D₁_assoc,
    ι_D₂_assoc, ι_D₁, ι_D₂, ιTotal_totalExtendXIso_inv_assoc h K hn _ _ _ rfl rfl,
    d₁_totalExtendXIso_inv h K hm _ _ rfl rfl, d₂_totalExtendXIso_inv h K hm _ _ rfl rfl,
    Linear.units_smul_comp]

open Classical in
/-- **Totals of bicomplexes commute with extension.** For embeddings `e₁`, `e₂`, `e₁₂` that
are compatible with the signs `t` (`ComplexShape.Embedding.AreTotalCompatible`), the extension
along `e₁₂` of the total complex of a bicomplex `K` is isomorphic to the total complex of the
extension of `K` along `e₁` and `e₂`. On the summand in bidegree `(i, j)` it is the
multiplication by `(t j)⁻¹` (`HomologicalComplex₂.ιTotal_extendXIso_inv_totalExtendIso_hom_f`).
-/
def totalExtendIso :
    (K.total c₁₂).extend e₁₂ ≅ ((extendFunctor C e₁ e₂).obj K).total c₁₂' :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n' ↦ if hn : ∃ n, e₁₂.f n = n' then
        (K.total c₁₂).extendXIso e₁₂ hn.choose_spec ≪≫ (K.totalExtendXIso h hn.choose_spec).symm
      else
        ((K.total c₁₂).isZero_extend_X e₁₂ n' (fun n h' ↦ hn ⟨n, h'⟩)).iso
          (K.isZero_total_extendFunctor_obj_X h n' (fun n h' ↦ hn ⟨n, h'⟩)))
    (fun n' m' _ ↦ by
      by_cases hn : ∃ n, e₁₂.f n = n'
      · by_cases hm : ∃ m, e₁₂.f m = m'
        · rw [dite_eq_left_of_eq_true (eq_true hn), dite_eq_left_of_eq_true (eq_true hm),
            HomologicalComplex.extend_d_eq _ e₁₂ hn.choose_spec
            hm.choose_spec]
          simp [totalExtendXIso_inv_d h K hn.choose_spec hm.choose_spec]
        · exact (K.isZero_total_extendFunctor_obj_X h m' (fun m h' ↦ hm ⟨m, h'⟩)).eq_of_tgt _ _
      · exact ((K.total c₁₂).isZero_extend_X e₁₂ n' (fun n h' ↦ hn ⟨n, h'⟩)).eq_of_src _ _)

lemma totalExtendIso_hom_f {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n') :
    (K.totalExtendIso h).hom.f n' =
      ((K.total c₁₂).extendXIso e₁₂ hn).hom ≫ (K.totalExtendXIso h hn).inv := by
  have hn' : ∃ n₀, e₁₂.f n₀ = n' := ⟨n, hn⟩
  have key : ∀ (n₀ : ι₁₂) (hn₀ : e₁₂.f n₀ = n'),
      ((K.total c₁₂).extendXIso e₁₂ hn₀).hom ≫ (K.totalExtendXIso h hn₀).inv =
        ((K.total c₁₂).extendXIso e₁₂ hn).hom ≫ (K.totalExtendXIso h hn).inv := by
    intro n₀ hn₀
    obtain rfl := e₁₂.injective_f (hn₀.trans hn.symm)
    rfl
  simp only [totalExtendIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    dite_eq_left_of_eq_true (eq_true hn'),
    Iso.trans_hom, Iso.symm_hom]
  exact key _ _

lemma totalExtendIso_inv_f {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n') :
    (K.totalExtendIso h).inv.f n' =
      (K.totalExtendXIso h hn).hom ≫ ((K.total c₁₂).extendXIso e₁₂ hn).inv := by
  rw [← cancel_epi ((K.totalExtendIso h).hom.f n'), HomologicalComplex.hom_inv_id_f,
    totalExtendIso_hom_f h K hn]
  simp

/-- On the summand of `K` in bidegree `(i, j)`, the isomorphism
`HomologicalComplex₂.totalExtendIso` is the multiplication by `(t j)⁻¹` followed by the
inclusion of the summand of the extension of `K` in bidegree `(i', j')`, where `e₁.f i = i'`
and `e₂.f j = j'`. -/
@[reassoc]
lemma ιTotal_extendXIso_inv_totalExtendIso_hom_f {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n')
    (i : ι₁) (j : ι₂) (hij : ComplexShape.π c₁ c₂ c₁₂ (i, j) = n) {i' : ι₁'} {j' : ι₂'}
    (hi : e₁.f i = i') (hj : e₂.f j = j') :
    K.ιTotal c₁₂ i j n hij ≫ ((K.total c₁₂).extendXIso e₁₂ hn).inv ≫
        (K.totalExtendIso h).hom.f n' =
      (t j)⁻¹ • ((K.extendFunctorObjXXIso hi hj).inv ≫
        ((extendFunctor C e₁ e₂).obj K).ιTotal c₁₂' i' j' n'
          (by rw [← hi, ← hj, h.π_f_f, hij, hn])) := by
  subst hi hj
  rw [totalExtendIso_hom_f h K hn, Iso.inv_hom_id_assoc,
    ιTotal_totalExtendXIso_inv h K hn i j hij rfl rfl]

/-- On the summand of the extension of `K` in bidegree `(i', j')`, where `e₁.f i = i'` and
`e₂.f j = j'`, the inverse of `HomologicalComplex₂.totalExtendIso` is the multiplication by
`t j` followed by the inclusion of the summand of `K` in bidegree `(i, j)`. -/
@[reassoc]
lemma ιTotal_totalExtendIso_inv_f {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n') (i : ι₁) (j : ι₂)
    {i' : ι₁'} {j' : ι₂'} (hi : e₁.f i = i') (hj : e₂.f j = j')
    (hk : ComplexShape.π c₁' c₂' c₁₂' (i', j') = n') :
    ((extendFunctor C e₁ e₂).obj K).ιTotal c₁₂' i' j' n' hk ≫
        (K.totalExtendIso h).inv.f n' =
      t j • ((K.extendFunctorObjXXIso hi hj).hom ≫
        K.ιTotal c₁₂ i j n (h.π_eq hn (by rw [hi, hj, hk])) ≫
          ((K.total c₁₂).extendXIso e₁₂ hn).inv) := by
  subst hi hj
  rw [totalExtendIso_inv_f h K hn, ιTotal_totalExtendXIso_hom_assoc h K hn i j rfl rfl,
    Linear.units_smul_comp, Category.assoc]

variable {K L} [L.HasTotal c₁₂] [((extendFunctor C e₁ e₂).obj L).HasTotal c₁₂']

/-- `HomologicalComplex₂.totalExtendIso` is natural in the bicomplex. -/
@[reassoc]
lemma totalExtendIso_hom_naturality (φ : K ⟶ L) :
    HomologicalComplex.extendMap (total.map φ c₁₂) e₁₂ ≫ (L.totalExtendIso h).hom =
      (K.totalExtendIso h).hom ≫ total.map ((extendFunctor C e₁ e₂).map φ) c₁₂' := by
  ext n'
  by_cases hn : ∃ n, e₁₂.f n = n'
  · obtain ⟨n, hn⟩ := hn
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.extendMap_f _ _ hn,
      totalExtendIso_hom_f h K hn, totalExtendIso_hom_f h L hn, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [Category.assoc, cancel_epi]
    refine total.hom_ext (K := K) (c₁₂ := c₁₂) (fun i j hij ↦ ?_)
    rw [ιTotal_map_assoc, ιTotal_totalExtendXIso_inv h L hn i j hij rfl rfl,
      ιTotal_totalExtendXIso_inv_assoc h K hn i j hij rfl rfl,
      Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, ιTotal_map,
      extendFunctorObjXXIso_inv_naturality_assoc]
  · exact ((K.total c₁₂).isZero_extend_X e₁₂ n' (fun n h' ↦ hn ⟨n, h'⟩)).eq_of_src _ _

end Total

end HomologicalComplex₂

namespace ComplexShape

/-- The embeddings `ComplexShape.embeddingUpIntLE` of `down ℕ` into `up ℤ` with bounds `N`, `M`
and `N + M` are compatible with the total complex shapes of `down ℕ` and `up ℤ`, with the signs
`t j = (N * j).negOnePow`: the sign `ε₂` of `up ℤ` in bidegree `(N - i, M - j)` is
`(N - i).negOnePow`, while that of `down ℕ` in bidegree `(i, j)` is `(-1) ^ i`. -/
lemma areTotalCompatible_embeddingUpIntLE (N M : ℤ) :
    (embeddingUpIntLE N).AreTotalCompatible (embeddingUpIntLE M) (embeddingUpIntLE (N + M))
      (fun j ↦ (N * j).negOnePow) where
  π_f_f i j := by
    simp
    lia
  ε₁_f_f _ _ := by simp
  ε₂_f_f i j j₁ h := by
    obtain rfl : j₁ + 1 = j := h
    simp only [embeddingUpIntLE_f, Nat.cast_add, Nat.cast_one, ε₂_def, ε_up_ℤ, ε_down_ℕ]
    rw [← Int.negOnePow_add, show ((-1 : ℤˣ) ^ i) = (i : ℤ).negOnePow by
      rw [Int.negOnePow_def, zpow_natCast], ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨-(i : ℤ), by ring⟩

/-- The embeddings `ComplexShape.embeddingUpIntLE 0` and `ComplexShape.embeddingUpIntLE N` are
compatible with the total complex shapes of `down ℕ` and `up ℤ` with the trivial signs. -/
lemma areTotalCompatible_embeddingUpIntLE_zero (N : ℤ) :
    (embeddingUpIntLE 0).AreTotalCompatible (embeddingUpIntLE N) (embeddingUpIntLE N)
      (fun _ ↦ 1) := by
  simpa using areTotalCompatible_embeddingUpIntLE 0 N

/-- The embeddings `ComplexShape.embeddingUpIntLE N`, `ComplexShape.embeddingUpIntLE 0` and
`ComplexShape.embeddingUpIntLE N` are compatible with the total complex shapes of `down ℕ` and
`up ℤ` with the signs `t j = (N * j).negOnePow`. -/
lemma areTotalCompatible_embeddingUpIntLE_zero_right (N : ℤ) :
    (embeddingUpIntLE N).AreTotalCompatible (embeddingUpIntLE 0) (embeddingUpIntLE N)
      (fun j ↦ (N * j).negOnePow) := by
  have h := areTotalCompatible_embeddingUpIntLE N 0
  rwa [add_zero] at h

end ComplexShape

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

/-- The extension along `ComplexShape.embeddingUpIntLE N` and `ComplexShape.embeddingUpIntLE M` of
a bicomplex over `down ℕ` that has a total complex has a total complex over `up ℤ`. -/
instance hasTotal_extendFunctor_obj_embeddingUpIntLE
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    [K.HasTotal (ComplexShape.down ℕ)] (N M : ℤ) :
    ((extendFunctor C (ComplexShape.embeddingUpIntLE N) (ComplexShape.embeddingUpIntLE M)).obj
      K).HasTotal (ComplexShape.up ℤ) :=
  hasTotal_extendFunctor_obj (ComplexShape.areTotalCompatible_embeddingUpIntLE N M) K

end HomologicalComplex₂

/-! ### Extension from `ℕ` to `ℤ` of cochain bicomplexes -/

namespace ComplexShape

/-- The embedding `ComplexShape.embeddingUpNat` of `up ℕ` into `up ℤ`, taken three times, is
compatible with the total complex shapes of `up ℕ` and `up ℤ` with the trivial signs: in
bidegree `(p, q)` the sign `ε₂` is `(-1) ^ p` for both shapes, and `ε₁` is `1`. -/
lemma areTotalCompatible_embeddingUpNat :
    embeddingUpNat.AreTotalCompatible embeddingUpNat embeddingUpNat (fun _ ↦ 1) where
  π_f_f i j := by simp
  ε₁_f_f _ _ := by simp
  ε₂_f_f i j j₁ _ := by simp [Int.negOnePow_def]

end ComplexShape

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
  [K.HasTotal (ComplexShape.up ℕ)]

/-- The extension along `ComplexShape.embeddingUpNat` of a bicomplex over `up ℕ` that has a total
complex has a total complex over `up ℤ`. -/
instance hasTotal_extendFunctor_obj_embeddingUpNat :
    ((extendFunctor C ComplexShape.embeddingUpNat ComplexShape.embeddingUpNat).obj K).HasTotal
      (ComplexShape.up ℤ) :=
  hasTotal_extendFunctor_obj ComplexShape.areTotalCompatible_embeddingUpNat K

variable {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0)

/-- The isomorphism `HomologicalComplex₂.totalExtendIso` for `ComplexShape.embeddingUpNat`
identifies the extension to `ℤ` of the coaugmentation `HomologicalComplex₂.totalCoaugmentation`
of the total complex of `K` induced by `η` with the coaugmentation
`HomologicalComplex₂.totalCoaugmentationUpInt` of the total complex of the extension of `K`
induced by the extension of `η`. -/
@[reassoc]
lemma extendMap_totalCoaugmentation_comp_totalExtendIso_hom :
    HomologicalComplex.extendMap (K.totalCoaugmentation η hη) ComplexShape.embeddingUpNat ≫
        (K.totalExtendIso ComplexShape.areTotalCompatible_embeddingUpNat).hom =
      ((extendFunctor C ComplexShape.embeddingUpNat ComplexShape.embeddingUpNat).obj
          K).totalCoaugmentationUpInt
        (extendColumnMap ComplexShape.embeddingUpNat ComplexShape.embeddingUpNat (i := 0) rfl η)
        (extendColumnMap_comp_d_eq_zero (i₁ := 1) rfl rfl η hη) := by
  ext n
  by_cases hn : ∃ m : ℕ, ComplexShape.embeddingUpNat.f m = n
  · obtain ⟨m, hm⟩ := hn
    rw [← cancel_epi (E.extendXIso ComplexShape.embeddingUpNat hm).inv, HomologicalComplex.comp_f,
      HomologicalComplex.extendMap_f _ _ hm, totalCoaugmentationUpInt_f,
      extendXIso_inv_extendColumnMap_f_assoc, totalCoaugmentation_f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [ιTotal_extendXIso_inv_totalExtendIso_hom_f _ _ hm 0 m (by simp) (i' := 0) (by simp) hm,
      inv_one, one_smul]
  · exact (E.isZero_extend_X _ n (fun m h ↦ hn ⟨m, h⟩)).eq_of_src _ _

end HomologicalComplex₂
