/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.TotalComplex

/-!
# Totals of bicomplexes commute with extension along embeddings

TODO
-/

public section

noncomputable section

open CategoryTheory Limits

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
@[expose, simps obj map]
def extendFunctor : HomologicalComplex₂ C c₁ c₂ ⥤ HomologicalComplex₂ C c₁' c₂' where
  obj K := (((e₂.extendFunctor C).mapHomologicalComplex c₁).obj K).extend e₁
  map φ := HomologicalComplex.extendMap (((e₂.extendFunctor C).mapHomologicalComplex c₁).map φ) e₁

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
  unfold extendFunctor; dsimp only
  rw [extendFunctorObjXXIso_hom, extendFunctorObjXXIso_hom]
  rw [HomologicalComplex.extendMap_f _ e₁ hi]
  simp only [HomologicalComplex.comp_f, Category.assoc, Functor.mapHomologicalComplex_map_f,
    ComplexShape.Embedding.extendFunctor_map]
  have key {X Y : HomologicalComplex C c₂'} (a : X ≅ Y) {Z : C} (g : Y.X j' ⟶ Z) :
      a.inv.f j' ≫ a.hom.f j' ≫ g = g := by
    rw [← Category.assoc, ← HomologicalComplex.comp_f, a.inv_hom_id, HomologicalComplex.id_f,
      Category.id_comp]
  simp [key, HomologicalComplex.extendMap_f _ e₂ hj]

variable (K)

/-- The horizontal differential of the extension of a bicomplex, between terms in the images
of the embeddings, is that of `K`. -/
@[reassoc]
lemma extendFunctorObjXXIso_inv_d_f {i i₁ : ι₁} {j : ι₂} {i' i₁' : ι₁'} {j' : ι₂'}
    (hi : e₁.f i = i') (hi₁ : e₁.f i₁ = i₁') (hj : e₂.f j = j') :
    (K.extendFunctorObjXXIso hi hj).inv ≫ (((extendFunctor C e₁ e₂).obj K).d i' i₁').f j' =
      (K.d i i₁).f j ≫ (K.extendFunctorObjXXIso hi₁ hj).inv := by
  unfold extendFunctor; dsimp only
  rw [extendFunctorObjXXIso_inv, extendFunctorObjXXIso_inv]
  rw [HomologicalComplex.extend_d_eq _ e₁ hi hi₁]
  simp only [HomologicalComplex.comp_f, Category.assoc, Functor.mapHomologicalComplex_obj_d,
    ComplexShape.Embedding.extendFunctor_map]
  rw [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id, HomologicalComplex.id_f,
    Category.id_comp, HomologicalComplex.extendMap_f _ e₂ hj]
  simp

/-- The vertical differential of the extension of a bicomplex, between terms in the images
of the embeddings, is that of `K`. -/
@[reassoc]
lemma extendFunctorObjXXIso_inv_X_d {i : ι₁} {j j₁ : ι₂} {i' : ι₁'} {j' j₁' : ι₂'}
    (hi : e₁.f i = i') (hj : e₂.f j = j') (hj₁ : e₂.f j₁ = j₁') :
    (K.extendFunctorObjXXIso hi hj).inv ≫ (((extendFunctor C e₁ e₂).obj K).X i').d j' j₁' =
      (K.X i).d j j₁ ≫ (K.extendFunctorObjXXIso hi hj₁).inv := by
  unfold extendFunctor; dsimp only
  rw [extendFunctorObjXXIso_inv, extendFunctorObjXXIso_inv]
  rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, ← Category.assoc]
  congr 1
  simp [HomologicalComplex.extend_d_eq _ e₂ hj hj₁]

end Extend

end HomologicalComplex₂
