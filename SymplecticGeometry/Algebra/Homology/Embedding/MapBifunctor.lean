/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import SymplecticGeometry.Algebra.Homology.TotalComplex.Extend

/-!
# Extension along embeddings commutes with `mapBifunctor`

Let `F : C₁ ⥤ C₂ ⥤ D` be a bifunctor that preserves zero morphisms in each variable, between
categories with zero objects, let `e₁ : c₁.Embedding c₁'` and `e₂ : c₂.Embedding c₂'` be
embeddings of complex shapes, and let `K₁`, `K₂` be complexes over `c₁` and `c₂`. Since `F` sends
a zero object in either variable to a zero object, applying `F` to the extensions `K₁.extend e₁`
and `K₂.extend e₂` gives the extension along `e₁` and `e₂` of the bicomplex obtained by applying
`F` to `K₁` and `K₂` (`HomologicalComplex.mapBifunctorHomologicalComplexExtendIso`).

Taking total complexes and composing with `HomologicalComplex₂.totalExtendIso`, for embeddings
`e₁`, `e₂`, `e₁₂` that are compatible with signs `t` (`ComplexShape.Embedding.AreTotalCompatible`),
gives an isomorphism
`(K₁.extend e₁).mapBifunctor (K₂.extend e₂) F c₁₂' ≅ (K₁.mapBifunctor K₂ F c₁₂).extend e₁₂`
(`HomologicalComplex.mapBifunctorExtendIso`), which is the multiplication by `t j` on the summand
in bidegree `(e₁.f i, e₂.f j)`. The signs are those of `HomologicalComplex₂.totalExtendIso`.

## Main definitions

* `HomologicalComplex.mapBifunctorHomologicalComplexExtendIso`: the isomorphism of bicomplexes.
* `HomologicalComplex.mapBifunctorExtendIso`: the isomorphism of total complexes.

## Main results

* `HomologicalComplex.mapBifunctorHomologicalComplexExtendIso_hom_f_f`,
  `HomologicalComplex.mapBifunctorHomologicalComplexExtendIso_inv_f_f`: the isomorphism of
  bicomplexes on the terms in the images of the embeddings.
* `HomologicalComplex.mapBifunctorHomologicalComplexExtendIso_hom_naturality`: its naturality.
* `HomologicalComplex.ιMapBifunctor_mapBifunctorExtendIso_hom_f`,
  `HomologicalComplex.ιMapBifunctor_extendXIso_inv_mapBifunctorExtendIso_inv_f`: the isomorphism
  of total complexes on summands.
* `HomologicalComplex.mapBifunctorExtendIso_hom_naturality`: its naturality.
* `HomologicalComplex.hasMapBifunctor_extend`: for embeddings `e₁`, `e₂`, `e₁₂` that are
  compatible with the signs `t` (`ComplexShape.Embedding.AreTotalCompatible`), `F` can be applied
  to the extensions with values in complexes over `c₁₂'` whenever it can be applied to `K₁` and
  `K₂` over `c₁₂`.
* `HomologicalComplex.hasMapBifunctor_extend_embeddingUpIntLE`: the instance for the extensions of
  chain complexes over `ℕ` along `ComplexShape.embeddingUpIntLE N` and
  `ComplexShape.embeddingUpIntLE M`.

The constructions are those of Joël Riou's Mathlib files `Mathlib.Algebra.Homology.Bifunctor`
and `Mathlib.Algebra.Homology.Embedding.Extend`. The isomorphism of bicomplexes and its lemmas
adapt Tau Ceti's `HomologicalComplex.mapExtendIso`
(`TauCeti.Algebra.Homology.Embedding.MapExtend`), which extends a complex mapped by a functor of
one variable, to bifunctors, with the same steps: a termwise isomorphism, its value on the images
of the embeddings, its compatibility with the differentials, and the proof of naturality.
`HomologicalComplex.hasMapBifunctor_extend` follows Mathlib's proof of the corresponding instance
for shifts in `Mathlib.Algebra.Homology.BifunctorShift`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  {ι₁ ι₂ ι₁' ι₂' : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
  {c₁' : ComplexShape ι₁'} {c₂' : ComplexShape ι₂'}
  (e₁ : c₁.Embedding c₁') (e₂ : c₂.Embedding c₂')
  (K₁ L₁ : HomologicalComplex C₁ c₁) (K₂ L₂ : HomologicalComplex C₂ c₂)

section Bicomplex

open Classical in
/-- The term in bidegree `(i', j')` of the bicomplex obtained by applying `F` to the extensions
of `K₁` and `K₂` is that of the extension of the bicomplex obtained by applying `F` to `K₁` and
`K₂`: both are `(F.obj (K₁.X i)).obj (K₂.X j)` if `i' = e₁.f i` and `j' = e₂.f j`
(`HomologicalComplex.mapBifunctorHomologicalComplexExtendXXIso_hom`), and zero otherwise. -/
def mapBifunctorHomologicalComplexExtendXXIso (i' : ι₁') (j' : ι₂') :
    (F.obj ((K₁.extend e₁).X i')).obj ((K₂.extend e₂).X j') ≅
      (((HomologicalComplex₂.extendFunctor D e₁ e₂).obj
        (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂)).X i').X j' :=
  if hi : ∃ i, e₁.f i = i' then
    if hj : ∃ j, e₂.f j = j' then
      (F.mapIso (K₁.extendXIso e₁ hi.choose_spec)).app _ ≪≫
        (F.obj _).mapIso (K₂.extendXIso e₂ hj.choose_spec) ≪≫
          (HomologicalComplex₂.extendFunctorObjXXIso
            (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂)
              hi.choose_spec hj.choose_spec).symm
    else
      IsZero.iso ((F.obj _).map_isZero (K₂.isZero_extend_X e₂ j' (fun j h ↦ hj ⟨j, h⟩)))
        (HomologicalComplex₂.isZero_extendFunctor_obj_X_X_of_snd _ _ _ (fun j h ↦ hj ⟨j, h⟩))
  else
    IsZero.iso ((F.map_isZero (K₁.isZero_extend_X e₁ i' (fun i h ↦ hi ⟨i, h⟩))).obj _)
      (HomologicalComplex₂.isZero_extendFunctor_obj_X_X_of_fst _ _ (fun i h ↦ hi ⟨i, h⟩) _)

/-- On a term in the images of the embeddings,
`HomologicalComplex.mapBifunctorHomologicalComplexExtendXXIso` is the identity of
`(F.obj (K₁.X i)).obj (K₂.X j)`, up to the identifications of the terms. -/
lemma mapBifunctorHomologicalComplexExtendXXIso_hom {i : ι₁} {j : ι₂} {i' : ι₁'} {j' : ι₂'}
    (hi : e₁.f i = i') (hj : e₂.f j = j') :
    (mapBifunctorHomologicalComplexExtendXXIso F e₁ e₂ K₁ K₂ i' j').hom =
      (F.map (K₁.extendXIso e₁ hi).hom).app _ ≫ (F.obj _).map (K₂.extendXIso e₂ hj).hom ≫
        (HomologicalComplex₂.extendFunctorObjXXIso
          (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂) hi hj).inv := by
  have hi' : ∃ i₀, e₁.f i₀ = i' := ⟨i, hi⟩
  have hj' : ∃ j₀, e₂.f j₀ = j' := ⟨j, hj⟩
  have key : ∀ (i₀ : ι₁) (hi₀ : e₁.f i₀ = i') (j₀ : ι₂) (hj₀ : e₂.f j₀ = j'),
      (F.map (K₁.extendXIso e₁ hi₀).hom).app _ ≫ (F.obj _).map (K₂.extendXIso e₂ hj₀).hom ≫
          (HomologicalComplex₂.extendFunctorObjXXIso
            (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂) hi₀ hj₀).inv =
        (F.map (K₁.extendXIso e₁ hi).hom).app _ ≫ (F.obj _).map (K₂.extendXIso e₂ hj).hom ≫
          (HomologicalComplex₂.extendFunctorObjXXIso
            (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂) hi hj).inv := by
    intro i₀ hi₀ j₀ hj₀
    obtain rfl := e₁.injective_f (hi₀.trans hi.symm)
    obtain rfl := e₂.injective_f (hj₀.trans hj.symm)
    rfl
  simp only [mapBifunctorHomologicalComplexExtendXXIso, dite_eq_left_of_eq_true (eq_true hi'),
    dite_eq_left_of_eq_true (eq_true hj'), Iso.trans_hom,
    Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
  exact key _ _ _ _

/-- The terms of the bicomplex obtained by applying `F` to `K₁.extend e₁` and `K₂.extend e₂`
outside the images of the embeddings are zero. -/
lemma isZero_mapBifunctorHomologicalComplex_extend_X_X (i' : ι₁') (j' : ι₂')
    (h : ¬ ((∃ i, e₁.f i = i') ∧ ∃ j, e₂.f j = j')) :
    IsZero ((F.obj ((K₁.extend e₁).X i')).obj ((K₂.extend e₂).X j')) := by
  by_cases hi : ∃ i, e₁.f i = i'
  · have hj : ∀ j, e₂.f j ≠ j' := fun j hj ↦ h ⟨hi, j, hj⟩
    exact (F.obj _).map_isZero (K₂.isZero_extend_X e₂ j' hj)
  · exact (F.map_isZero (K₁.isZero_extend_X e₁ i' (fun i h ↦ hi ⟨i, h⟩))).obj _

/-- `HomologicalComplex.mapBifunctorHomologicalComplexExtendXXIso` commutes with the vertical
differentials. -/
@[reassoc]
lemma mapBifunctorHomologicalComplexExtendXXIso_hom_X_d (i' : ι₁') (j' j₁' : ι₂') :
    (mapBifunctorHomologicalComplexExtendXXIso F e₁ e₂ K₁ K₂ i' j').hom ≫
        (((HomologicalComplex₂.extendFunctor D e₁ e₂).obj
          (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂)).X i').d j' j₁' =
      (F.obj ((K₁.extend e₁).X i')).map ((K₂.extend e₂).d j' j₁') ≫
        (mapBifunctorHomologicalComplexExtendXXIso F e₁ e₂ K₁ K₂ i' j₁').hom := by
  by_cases h : (∃ i, e₁.f i = i') ∧ ∃ j, e₂.f j = j'
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    by_cases hj₁ : ∃ j₁, e₂.f j₁ = j₁'
    · obtain ⟨j₁, hj₁⟩ := hj₁
      rw [mapBifunctorHomologicalComplexExtendXXIso_hom _ _ _ _ _ hi hj,
        mapBifunctorHomologicalComplexExtendXXIso_hom _ _ _ _ _ hi hj₁,
        Category.assoc, Category.assoc,
        HomologicalComplex₂.extendFunctorObjXXIso_inv_X_d _ hi hj hj₁,
        K₂.extend_d_eq e₂ hj hj₁]
      simp only [Functor.mapBifunctorHomologicalComplex_obj_obj_X_d, NatTrans.naturality_assoc,
        ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · exact (HomologicalComplex₂.isZero_extendFunctor_obj_X_X_of_snd _ _ _
        (fun j h ↦ hj₁ ⟨j, h⟩)).eq_of_tgt _ _
  · exact (isZero_mapBifunctorHomologicalComplex_extend_X_X F e₁ e₂ K₁ K₂ i' j' h).eq_of_src _ _

/-- `HomologicalComplex.mapBifunctorHomologicalComplexExtendXXIso` commutes with the horizontal
differentials. -/
@[reassoc]
lemma mapBifunctorHomologicalComplexExtendXXIso_hom_d_f (i' i₁' : ι₁') (j' : ι₂') :
    (mapBifunctorHomologicalComplexExtendXXIso F e₁ e₂ K₁ K₂ i' j').hom ≫
        (((HomologicalComplex₂.extendFunctor D e₁ e₂).obj
          (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂)).d i' i₁').f j' =
      (F.map ((K₁.extend e₁).d i' i₁')).app ((K₂.extend e₂).X j') ≫
        (mapBifunctorHomologicalComplexExtendXXIso F e₁ e₂ K₁ K₂ i₁' j').hom := by
  by_cases h : (∃ i, e₁.f i = i') ∧ ∃ j, e₂.f j = j'
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    by_cases hi₁ : ∃ i₁, e₁.f i₁ = i₁'
    · obtain ⟨i₁, hi₁⟩ := hi₁
      rw [mapBifunctorHomologicalComplexExtendXXIso_hom _ _ _ _ _ hi hj,
        mapBifunctorHomologicalComplexExtendXXIso_hom _ _ _ _ _ hi₁ hj,
        Category.assoc, Category.assoc,
        HomologicalComplex₂.extendFunctorObjXXIso_inv_d_f _ hi hi₁ hj,
        K₁.extend_d_eq e₁ hi hi₁]
      simp only [Functor.mapBifunctorHomologicalComplex_obj_obj_d_f, Category.assoc,
        ← NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
        Iso.inv_hom_id, Category.comp_id]
    · exact (HomologicalComplex₂.isZero_extendFunctor_obj_X_X_of_fst _ _
        (fun i h ↦ hi₁ ⟨i, h⟩) _).eq_of_tgt _ _
  · exact (isZero_mapBifunctorHomologicalComplex_extend_X_X F e₁ e₂ K₁ K₂ i' j' h).eq_of_src _ _

/-- **Extension commutes with applying a bifunctor.** The extension along `e₁` and `e₂` of the
bicomplex obtained by applying `F` to `K₁` and `K₂` is isomorphic to the bicomplex obtained by
applying `F` to `K₁.extend e₁` and `K₂.extend e₂`. On the terms in the images of the embeddings
it is the identity of `(F.obj (K₁.X i)).obj (K₂.X j)`, up to the identifications of the terms
(`HomologicalComplex.mapBifunctorHomologicalComplexExtendIso_hom_f_f`). -/
def mapBifunctorHomologicalComplexExtendIso :
    (HomologicalComplex₂.extendFunctor D e₁ e₂).obj
        (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂) ≅
      ((F.mapBifunctorHomologicalComplex c₁' c₂').obj (K₁.extend e₁)).obj (K₂.extend e₂) :=
  (Hom.isoOfComponents
    (fun i' ↦ Hom.isoOfComponents
      (fun j' ↦ mapBifunctorHomologicalComplexExtendXXIso F e₁ e₂ K₁ K₂ i' j')
      (fun j' j₁' _ ↦ (mapBifunctorHomologicalComplexExtendXXIso_hom_X_d F e₁ e₂ K₁ K₂
        i' j' j₁').trans (by simp)))
    (fun i' i₁' _ ↦ by
      ext j'
      exact (mapBifunctorHomologicalComplexExtendXXIso_hom_d_f F e₁ e₂ K₁ K₂
        i' i₁' j').trans (by simp))).symm

/-- On the term in bidegree `(e₁.f i, e₂.f j)`, the inverse of
`HomologicalComplex.mapBifunctorHomologicalComplexExtendIso` is the identity of
`(F.obj (K₁.X i)).obj (K₂.X j)`, up to the identifications of the terms. -/
lemma mapBifunctorHomologicalComplexExtendIso_inv_f_f {i : ι₁} {j : ι₂} {i' : ι₁'} {j' : ι₂'}
    (hi : e₁.f i = i') (hj : e₂.f j = j') :
    ((mapBifunctorHomologicalComplexExtendIso F e₁ e₂ K₁ K₂).inv.f i').f j' =
      (F.map (K₁.extendXIso e₁ hi).hom).app _ ≫ (F.obj _).map (K₂.extendXIso e₂ hj).hom ≫
        (HomologicalComplex₂.extendFunctorObjXXIso
          (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂) hi hj).inv := by
  simp only [mapBifunctorHomologicalComplexExtendIso, Iso.symm_inv, Hom.isoOfComponents_hom_f,
    mapBifunctorHomologicalComplexExtendXXIso_hom _ _ _ _ _ hi hj]

/-- On the term in bidegree `(e₁.f i, e₂.f j)`,
`HomologicalComplex.mapBifunctorHomologicalComplexExtendIso` is the identity of
`(F.obj (K₁.X i)).obj (K₂.X j)`, up to the identifications of the terms. -/
lemma mapBifunctorHomologicalComplexExtendIso_hom_f_f {i : ι₁} {j : ι₂} {i' : ι₁'} {j' : ι₂'}
    (hi : e₁.f i = i') (hj : e₂.f j = j') :
    ((mapBifunctorHomologicalComplexExtendIso F e₁ e₂ K₁ K₂).hom.f i').f j' =
      (HomologicalComplex₂.extendFunctorObjXXIso
        (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂) hi hj).hom ≫
        (F.map (K₁.extendXIso e₁ hi).inv).app _ ≫ (F.obj _).map (K₂.extendXIso e₂ hj).inv := by
  simp only [mapBifunctorHomologicalComplexExtendIso, Iso.symm_hom, Hom.isoOfComponents_inv_f]
  rw [← cancel_mono (mapBifunctorHomologicalComplexExtendXXIso F e₁ e₂ K₁ K₂ i' j').hom,
    Iso.inv_hom_id, mapBifunctorHomologicalComplexExtendXXIso_hom _ _ _ _ _ hi hj]
  simp only [Category.assoc, NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, Iso.inv_hom_id]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id]
  simp

variable {K₁ L₁ K₂ L₂}

/-- `HomologicalComplex.mapBifunctorHomologicalComplexExtendIso` is natural in `K₁` and `K₂`. -/
@[reassoc]
lemma mapBifunctorHomologicalComplexExtendIso_hom_naturality (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) :
    (HomologicalComplex₂.extendFunctor D e₁ e₂).map
        (((F.mapBifunctorHomologicalComplex c₁ c₂).map f₁).app K₂ ≫
          ((F.mapBifunctorHomologicalComplex c₁ c₂).obj L₁).map f₂) ≫
        (mapBifunctorHomologicalComplexExtendIso F e₁ e₂ L₁ L₂).hom =
      (mapBifunctorHomologicalComplexExtendIso F e₁ e₂ K₁ K₂).hom ≫
        ((F.mapBifunctorHomologicalComplex c₁' c₂').map (extendMap f₁ e₁)).app _ ≫
          ((F.mapBifunctorHomologicalComplex c₁' c₂').obj _).map (extendMap f₂ e₂) := by
  ext i' j'
  by_cases h : (∃ i, e₁.f i = i') ∧ ∃ j, e₂.f j = j'
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    simp only [HomologicalComplex.comp_f, mapBifunctorHomologicalComplexExtendIso_hom_f_f _ _ _
        _ _ hi hj, HomologicalComplex₂.extendFunctorObjXXIso_hom_naturality_assoc,
      Functor.mapBifunctorHomologicalComplex_map_app_f_f,
      Functor.mapBifunctorHomologicalComplex_obj_map_f_f, extendMap_f _ _ hi, extendMap_f _ _ hj,
      Category.assoc]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc,
      Iso.map_inv_hom_id_app_assoc, Iso.inv_hom_id_map_assoc]
  · exact (isZero_mapBifunctorHomologicalComplex_extend_X_X F e₁ e₂ L₁ L₂ i' j' h).eq_of_tgt _ _

end Bicomplex

section Total

variable {ι₁₂ ι₁₂' : Type*} {c₁₂ : ComplexShape ι₁₂} {c₁₂' : ComplexShape ι₁₂'}
  [TotalComplexShape c₁ c₂ c₁₂] [TotalComplexShape c₁' c₂' c₁₂']
  [DecidableEq ι₁₂] [DecidableEq ι₁₂']
  {e₁ e₂} {e₁₂ : c₁₂.Embedding c₁₂'} {t : ι₂ → ℤˣ} (h : e₁.AreTotalCompatible e₂ e₁₂ t)
  [HasMapBifunctor K₁ K₂ F c₁₂]

include h in
omit [DecidableEq ι₁₂] [DecidableEq ι₁₂'] in
/-- For embeddings `e₁`, `e₂`, `e₁₂` that are compatible with the signs `t`
(`ComplexShape.Embedding.AreTotalCompatible`), if `F` can be applied to `K₁` and `K₂` with values
in complexes over `c₁₂`, then it can be applied to `K₁.extend e₁` and `K₂.extend e₂` with values
in complexes over `c₁₂'`. -/
lemma hasMapBifunctor_extend : HasMapBifunctor (K₁.extend e₁) (K₂.extend e₂) F c₁₂' := by
  have := HomologicalComplex₂.hasTotal_extendFunctor_obj h
    (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂)
  exact HomologicalComplex₂.hasTotal_of_iso
    (mapBifunctorHomologicalComplexExtendIso F e₁ e₂ K₁ K₂) _

variable [HasMapBifunctor (K₁.extend e₁) (K₂.extend e₂) F c₁₂']

/-- **Extension commutes with `mapBifunctor`.** For embeddings `e₁`, `e₂`, `e₁₂` that are
compatible with the signs `t` (`ComplexShape.Embedding.AreTotalCompatible`), applying `F` to
`K₁.extend e₁` and `K₂.extend e₂` gives the extension along `e₁₂` of `K₁.mapBifunctor K₂ F c₁₂`.
On the summand in bidegree `(e₁.f i, e₂.f j)` it is the multiplication by `t j`
(`HomologicalComplex.ιMapBifunctor_mapBifunctorExtendIso_hom_f`). -/
def mapBifunctorExtendIso :
    (K₁.extend e₁).mapBifunctor (K₂.extend e₂) F c₁₂' ≅
      (K₁.mapBifunctor K₂ F c₁₂).extend e₁₂ :=
  haveI := HomologicalComplex₂.hasTotal_extendFunctor_obj h
    (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂)
  HomologicalComplex₂.total.mapIso (mapBifunctorHomologicalComplexExtendIso F e₁ e₂ K₁ K₂).symm
      c₁₂' ≪≫ (HomologicalComplex₂.totalExtendIso h _).symm

/-- On the summand in bidegree `(e₁.f i, e₂.f j)`, the isomorphism
`HomologicalComplex.mapBifunctorExtendIso` is the multiplication by `t j` followed by the
inclusion of the summand of `K₁.mapBifunctor K₂ F c₁₂` in bidegree `(i, j)`, up to the
identifications of the terms. -/
@[reassoc]
lemma ιMapBifunctor_mapBifunctorExtendIso_hom_f {n : ι₁₂} {n' : ι₁₂'} (hn : e₁₂.f n = n')
    (i : ι₁) (j : ι₂) (hk : ComplexShape.π c₁' c₂' c₁₂' (e₁.f i, e₂.f j) = n') :
    ιMapBifunctor (K₁.extend e₁) (K₂.extend e₂) F c₁₂' (e₁.f i) (e₂.f j) n' hk ≫
        (mapBifunctorExtendIso F K₁ K₂ h).hom.f n' =
      t j • ((F.map (K₁.extendXIso e₁ rfl).hom).app _ ≫
        (F.obj _).map (K₂.extendXIso e₂ rfl).hom ≫
          ιMapBifunctor K₁ K₂ F c₁₂ i j n (h.π_eq hn hk) ≫
            ((K₁.mapBifunctor K₂ F c₁₂).extendXIso e₁₂ hn).inv) := by
  have := HomologicalComplex₂.hasTotal_extendFunctor_obj h
    (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂)
  simp only [mapBifunctorExtendIso, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f,
    HomologicalComplex₂.total.mapIso_hom, Iso.symm_hom]
  rw [HomologicalComplex₂.ιTotal_map_assoc,
    mapBifunctorHomologicalComplexExtendIso_inv_f_f _ _ _ _ _ rfl rfl, Category.assoc,
    Category.assoc, HomologicalComplex₂.ιTotal_totalExtendIso_inv_f h _ hn _ _ rfl rfl,
    Linear.comp_units_smul, Linear.comp_units_smul, Iso.inv_hom_id_assoc]
  simp only [Linear.comp_units_smul]

/-- On the summand in bidegree `(i, j)`, the inverse of `HomologicalComplex.mapBifunctorExtendIso`
is the multiplication by `(t j)⁻¹` followed by the inclusion of the summand of
`(K₁.extend e₁).mapBifunctor (K₂.extend e₂) F c₁₂'` in bidegree `(e₁.f i, e₂.f j)`, up to the
identifications of the terms. -/
@[reassoc]
lemma ιMapBifunctor_extendXIso_inv_mapBifunctorExtendIso_inv_f {n : ι₁₂} {n' : ι₁₂'}
    (hn : e₁₂.f n = n') (i : ι₁) (j : ι₂) (hij : ComplexShape.π c₁ c₂ c₁₂ (i, j) = n) :
    ιMapBifunctor K₁ K₂ F c₁₂ i j n hij ≫ ((K₁.mapBifunctor K₂ F c₁₂).extendXIso e₁₂ hn).inv ≫
        (mapBifunctorExtendIso F K₁ K₂ h).inv.f n' =
      (t j)⁻¹ • ((F.map (K₁.extendXIso e₁ rfl).inv).app _ ≫
        (F.obj _).map (K₂.extendXIso e₂ rfl).inv ≫
          ιMapBifunctor (K₁.extend e₁) (K₂.extend e₂) F c₁₂' (e₁.f i) (e₂.f j) n'
            (by rw [h.π_f_f, hij, hn])) := by
  have := HomologicalComplex₂.hasTotal_extendFunctor_obj h
    (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂)
  simp only [mapBifunctorExtendIso, Iso.trans_inv, Iso.symm_inv, HomologicalComplex.comp_f,
    HomologicalComplex₂.total.mapIso_inv, Iso.symm_inv]
  rw [HomologicalComplex₂.ιTotal_extendXIso_inv_totalExtendIso_hom_f_assoc h _ hn i j hij rfl rfl,
    Linear.units_smul_comp, Category.assoc, HomologicalComplex₂.ιTotal_map,
    mapBifunctorHomologicalComplexExtendIso_hom_f_f _ _ _ _ _ rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable {K₁ L₁ K₂ L₂} [HasMapBifunctor L₁ L₂ F c₁₂]
  [HasMapBifunctor (L₁.extend e₁) (L₂.extend e₂) F c₁₂']

/-- `HomologicalComplex.mapBifunctorExtendIso` is natural in `K₁` and `K₂`. -/
@[reassoc]
lemma mapBifunctorExtendIso_hom_naturality (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) :
    mapBifunctorMap (extendMap f₁ e₁) (extendMap f₂ e₂) F c₁₂' ≫
        (mapBifunctorExtendIso F L₁ L₂ h).hom =
      (mapBifunctorExtendIso F K₁ K₂ h).hom ≫ extendMap (mapBifunctorMap f₁ f₂ F c₁₂) e₁₂ := by
  have := HomologicalComplex₂.hasTotal_extendFunctor_obj h
    (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂)
  have := HomologicalComplex₂.hasTotal_extendFunctor_obj h
    (((F.mapBifunctorHomologicalComplex c₁ c₂).obj L₁).obj L₂)
  have h₁ := mapBifunctorHomologicalComplexExtendIso_hom_naturality F e₁ e₂ f₁ f₂
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h₁
  have h₂ := HomologicalComplex₂.totalExtendIso_hom_naturality h
    (((F.mapBifunctorHomologicalComplex c₁ c₂).map f₁).app K₂ ≫
      ((F.mapBifunctorHomologicalComplex c₁ c₂).obj L₁).map f₂)
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h₂
  simp only [mapBifunctorExtendIso, mapBifunctorMap, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex₂.total.mapIso_hom, Category.assoc]
  rw [h₂, ← HomologicalComplex₂.total.map_comp_assoc, ← h₁,
    HomologicalComplex₂.total.map_comp_assoc]

end Total

/-- If `F` can be applied to chain complexes `K₁` and `K₂` over `ℕ`, then it can be applied to
their extensions along `ComplexShape.embeddingUpIntLE N` and `ComplexShape.embeddingUpIntLE M`,
with values in cochain complexes over `ℤ`. -/
instance hasMapBifunctor_extend_embeddingUpIntLE (K₁ : ChainComplex C₁ ℕ) (K₂ : ChainComplex C₂ ℕ)
    [HasMapBifunctor K₁ K₂ F (ComplexShape.down ℕ)] (N M : ℤ) :
    HasMapBifunctor (K₁.extend (ComplexShape.embeddingUpIntLE N))
      (K₂.extend (ComplexShape.embeddingUpIntLE M)) F (ComplexShape.up ℤ) :=
  hasMapBifunctor_extend F K₁ K₂ (ComplexShape.areTotalCompatible_embeddingUpIntLE N M)

end HomologicalComplex
