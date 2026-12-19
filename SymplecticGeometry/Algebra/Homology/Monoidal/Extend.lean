/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import SymplecticGeometry.Algebra.Homology.Embedding.MapBifunctor
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Tensor products of chain complexes over `ℕ` extended to `ℤ`

A chain complex `A` over `ℕ` gives, for each `N : ℤ`, a cochain complex over `ℤ` by extension
along `ComplexShape.embeddingUpIntLE N`, which puts `A_p` in degree `N - p`. For chain complexes
`A`, `B` over `ℕ` in a preadditive monoidal category whose tensor product exists, this file gives
the isomorphisms of cochain complexes over `ℤ`
* `ChainComplex.extendTensorObjExtendZeroIso`: from the tensor product of the extensions of `A`
  along `embeddingUpIntLE N` and of `B` along `embeddingUpIntLE 0` to the extension of `A ⊗ B`
  along `embeddingUpIntLE N`; on the summand `A_p ⊗ B_q` it is the multiplication by the sign
  `(N * q).negOnePow`, that is by `(-1) ^ q` for `N = 1`;
* `ChainComplex.extendZeroTensorObjExtendIso`: from the tensor product of the extensions of `A`
  along `embeddingUpIntLE 0` and of `B` along `embeddingUpIntLE N` to the extension of `A ⊗ B`
  along `embeddingUpIntLE N`, with no sign. For `N = 0` it identifies the tensor product of the
  extensions along `embeddingUpIntLE 0` with the extension of the tensor product.

They are `HomologicalComplex.mapBifunctorExtendIso` for the bifunctor `curriedTensor C` and the
compatibilities `ComplexShape.areTotalCompatible_embeddingUpIntLE_zero_right` and
`ComplexShape.areTotalCompatible_embeddingUpIntLE_zero`. Their values on the inclusions of
summands (`HomologicalComplex.ιTensorObj`) and their naturality are those of
`HomologicalComplex.mapBifunctorExtendIso`.

## Main definitions

* `ChainComplex.extendTensorObjExtendZeroIso`, `ChainComplex.extendZeroTensorObjExtendIso`.

## Main results

* `ChainComplex.ιTensorObj_extendTensorObjExtendZeroIso_hom_f`,
  `ChainComplex.ιTensorObj_extendXIso_inv_extendTensorObjExtendZeroIso_inv_f`,
  `ChainComplex.ιTensorObj_extendZeroTensorObjExtendIso_hom_f`,
  `ChainComplex.ιTensorObj_extendXIso_inv_extendZeroTensorObjExtendIso_inv_f`: the isomorphisms
  on summands.
* `ChainComplex.extendTensorObjExtendZeroIso_hom_naturality`,
  `ChainComplex.extendZeroTensorObjExtendIso_hom_naturality`: their naturality.
* `ChainComplex.extendTensorObjExtendZeroIso_associativity`: their compatibility with the
  associators, from `(ext N K₁ ⊗ ext 0 K₂) ⊗ ext 0 K₃` to `ext N (K₁ ⊗ (K₂ ⊗ K₃))`. It is checked
  on each summand `K₁_p ⊗ K₂_q ⊗ K₃_r`, where both sides are the associator times
  `(N * (q + r)).negOnePow`; the associator of complexes on such a summand is computed as in
  Tau Ceti's `HomologicalComplex.ι_ι_associator_hom`, from Mathlib's
  `HomologicalComplex.ι_mapBifunctorAssociatorX_hom`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace ChainComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [HasZeroObject C] (N : ℤ) (A B : ChainComplex C ℕ) [HasTensor A B]

section ExtendTensorObjExtendZero

/-- The tensor product of the extensions of `A` along `ComplexShape.embeddingUpIntLE N` and of `B`
along `ComplexShape.embeddingUpIntLE 0` is the extension of `A ⊗ B` along
`ComplexShape.embeddingUpIntLE N`. On the summand `A_p ⊗ B_q` it is the multiplication by
`(N * q).negOnePow` (`ChainComplex.ιTensorObj_extendTensorObjExtendZeroIso_hom_f`). -/
def extendTensorObjExtendZeroIso :
    tensorObj (A.extend (ComplexShape.embeddingUpIntLE N))
        (B.extend (ComplexShape.embeddingUpIntLE 0)) ≅
      (tensorObj A B).extend (ComplexShape.embeddingUpIntLE N) :=
  mapBifunctorExtendIso (curriedTensor C) A B
    (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero_right N)

/-- On the summand `A_p ⊗ B_q`, `ChainComplex.extendTensorObjExtendZeroIso` is the multiplication
by `(N * q).negOnePow` followed by the inclusion of the summand `A_p ⊗ B_q` of `A ⊗ B`, up to the
identifications of the terms. -/
@[reassoc]
lemma ιTensorObj_extendTensorObjExtendZeroIso_hom_f {n : ℕ} {n' : ℤ}
    (hn : (ComplexShape.embeddingUpIntLE N).f n = n') (p q : ℕ)
    (h : (ComplexShape.embeddingUpIntLE N).f p + (ComplexShape.embeddingUpIntLE 0).f q = n') :
    ιTensorObj (A.extend (ComplexShape.embeddingUpIntLE N))
        (B.extend (ComplexShape.embeddingUpIntLE 0)) _ _ n' h ≫
        (extendTensorObjExtendZeroIso N A B).hom.f n' =
      (N * q).negOnePow • (((A.extendXIso _ rfl).hom ⊗ₘ (B.extendXIso _ rfl).hom) ≫
        ιTensorObj A B p q n (by
          have := (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero_right N).π_eq hn h
          simpa using this) ≫
          ((tensorObj A B).extendXIso _ hn).inv) := by
  rw [extendTensorObjExtendZeroIso, ιMapBifunctor_mapBifunctorExtendIso_hom_f,
    curriedTensor_map_app, curriedTensor_obj_map, tensorHom_def, Category.assoc]

/-- On the summand `A_p ⊗ B_q`, the inverse of `ChainComplex.extendTensorObjExtendZeroIso` is the
multiplication by `(N * q).negOnePow` followed by the inclusion of the summand of the tensor
product of the extensions, up to the identifications of the terms. -/
@[reassoc]
lemma ιTensorObj_extendXIso_inv_extendTensorObjExtendZeroIso_inv_f {n : ℕ} {n' : ℤ}
    (hn : (ComplexShape.embeddingUpIntLE N).f n = n') (p q : ℕ) (h : p + q = n) :
    ιTensorObj A B p q n h ≫ ((tensorObj A B).extendXIso _ hn).inv ≫
        (extendTensorObjExtendZeroIso N A B).inv.f n' =
      (N * q).negOnePow • (((A.extendXIso _ rfl).inv ⊗ₘ (B.extendXIso _ rfl).inv) ≫
        ιTensorObj (A.extend (ComplexShape.embeddingUpIntLE N))
          (B.extend (ComplexShape.embeddingUpIntLE 0)) _ _ n' (by
            simp only [ComplexShape.embeddingUpIntLE_f] at hn ⊢
            lia)) := by
  have := ιMapBifunctor_extendXIso_inv_mapBifunctorExtendIso_inv_f (curriedTensor C) A B
    (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero_right N) hn p q h
  rw [Int.units_inv_eq_self] at this
  rw [extendTensorObjExtendZeroIso, tensorHom_def, Category.assoc]
  simpa only [curriedTensor_map_app, curriedTensor_obj_map] using this

variable {A B} {A' B' : ChainComplex C ℕ} [HasTensor A' B']

/-- `ChainComplex.extendTensorObjExtendZeroIso` is natural in `A` and `B`. -/
@[reassoc]
lemma extendTensorObjExtendZeroIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') :
    tensorHom (extendMap f (ComplexShape.embeddingUpIntLE N))
        (extendMap g (ComplexShape.embeddingUpIntLE 0)) ≫
        (extendTensorObjExtendZeroIso N A' B').hom =
      (extendTensorObjExtendZeroIso N A B).hom ≫
        extendMap (tensorHom f g) (ComplexShape.embeddingUpIntLE N) :=
  mapBifunctorExtendIso_hom_naturality _ _ f g

end ExtendTensorObjExtendZero

section ExtendZeroTensorObjExtend

/-- The tensor product of the extensions of `A` along `ComplexShape.embeddingUpIntLE 0` and of `B`
along `ComplexShape.embeddingUpIntLE N` is the extension of `A ⊗ B` along
`ComplexShape.embeddingUpIntLE N`. On the summand `A_p ⊗ B_q` it is the identity, up to the
identifications of the terms (`ChainComplex.ιTensorObj_extendZeroTensorObjExtendIso_hom_f`). -/
def extendZeroTensorObjExtendIso :
    tensorObj (A.extend (ComplexShape.embeddingUpIntLE 0))
        (B.extend (ComplexShape.embeddingUpIntLE N)) ≅
      (tensorObj A B).extend (ComplexShape.embeddingUpIntLE N) :=
  mapBifunctorExtendIso (curriedTensor C) A B
    (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero N)

/-- On the summand `A_p ⊗ B_q`, `ChainComplex.extendZeroTensorObjExtendIso` is the inclusion of the
summand `A_p ⊗ B_q` of `A ⊗ B`, up to the identifications of the terms. -/
@[reassoc]
lemma ιTensorObj_extendZeroTensorObjExtendIso_hom_f {n : ℕ} {n' : ℤ}
    (hn : (ComplexShape.embeddingUpIntLE N).f n = n') (p q : ℕ)
    (h : (ComplexShape.embeddingUpIntLE 0).f p + (ComplexShape.embeddingUpIntLE N).f q = n') :
    ιTensorObj (A.extend (ComplexShape.embeddingUpIntLE 0))
        (B.extend (ComplexShape.embeddingUpIntLE N)) _ _ n' h ≫
        (extendZeroTensorObjExtendIso N A B).hom.f n' =
      ((A.extendXIso _ rfl).hom ⊗ₘ (B.extendXIso _ rfl).hom) ≫
        ιTensorObj A B p q n (by
          have := (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero N).π_eq hn h
          simpa using this) ≫
          ((tensorObj A B).extendXIso _ hn).inv := by
  rw [extendZeroTensorObjExtendIso, ιMapBifunctor_mapBifunctorExtendIso_hom_f, one_smul,
    curriedTensor_map_app, curriedTensor_obj_map, tensorHom_def, Category.assoc]

/-- On the summand `A_p ⊗ B_q`, the inverse of `ChainComplex.extendZeroTensorObjExtendIso` is the
inclusion of the summand of the tensor product of the extensions, up to the identifications of the
terms. -/
@[reassoc]
lemma ιTensorObj_extendXIso_inv_extendZeroTensorObjExtendIso_inv_f {n : ℕ} {n' : ℤ}
    (hn : (ComplexShape.embeddingUpIntLE N).f n = n') (p q : ℕ) (h : p + q = n) :
    ιTensorObj A B p q n h ≫ ((tensorObj A B).extendXIso _ hn).inv ≫
        (extendZeroTensorObjExtendIso N A B).inv.f n' =
      ((A.extendXIso _ rfl).inv ⊗ₘ (B.extendXIso _ rfl).inv) ≫
        ιTensorObj (A.extend (ComplexShape.embeddingUpIntLE 0))
          (B.extend (ComplexShape.embeddingUpIntLE N)) _ _ n' (by
            simp only [ComplexShape.embeddingUpIntLE_f] at hn ⊢
            lia) := by
  have := ιMapBifunctor_extendXIso_inv_mapBifunctorExtendIso_inv_f (curriedTensor C) A B
    (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero N) hn p q h
  rw [inv_one, one_smul] at this
  rw [extendZeroTensorObjExtendIso, tensorHom_def, Category.assoc]
  simpa only [curriedTensor_map_app, curriedTensor_obj_map] using this

variable {A B} {A' B' : ChainComplex C ℕ} [HasTensor A' B']

/-- `ChainComplex.extendZeroTensorObjExtendIso` is natural in `A` and `B`. -/
@[reassoc]
lemma extendZeroTensorObjExtendIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') :
    tensorHom (extendMap f (ComplexShape.embeddingUpIntLE 0))
        (extendMap g (ComplexShape.embeddingUpIntLE N)) ≫
        (extendZeroTensorObjExtendIso N A' B').hom =
      (extendZeroTensorObjExtendIso N A B).hom ≫
        extendMap (tensorHom f g) (ComplexShape.embeddingUpIntLE N) :=
  mapBifunctorExtendIso_hom_naturality _ _ f g

end ExtendZeroTensorObjExtend

section Associator

variable (K₁ K₂ K₃ : ChainComplex C ℕ)
  [HasTensor K₁ K₂] [HasTensor K₂ K₃] [HasTensor (tensorObj K₁ K₂) K₃]
  [HasTensor K₁ (tensorObj K₂ K₃)] [HasGoodTensor₁₂ K₁ K₂ K₃] [HasGoodTensor₂₃ K₁ K₂ K₃]
  [HasTensor (tensorObj (K₁.extend (ComplexShape.embeddingUpIntLE N))
    (K₂.extend (ComplexShape.embeddingUpIntLE 0))) (K₃.extend (ComplexShape.embeddingUpIntLE 0))]
  [HasTensor (K₁.extend (ComplexShape.embeddingUpIntLE N))
    (tensorObj (K₂.extend (ComplexShape.embeddingUpIntLE 0))
      (K₃.extend (ComplexShape.embeddingUpIntLE 0)))]
  [HasGoodTensor₁₂ (K₁.extend (ComplexShape.embeddingUpIntLE N))
    (K₂.extend (ComplexShape.embeddingUpIntLE 0)) (K₃.extend (ComplexShape.embeddingUpIntLE 0))]
  [HasGoodTensor₂₃ (K₁.extend (ComplexShape.embeddingUpIntLE N))
    (K₂.extend (ComplexShape.embeddingUpIntLE 0)) (K₃.extend (ComplexShape.embeddingUpIntLE 0))]

/-- The isomorphisms `ChainComplex.extendTensorObjExtendZeroIso` and
`ChainComplex.extendZeroTensorObjExtendIso` are compatible with the associators: the two ways of
going from `(ext N K₁ ⊗ ext 0 K₂) ⊗ ext 0 K₃` to `ext N (K₁ ⊗ (K₂ ⊗ K₃))`, where `ext k` is the
extension along `ComplexShape.embeddingUpIntLE k`, agree. The first goes through
`ext N ((K₁ ⊗ K₂) ⊗ K₃)` and ends with the extension of the associator of `K₁`, `K₂`, `K₃`; the
second starts with the associator of the extensions and goes through `ext N K₁ ⊗ ext 0 (K₂ ⊗ K₃)`.
On the summand `K₁_p ⊗ K₂_q ⊗ K₃_r` both are the associator there, multiplied by
`(N * (q + r)).negOnePow`, up to the identifications of the terms. For `N = 0` there is no sign. -/
theorem extendTensorObjExtendZeroIso_associativity :
    tensorHom (extendTensorObjExtendZeroIso N K₁ K₂).hom
        (𝟙 (K₃.extend (ComplexShape.embeddingUpIntLE 0))) ≫
      (extendTensorObjExtendZeroIso N (tensorObj K₁ K₂) K₃).hom ≫
        extendMap (associator K₁ K₂ K₃).hom (ComplexShape.embeddingUpIntLE N) =
    (associator (K₁.extend (ComplexShape.embeddingUpIntLE N))
        (K₂.extend (ComplexShape.embeddingUpIntLE 0))
        (K₃.extend (ComplexShape.embeddingUpIntLE 0))).hom ≫
      tensorHom (𝟙 (K₁.extend (ComplexShape.embeddingUpIntLE N)))
        (extendZeroTensorObjExtendIso 0 K₂ K₃).hom ≫
        (extendTensorObjExtendZeroIso N K₁ (tensorObj K₂ K₃)).hom := by
  ext j : 1
  apply mapBifunctor₁₂.hom_ext
  intro i₁ i₂ i₃ h
  by_cases hi : (∃ p, (ComplexShape.embeddingUpIntLE N).f p = i₁) ∧
    (∃ q, (ComplexShape.embeddingUpIntLE 0).f q = i₂) ∧
    ∃ r, (ComplexShape.embeddingUpIntLE 0).f r = i₃
  swap
  · apply IsZero.eq_of_src
    by_cases h₁₂ : (∃ p, (ComplexShape.embeddingUpIntLE N).f p = i₁) ∧
        ∃ q, (ComplexShape.embeddingUpIntLE 0).f q = i₂
    · exact ((curriedTensor C).obj _).map_isZero
        (K₃.isZero_extend_X _ i₃ fun r hr ↦ hi ⟨h₁₂.1, h₁₂.2, r, hr⟩)
    · exact ((curriedTensor C).map_isZero (isZero_mapBifunctorHomologicalComplex_extend_X_X
        (curriedTensor C) _ _ K₁ K₂ i₁ i₂ h₁₂)).obj _
  obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩, ⟨r, rfl⟩⟩ := hi
  have hj : (ComplexShape.embeddingUpIntLE N).f (p + q + r) = j := by
    simp [ComplexShape.r] at h ⊢; lia
  -- Mathlib builds `HomologicalComplex.associator` from `mapBifunctorAssociatorX` and states its
  -- values on summands only for the latter, so we unfold it.
  simp only [comp_f, HomologicalComplex.associator, mapBifunctorAssociator,
    Hom.isoOfComponents_hom_f]
  rw [ι_mapBifunctorAssociatorX_hom_assoc,
    mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ _ _ _ ((ComplexShape.embeddingUpIntLE N).f (p + q)) j
    (by simp; lia) (by simp [ComplexShape.r] at h ⊢; lia)]
  rw [mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ _ _ _ ((ComplexShape.embeddingUpIntLE 0).f (q + r)) j
    (by simp; lia) (by simp [ComplexShape.r] at h ⊢; lia)]
  simp only [Category.assoc, ι_mapBifunctorMap_assoc, HomologicalComplex.id_f]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, curriedTensor_obj_obj,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [← comp_whiskerRight_assoc, ιTensorObj_extendTensorObjExtendZeroIso_hom_f N K₁ K₂ rfl,
    ιTensorObj_extendTensorObjExtendZeroIso_hom_f_assoc N _ K₃ hj, extendMap_f _ _ hj]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc,
    ιTensorObj_extendZeroTensorObjExtendIso_hom_f 0 K₂ K₃ rfl,
    ιTensorObj_extendTensorObjExtendZeroIso_hom_f N K₁ _ hj]
  have hs : (N * r).negOnePow * (N * q).negOnePow = (N * ↑(q + r)).negOnePow := by
    rw [← Int.negOnePow_add, Nat.cast_add, mul_add, add_comm]
  simp only [Units.smul_def, zsmul_whiskerRight, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, hs, Category.assoc, Iso.inv_hom_id_assoc,
    curriedAssociatorNatIso_hom_app_app_app]
  congr 1
  -- The associator of `K₁`, `K₂`, `K₃` on the summand `K₁_p ⊗ K₂_q ⊗ K₃_r`. Tau Ceti's
  -- `HomologicalComplex.ι_ι_associator_hom` says this when all tensor products of graded objects
  -- exist, which is not assumed here; this is its proof in the present setting.
  have key : ιTensorObj K₁ K₂ p q (p + q) rfl ▷ K₃.X r ≫
      ιTensorObj (tensorObj K₁ K₂) K₃ (p + q) r (p + q + r) rfl ≫
        (mapBifunctorAssociatorX (curriedAssociatorNatIso C) K₁ K₂ K₃ (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) (ComplexShape.down ℕ) (p + q + r)).hom =
      (α_ _ _ _).hom ≫ K₁.X p ◁ ιTensorObj K₂ K₃ q r (q + r) rfl ≫
        ιTensorObj K₁ (tensorObj K₂ K₃) p (q + r) (p + q + r) (add_assoc p q r).symm := by
    have h₁₂ := mapBifunctor₁₂.ι_eq (curriedTensor C) (curriedTensor C) K₁ K₂ K₃
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q r (p + q) (p + q + r) rfl rfl
    have h₂₃ := mapBifunctor₂₃.ι_eq (curriedTensor C) (curriedTensor C) K₁ K₂ K₃
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q r (q + r) (p + q + r)
      rfl (add_assoc p q r).symm
    simp only [curriedTensor_map_app, curriedTensor_obj_map] at h₁₂ h₂₃
    rw [← reassoc_of% h₁₂, ← h₂₃, ι_mapBifunctorAssociatorX_hom,
      curriedAssociatorNatIso_hom_app_app_app]
  simp only [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
    ← associator_naturality_assoc]
  simp only [Hom.isoOfComponents_hom_f]
  rw [reassoc_of% key]

end Associator

end ChainComplex

end
