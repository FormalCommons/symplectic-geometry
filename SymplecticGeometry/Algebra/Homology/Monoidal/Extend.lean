/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import SymplecticGeometry.Algebra.Homology.Embedding.MapBifunctor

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

end ChainComplex

end
