/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import SymplecticGeometry.Algebra.Homology.Embedding.MapBifunctor
import SymplecticGeometry.Algebra.Homology.Monoidal.Associator
import TauCeti.Algebra.Homology.Bifunctor.Basic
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

`ChainComplex.extendCross N s` reads a map `s : A ⊗ B ⟶ K` of chain complexes over `ℕ` in cochain
degrees: it is `ChainComplex.extendTensorObjExtendZeroIso` followed by the extension of `s`.
`ChainComplex.extendZeroCross N s` does the same with `ChainComplex.extendZeroTensorObjExtendIso`,
with no sign.

## Main definitions

* `ChainComplex.extendTensorObjExtendZeroIso`, `ChainComplex.extendZeroTensorObjExtendIso`.
* `ChainComplex.extendCross`, `ChainComplex.extendZeroCross`: a map out of `A ⊗ B` read in
  cochain degrees.

## Main results

* `ChainComplex.ιTensorObj_extendTensorObjExtendZeroIso_hom_f`,
  `ChainComplex.ιTensorObj_extendXIso_inv_extendTensorObjExtendZeroIso_inv_f`,
  `ChainComplex.ιTensorObj_extendZeroTensorObjExtendIso_hom_f`,
  `ChainComplex.ιTensorObj_extendXIso_inv_extendZeroTensorObjExtendIso_inv_f`: the isomorphisms
  on summands.
* `ChainComplex.extendTensorObjExtendZeroIso_hom_naturality`,
  `ChainComplex.extendZeroTensorObjExtendIso_hom_naturality`: their naturality.
* `ChainComplex.extendCross_naturality`, `ChainComplex.extendZeroCross_naturality`: a square of
  maps out of tensor products gives the square of their extensions.
* `ChainComplex.extendTensorObjExtendZeroIso_associativity`: their compatibility with the
  associators, from `(ext N K₁ ⊗ ext 0 K₂) ⊗ ext 0 K₃` to `ext N (K₁ ⊗ (K₂ ⊗ K₃))`. It is checked
  on each summand `K₁_p ⊗ K₂_q ⊗ K₃_r`, where both sides are the associator times
  `(N * (q + r)).negOnePow`; the associator of complexes on a summand is
  `HomologicalComplex.ιTensorObj_ιTensorObj_associator_hom_f`.
* `ChainComplex.extendCross_assoc`: an associativity of maps out of tensor products gives the
  same associativity of their extensions by `ChainComplex.extendCross`, with
  `ChainComplex.extendZeroCross 0` for the product of the last two factors.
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

variable {K K' : ChainComplex C ℕ}

/-- A map `s : A ⊗ B ⟶ K` of chain complexes over `ℕ`, read in cochain degrees: the map from the
tensor product of the extensions of `A` along `ComplexShape.embeddingUpIntLE N` and of `B` along
`ComplexShape.embeddingUpIntLE 0` to the extension of `K` along `ComplexShape.embeddingUpIntLE N`,
that is `ChainComplex.extendTensorObjExtendZeroIso` followed by the extension of `s`. On the
summand `A_p ⊗ B_q` it is `(N * q).negOnePow` times `s`, up to the identifications of the terms
(`ChainComplex.ιTensorObj_extendCross_f`). -/
def extendCross (s : tensorObj A B ⟶ K) :
    tensorObj (A.extend (ComplexShape.embeddingUpIntLE N))
        (B.extend (ComplexShape.embeddingUpIntLE 0)) ⟶
      K.extend (ComplexShape.embeddingUpIntLE N) :=
  (extendTensorObjExtendZeroIso N A B).hom ≫ extendMap s (ComplexShape.embeddingUpIntLE N)

lemma extendCross_def (s : tensorObj A B ⟶ K) :
    extendCross N s =
      (extendTensorObjExtendZeroIso N A B).hom ≫ extendMap s (ComplexShape.embeddingUpIntLE N) :=
  (rfl)

/-- On the summand `A_p ⊗ B_q`, `ChainComplex.extendCross N s` is the multiplication by
`(N * q).negOnePow` followed by `s` restricted to the summand `A_p ⊗ B_q` of `A ⊗ B`, up to the
identifications of the terms. -/
@[reassoc]
lemma ιTensorObj_extendCross_f (s : tensorObj A B ⟶ K) {n : ℕ} {n' : ℤ}
    (hn : (ComplexShape.embeddingUpIntLE N).f n = n') (p q : ℕ)
    (h : (ComplexShape.embeddingUpIntLE N).f p + (ComplexShape.embeddingUpIntLE 0).f q = n') :
    ιTensorObj (A.extend (ComplexShape.embeddingUpIntLE N))
        (B.extend (ComplexShape.embeddingUpIntLE 0)) _ _ n' h ≫ (extendCross N s).f n' =
      (N * q).negOnePow • (((A.extendXIso _ rfl).hom ⊗ₘ (B.extendXIso _ rfl).hom) ≫
        ιTensorObj A B p q n (by
          have := (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero_right N).π_eq hn h
          simpa using this) ≫
          s.f n ≫ (K.extendXIso _ hn).inv) := by
  rw [extendCross_def, comp_f, ιTensorObj_extendTensorObjExtendZeroIso_hom_f_assoc N A B hn p q h,
    extendMap_f s _ hn]
  simp

/-- `ChainComplex.extendCross` of a composite `s ≫ h` is `ChainComplex.extendCross N s` followed
by the extension of `h`. -/
@[reassoc]
lemma extendCross_comp (s : tensorObj A B ⟶ K) (h : K ⟶ K') :
    extendCross N (s ≫ h) = extendCross N s ≫ extendMap h (ComplexShape.embeddingUpIntLE N) := by
  rw [extendCross_def, extendCross_def, extendMap_comp, Category.assoc]

/-- `ChainComplex.extendCross` is natural: a square `(f ⊗ g) ≫ s' = s ≫ h` of chain complexes over
`ℕ` gives the square of their extensions. -/
@[reassoc]
lemma extendCross_naturality {f : A ⟶ A'} {g : B ⟶ B'} {h : K ⟶ K'}
    {s : tensorObj A B ⟶ K} {s' : tensorObj A' B' ⟶ K'} (w : tensorHom f g ≫ s' = s ≫ h) :
    tensorHom (extendMap f (ComplexShape.embeddingUpIntLE N))
        (extendMap g (ComplexShape.embeddingUpIntLE 0)) ≫ extendCross N s' =
      extendCross N s ≫ extendMap h (ComplexShape.embeddingUpIntLE N) := by
  rw [← extendCross_comp, ← w, extendCross_def, extendCross_def,
    extendTensorObjExtendZeroIso_hom_naturality_assoc, extendMap_comp]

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

variable {K K' : ChainComplex C ℕ}

/-- A map `s : A ⊗ B ⟶ K` of chain complexes over `ℕ`, read in cochain degrees with the shift on
the second factor: the map from the tensor product of the extensions of `A` along
`ComplexShape.embeddingUpIntLE 0` and of `B` along `ComplexShape.embeddingUpIntLE N` to the
extension of `K` along `ComplexShape.embeddingUpIntLE N`, that is
`ChainComplex.extendZeroTensorObjExtendIso` followed by the extension of `s`. On the summand
`A_p ⊗ B_q` it is `s`, with no sign, up to the identifications of the terms
(`ChainComplex.ιTensorObj_extendZeroCross_f`). -/
def extendZeroCross (s : tensorObj A B ⟶ K) :
    tensorObj (A.extend (ComplexShape.embeddingUpIntLE 0))
        (B.extend (ComplexShape.embeddingUpIntLE N)) ⟶
      K.extend (ComplexShape.embeddingUpIntLE N) :=
  (extendZeroTensorObjExtendIso N A B).hom ≫ extendMap s (ComplexShape.embeddingUpIntLE N)

lemma extendZeroCross_def (s : tensorObj A B ⟶ K) :
    extendZeroCross N s =
      (extendZeroTensorObjExtendIso N A B).hom ≫ extendMap s (ComplexShape.embeddingUpIntLE N) :=
  (rfl)

/-- On the summand `A_p ⊗ B_q`, `ChainComplex.extendZeroCross N s` is `s` restricted to the
summand `A_p ⊗ B_q` of `A ⊗ B`, with no sign, up to the identifications of the terms. -/
@[reassoc]
lemma ιTensorObj_extendZeroCross_f (s : tensorObj A B ⟶ K) {n : ℕ} {n' : ℤ}
    (hn : (ComplexShape.embeddingUpIntLE N).f n = n') (p q : ℕ)
    (h : (ComplexShape.embeddingUpIntLE 0).f p + (ComplexShape.embeddingUpIntLE N).f q = n') :
    ιTensorObj (A.extend (ComplexShape.embeddingUpIntLE 0))
        (B.extend (ComplexShape.embeddingUpIntLE N)) _ _ n' h ≫ (extendZeroCross N s).f n' =
      ((A.extendXIso _ rfl).hom ⊗ₘ (B.extendXIso _ rfl).hom) ≫
        ιTensorObj A B p q n (by
          have := (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero N).π_eq hn h
          simpa using this) ≫
          s.f n ≫ (K.extendXIso _ hn).inv := by
  rw [extendZeroCross_def, comp_f,
    ιTensorObj_extendZeroTensorObjExtendIso_hom_f_assoc N A B hn p q h, extendMap_f s _ hn]
  simp

/-- `ChainComplex.extendZeroCross` of a composite `s ≫ h` is `ChainComplex.extendZeroCross N s`
followed by the extension of `h`. -/
@[reassoc]
lemma extendZeroCross_comp (s : tensorObj A B ⟶ K) (h : K ⟶ K') :
    extendZeroCross N (s ≫ h) =
      extendZeroCross N s ≫ extendMap h (ComplexShape.embeddingUpIntLE N) := by
  rw [extendZeroCross_def, extendZeroCross_def, extendMap_comp, Category.assoc]

/-- `ChainComplex.extendZeroCross` is natural: a square `(f ⊗ g) ≫ s' = s ≫ h` of chain complexes
over `ℕ` gives the square of their extensions. -/
@[reassoc]
lemma extendZeroCross_naturality {f : A ⟶ A'} {g : B ⟶ B'} {h : K ⟶ K'}
    {s : tensorObj A B ⟶ K} {s' : tensorObj A' B' ⟶ K'} (w : tensorHom f g ≫ s' = s ≫ h) :
    tensorHom (extendMap f (ComplexShape.embeddingUpIntLE 0))
        (extendMap g (ComplexShape.embeddingUpIntLE N)) ≫ extendZeroCross N s' =
      extendZeroCross N s ≫ extendMap h (ComplexShape.embeddingUpIntLE N) := by
  rw [← extendZeroCross_comp, ← w, extendZeroCross_def, extendZeroCross_def,
    extendZeroTensorObjExtendIso_hom_naturality_assoc, extendMap_comp]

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
  simp only [comp_f]
  rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ _ _ _ ((ComplexShape.embeddingUpIntLE N).f (p + q)) j
    (by simp; lia) (by simp [ComplexShape.r] at h ⊢; lia)]
  simp only [curriedTensor_map_app, Category.assoc]
  rw [ιTensorObj_ιTensorObj_associator_hom_f_assoc _ _ _ _ _ _ _
    ((ComplexShape.embeddingUpIntLE 0).f (q + r)) _ _ (by simp; lia) _
    (by simp [ComplexShape.r] at h ⊢; lia)]
  simp only [ι_mapBifunctorMap_assoc, HomologicalComplex.id_f, curriedTensor_map_app,
    curriedTensor_obj_map, curriedTensor_obj_obj, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [← comp_whiskerRight_assoc, ιTensorObj_extendTensorObjExtendZeroIso_hom_f N K₁ K₂ rfl,
    ιTensorObj_extendTensorObjExtendZeroIso_hom_f_assoc N _ K₃ hj, extendMap_f _ _ hj]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc,
    ιTensorObj_extendZeroTensorObjExtendIso_hom_f 0 K₂ K₃ rfl,
    ιTensorObj_extendTensorObjExtendZeroIso_hom_f N K₁ _ hj]
  have hs : (N * r).negOnePow * (N * q).negOnePow = (N * ↑(q + r)).negOnePow := by
    rw [← Int.negOnePow_add, Nat.cast_add, mul_add, add_comm]
  simp only [Units.smul_def, zsmul_whiskerRight, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, hs, Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  simp only [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
    ← associator_naturality_assoc, ιTensorObj_ιTensorObj_associator_hom_f_assoc]

variable {N K₁ K₂ K₃} {K K' K'' L : ChainComplex C ℕ} [HasTensor K K₃] [HasTensor K₁ L]

/-- `ChainComplex.extendCross` is associative: if two products `s : K₁ ⊗ K₂ ⟶ K` and
`s' : K ⊗ K₃ ⟶ K'`, followed by `h : K' ⟶ K''`, agree with the associator followed by
`t : K₂ ⊗ K₃ ⟶ L` and `u : K₁ ⊗ L ⟶ K''`, then the same holds for their extensions, with `t` read
in cochain degrees by `ChainComplex.extendZeroCross 0`. It is
`ChainComplex.extendTensorObjExtendZeroIso_associativity` together with the naturality of
`ChainComplex.extendTensorObjExtendZeroIso`. On the summand `K₁_p ⊗ K₂_q ⊗ K₃_r` the left side has
the sign `(N * q).negOnePow * (N * r).negOnePow` and the right side `(N * (q + r)).negOnePow`,
which agree. -/
theorem extendCross_assoc (s : tensorObj K₁ K₂ ⟶ K) (s' : tensorObj K K₃ ⟶ K') (h : K' ⟶ K'')
    (t : tensorObj K₂ K₃ ⟶ L) (u : tensorObj K₁ L ⟶ K'')
    (w : tensorHom s (𝟙 K₃) ≫ s' ≫ h = (associator K₁ K₂ K₃).hom ≫ tensorHom (𝟙 K₁) t ≫ u) :
    tensorHom (extendCross N s) (𝟙 (K₃.extend (ComplexShape.embeddingUpIntLE 0))) ≫
        extendCross N s' ≫ extendMap h (ComplexShape.embeddingUpIntLE N) =
      (associator (K₁.extend (ComplexShape.embeddingUpIntLE N))
          (K₂.extend (ComplexShape.embeddingUpIntLE 0))
          (K₃.extend (ComplexShape.embeddingUpIntLE 0))).hom ≫
        tensorHom (𝟙 (K₁.extend (ComplexShape.embeddingUpIntLE N))) (extendZeroCross 0 t) ≫
          extendCross N u := by
  have hn₁ := extendTensorObjExtendZeroIso_hom_naturality N s (𝟙 K₃)
  have hn₂ := extendTensorObjExtendZeroIso_hom_naturality N (𝟙 K₁) t
  have hA := extendTensorObjExtendZeroIso_associativity N K₁ K₂ K₃
  rw [extendMap_id] at hn₁ hn₂
  dsimp only [HomologicalComplex.tensorHom] at hn₁ hn₂ hA w ⊢
  rw [extendCross_def, extendCross_def, extendCross_def, extendZeroCross_def,
    ← Category.id_comp (𝟙 (K₃.extend _)), ← Category.id_comp (𝟙 (K₁.extend _))]
  simp only [mapBifunctorMap_comp, Category.assoc]
  rw [reassoc_of% hn₁, ← extendMap_comp, ← extendMap_comp, w, extendMap_comp, extendMap_comp,
    reassoc_of% hA, reassoc_of% hn₂]

end Associator

end ChainComplex

end
