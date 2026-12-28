/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.Monoidal
public import SymplecticGeometry.Algebra.Homology.Bifunctor
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.Algebra.Homology.Bifunctor.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
import TauCeti.Algebra.Homology.Monoidal.Summand
import SymplecticGeometry.Algebra.Homology.TotalComplex.MappingCone

/-!
# Mapping cones and bifunctors of cochain complexes

Let `φ : K ⟶ L` be a morphism of cochain complexes indexed by `ℤ`, `M` a cochain complex, and
`F` a bifunctor that is additive in each variable. This file constructs the isomorphism
`CochainComplex.mapBifunctorMappingCone₁Iso F φ M` between `mapBifunctor (mappingCone φ) M F`
and the mapping cone of `mapBifunctorMap φ (𝟙 M) F`. It needs only `HasMapBifunctor K M F`
and `HasMapBifunctor L M F`: the instance `CochainComplex.hasMapBifunctor_mappingCone` derives
`HasMapBifunctor (mappingCone φ) M F` from them. For the tensor product of complexes
(`F = curriedTensor C`, where `HomologicalComplex.tensorObj` and `HomologicalComplex.tensorHom`
are abbreviations of `mapBifunctor` and `mapBifunctorMap`) this is an isomorphism
`mappingCone φ ⊗ M ≅ mappingCone (φ ▷ M)`; Tau Ceti's
`HomologicalComplex.whiskerRight_eq_mapBifunctorMap` identifies `φ ▷ M` with
`mapBifunctorMap φ (𝟙 M) (curriedTensor C)`, so that the lemmas below apply to it.

The isomorphism is put together from existing comparisons. Write `G` for the functor
`X ↦ F(X, M)` to cochain complexes, `((F.flip.mapHomologicalComplex _).obj M).asFunctor`
built from Mathlib's `HomologicalComplex.asFunctor`, so that the bicomplex `F(K, M)` is the
image of `K` by `G`
(`CategoryTheory.Functor.mapBifunctorHomologicalComplexObjObjIso`). Then
* Mathlib's `CochainComplex.mappingCone.mapHomologicalComplexIso` identifies the image of
  `mappingCone φ` by `G` with the horizontal mapping cone of the image of `φ`;
* Tau Ceti's `HomologicalComplex₂.totalMappingConeIso` identifies the total complex of that
  horizontal mapping cone with the mapping cone of the total map.

In degree `n`, the summand `F(K^{p+1} ⊕ L^p, M^q)` with `p + q = n` of the left side goes to
the summands `F(K^{p+1}, M^q)` of `(mapBifunctor K M F)^{n+1}` and `F(L^p, M^q)` of
`(mapBifunctor L M F)^n` of the right side, without signs
(`CochainComplex.ι_mapBifunctorMappingCone₁Iso_hom_f`). No sign appears because, with
Mathlib's conventions, the sign of the total complex falls on the second variable, so that
`mapBifunctor (K⟦1⟧) M F ≅ (mapBifunctor K M F)⟦1⟧` (`CochainComplex.mapBifunctorShift₁Iso`)
has no sign either.

The isomorphism is compatible with
* the inclusions of `mapBifunctor L M F` (`CochainComplex.mapBifunctorMappingCone₁Iso_inr`);
* the third morphisms of the standard triangles, through `CochainComplex.mapBifunctorShift₁Iso`
  (`CochainComplex.mapBifunctorMappingCone₁Iso_hom_triangle_mor₃`);
* the maps of mapping cones induced by commutative squares, together with morphisms in the
  second variable (`CochainComplex.mapBifunctorMappingCone₁Iso_hom_naturality`).
These are checked on the summands of the total complex, from the formula in each degree.

For the tensor product, `CochainComplex.mapBifunctorMappingCone₁Iso_inr_whiskerRight`,
`CochainComplex.mapBifunctorMappingCone₁Iso_hom_triangle_mor₃_whiskerRight` and
`CochainComplex.mapBifunctorMappingCone₁Iso_hom_naturality_tensorHom` state these three
compatibilities with `▷` and `⊗ₘ` in place of `mapBifunctorMap`, so that they apply by `rw` to
morphisms written in the monoidal notation. Likewise,
`CochainComplex.inr_mapBifunctorMappingCone₁Iso_inv_whiskerRight` gives the inverse of the
isomorphism on `inr (φ ▷ M)`.

The isomorphism is also compatible with the associator of a monoidal category of cochain
complexes (`CochainComplex.mapBifunctorMappingCone₁Iso_hom_associator`): moving `M` and then `N`
into the cone of `φ` agrees with moving `M ⊗ N` into it, up to the associators of `K` and `L`.
On the summand `(mappingCone φ)^p ⊗ M^q ⊗ N^r` this uses Tau Ceti's
`HomologicalComplex.mapBifunctor₁₂.ι_eq_whiskerRight` and `HomologicalComplex.ι_ι_associator_hom`,
as in `ChainComplex.extendTensorObjExtendZeroIso_associativity`. With the naturality of the
isomorphism, it gives `CochainComplex.mapBifunctorMappingCone₁Iso_hom_map_associativity`: two
products into mapping cones built from maps of cones agree as soon as their components on `K` and
on `L` do.
-/

public section

noncomputable section

open CategoryTheory Limits Category Preadditive HomologicalComplex

namespace CochainComplex

open mappingCone

section Bifunctor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [HasBinaryBiproducts C₁] [Preadditive C₂] [Preadditive D]
  [HasBinaryBiproducts D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁, (F.obj X₁).Additive]

variable {K L : CochainComplex C₁ ℤ} (φ : K ⟶ L) (M : CochainComplex C₂ ℤ)
  [HasMapBifunctor K M F] [HasMapBifunctor L M F]

/-- If `F(K, M)` and `F(L, M)` have total complexes, so does `F(mappingCone φ, M)`: the
bicomplex `F(mappingCone φ, M)` is the horizontal mapping cone of the morphism of bicomplexes
induced by `φ`, whose total complex exists by `HomologicalComplex₂.hasTotal_mappingCone`. -/
instance hasMapBifunctor_mappingCone : HasMapBifunctor (mappingCone φ) M F :=
  HomologicalComplex₂.hasTotal_of_iso
    (F.mapBifunctorHomologicalComplexObjObjIso _ _ M (mappingCone φ) ≪≫
      mapHomologicalComplexIso φ ((F.flip.mapHomologicalComplex _).obj M).asFunctor).symm _

/-- The isomorphism `mapBifunctor (mappingCone φ) M F ≅ mappingCone (mapBifunctorMap φ (𝟙 M) F)`;
for the tensor product, `mappingCone φ ⊗ M ≅ mappingCone (φ ▷ M)`. -/
def mapBifunctorMappingCone₁Iso :
    mapBifunctor (mappingCone φ) M F ≅ mappingCone (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) :=
  HomologicalComplex₂.total.mapIso
      (F.mapBifunctorHomologicalComplexObjObjIso _ _ M (mappingCone φ) ≪≫
        mapHomologicalComplexIso φ ((F.flip.mapHomologicalComplex _).obj M).asFunctor) _ ≪≫
    (HomologicalComplex₂.totalMappingConeIso
      ((((F.flip.mapHomologicalComplex _).obj M).asFunctor.mapHomologicalComplex _).map
        φ)).symm ≪≫
    mappingCone.mapIso
      (HomologicalComplex₂.total.mapIso (F.mapBifunctorHomologicalComplexObjObjIso _ _ M K).symm _)
      (HomologicalComplex₂.total.mapIso (F.mapBifunctorHomologicalComplexObjObjIso _ _ M L).symm _)
      (by
        rw [HomologicalComplex₂.total.mapIso_hom, HomologicalComplex₂.total.mapIso_hom,
          Iso.symm_hom, Iso.symm_hom, mapBifunctorMap, CategoryTheory.Functor.map_id, comp_id,
          ← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
        congr 1
        rw [Iso.comp_inv_eq, assoc,
          Functor.mapBifunctorHomologicalComplexObjObjIso_hom_naturality, Iso.inv_hom_id_assoc])

/-- On the summand `F((mappingCone φ)^p, M^q)` of `(mapBifunctor (mappingCone φ) M F)^n`,
`mapBifunctorMappingCone₁Iso` is the sum of the maps induced by `fst φ` and `snd φ`, followed by
`inl` and `inr`, without signs. -/
@[reassoc]
lemma ι_mapBifunctorMappingCone₁Iso_hom_f (p q n : ℤ) (h : p + q = n) :
    ιMapBifunctor (mappingCone φ) M F p q n h ≫ (mapBifunctorMappingCone₁Iso F φ M).hom.f n =
      (F.map ((fst φ).val.v p (p + 1) rfl)).app (M.X q) ≫
        ιMapBifunctor K M F (p + 1) q (n + 1) (by omega) ≫
          (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) +
      (F.map ((snd φ).v p p (add_zero p))).app (M.X q) ≫ ιMapBifunctor L M F p q n h ≫
        (inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).f n := by
  simp only [mapBifunctorMappingCone₁Iso, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex₂.total.mapIso_hom, mapIso_hom, HomologicalComplex.comp_f,
    HomologicalComplex₂.total.map_comp, assoc]
  rw [HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ιTotal_map_assoc]
  simp only [mapHomologicalComplexIso, Hom.isoOfComponents_hom_f,
    mapHomologicalComplexXIso_eq _ _ p (p + 1) rfl, mapHomologicalComplexXIso'_hom,
    HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, add_comp, assoc,
    HomologicalComplex₂.inl_v_f_ιTotal_totalMappingConeIso_inv_f_assoc _ (p + 1) p q n rfl
      (by omega),
    HomologicalComplex₂.inr_f_f_ιTotal_totalMappingConeIso_inv_f_assoc, inl_v_map_f, inr_f_map_f]
  simp only [Functor.mapBifunctorHomologicalComplexObjObjIso_hom_f_f,
    HomologicalComplex.asFunctor_map_f, Functor.mapHomologicalComplex_obj_X,
    ιTotal_total_map_mapBifunctorHomologicalComplexObjObjIso_inv_f_assoc]
  -- the identity is that of the summand `F((mappingCone φ)^p, M^q)`
  exact id_comp _

/-- `mapBifunctorMappingCone₁Iso` sends `mapBifunctorMap (inr φ) (𝟙 M) F` to the inclusion
`inr` of `mapBifunctor L M F` into the mapping cone of `mapBifunctorMap φ (𝟙 M) F`. -/
@[reassoc (attr := simp)]
lemma mapBifunctorMappingCone₁Iso_inr :
    mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ) ≫ (mapBifunctorMappingCone₁Iso F φ M).hom =
      inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) := by
  ext n p q h
  dsimp at h
  simp only [HomologicalComplex.comp_f, ι_mapBifunctorMap_assoc, HomologicalComplex.id_f,
    CategoryTheory.Functor.map_id, ι_mapBifunctorMappingCone₁Iso_hom_f, comp_add,
    ← NatTrans.comp_app_assoc, ← F.map_comp, inr_f_fst_v, inr_f_snd_v, F.map_zero, F.map_id,
    NatTrans.app_zero, NatTrans.id_app, zero_comp, id_comp, zero_add]

/-- The inverse of `mapBifunctorMappingCone₁Iso` restricts to `mapBifunctorMap (inr φ) (𝟙 M) F`
on `mapBifunctor L M F`. -/
@[reassoc (attr := simp)]
lemma inr_mapBifunctorMappingCone₁Iso_inv :
    inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) ≫ (mapBifunctorMappingCone₁Iso F φ M).inv =
      mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ) := by
  rw [← mapBifunctorMappingCone₁Iso_inr, assoc, Iso.hom_inv_id, comp_id]

/-- On the summand `F(K^p, M^q)` of `(mapBifunctor K M F)^{n+1}`, followed by `inl`, the inverse
of `mapBifunctorMappingCone₁Iso` is induced by `inl φ`, without sign. -/
@[reassoc]
lemma ι_inl_mapBifunctorMappingCone₁Iso_inv_f (p p' q n : ℤ) (hp : p' + 1 = p)
    (h : p + q = n + 1) :
    ιMapBifunctor K M F p q (n + 1) h ≫
      (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) ≫
        (mapBifunctorMappingCone₁Iso F φ M).inv.f n =
      (F.map ((inl φ).v p p' (by omega))).app (M.X q) ≫
        ιMapBifunctor (mappingCone φ) M F p' q n (by omega) := by
  subst hp
  rw [← cancel_mono ((mapBifunctorMappingCone₁Iso F φ M).hom.f n), assoc, assoc,
    ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, comp_id, assoc,
    ι_mapBifunctorMappingCone₁Iso_hom_f]
  simp only [comp_add, ← NatTrans.comp_app_assoc, ← F.map_comp, inl_v_fst_v, inl_v_snd_v,
    F.map_id, F.map_zero, NatTrans.id_app, NatTrans.app_zero, zero_comp, add_zero, id_comp]

/-- `mapBifunctorMappingCone₁Iso` is compatible with the third morphisms of the standard
triangles of `φ` and of `mapBifunctorMap φ (𝟙 M) F`, through
`mapBifunctorShift₁Iso : mapBifunctor (K⟦1⟧) M F ≅ (mapBifunctor K M F)⟦1⟧`. -/
@[reassoc]
lemma mapBifunctorMappingCone₁Iso_hom_triangle_mor₃ :
    (mapBifunctorMappingCone₁Iso F φ M).hom ≫
        (triangle (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).mor₃ =
      mapBifunctorMap (K₁ := mappingCone φ) (L₁ := K⟦(1 : ℤ)⟧) (triangle φ).mor₃ (𝟙 M) F (.up ℤ) ≫
        (mapBifunctorShift₁Iso K M F 1).hom := by
  ext n p q h
  dsimp at h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ι_mapBifunctorMappingCone₁Iso_hom_f_assoc,
    ι_mapBifunctorMap_assoc,
    ι_mapBifunctorShift₁Iso_hom_f K M F 1 p q n h (p + 1) (n + 1) rfl rfl]
  simp only [add_comp, assoc, inl_v_triangle_mor₃_f, inr_f_triangle_mor₃_f, comp_zero, add_zero,
    comp_neg, HomologicalComplex.id_f, CategoryTheory.Functor.map_id, id_comp,
    ← NatTrans.comp_app_assoc, ← F.map_comp, triangle_mor₃_f_shiftFunctorObjXIso_hom,
    F.map_neg, NatTrans.app_neg, neg_comp]

variable {F} in
/-- `mapBifunctorMappingCone₁Iso` is natural: for a commutative square `φ₁ ≫ b = a ≫ φ₂` and a
morphism `g : M ⟶ M'`, it intertwines the morphism induced by `mappingCone.map φ₁ φ₂ a b comm`
and `g` with the map of mapping cones induced by `mapBifunctorMap a g F` and
`mapBifunctorMap b g F`. -/
@[reassoc]
lemma mapBifunctorMappingCone₁Iso_hom_naturality {K₁ L₁ K₂ L₂ : CochainComplex C₁ ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    {M M' : CochainComplex C₂ ℤ} (g : M ⟶ M')
    [HasMapBifunctor K₁ M F] [HasMapBifunctor L₁ M F] [HasMapBifunctor K₂ M' F]
    [HasMapBifunctor L₂ M' F] :
    mapBifunctorMap (map φ₁ φ₂ a b comm) g F (.up ℤ) ≫
        (mapBifunctorMappingCone₁Iso F φ₂ M').hom =
      (mapBifunctorMappingCone₁Iso F φ₁ M).hom ≫
        map _ _ (mapBifunctorMap a g F (.up ℤ)) (mapBifunctorMap b g F (.up ℤ))
          (by rw [← mapBifunctorMap_comp, ← mapBifunctorMap_comp, comm, id_comp, comp_id]) := by
  ext n p q h
  dsimp at h
  simp only [HomologicalComplex.comp_f, ι_mapBifunctorMap_assoc,
    ι_mapBifunctorMappingCone₁Iso_hom_f, ι_mapBifunctorMappingCone₁Iso_hom_f_assoc, comp_add,
    add_comp, assoc, inl_v_map_f, inr_f_map_f, NatTrans.naturality_assoc,
    ← NatTrans.comp_app_assoc, ← F.map_comp, map_f_fst_v, map_f_snd_v]

end Bifunctor

section Monoidal

/-! ### The tensor product

For `F = curriedTensor C`, the lemmas above restated with `▷` and `⊗ₘ` in place of
`mapBifunctorMap`. -/

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [HasBinaryBiproducts C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive] [HasZeroObject C]
  [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- `mapBifunctorMappingCone₁Iso_inr` for the tensor product: the isomorphism
`mappingCone φ ⊗ M ≅ mappingCone (φ ▷ M)` sends `inr φ ▷ M` to `inr (φ ▷ M)`. -/
@[reassoc (attr := simp)]
lemma mapBifunctorMappingCone₁Iso_inr_whiskerRight {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (M : CochainComplex C ℤ) :
    inr φ ▷ M ≫ (mapBifunctorMappingCone₁Iso (curriedTensor C) φ M).hom = inr (φ ▷ M) := by
  simpa only [whiskerRight_eq_mapBifunctorMap] using mapBifunctorMappingCone₁Iso_inr _ φ M

/-- `inr_mapBifunctorMappingCone₁Iso_inv` for the tensor product: the inverse of the isomorphism
`mappingCone φ ⊗ M ≅ mappingCone (φ ▷ M)` sends `inr (φ ▷ M)` to `inr φ ▷ M`. -/
@[reassoc (attr := simp)]
lemma inr_mapBifunctorMappingCone₁Iso_inv_whiskerRight {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (M : CochainComplex C ℤ) :
    inr (φ ▷ M) ≫ (mapBifunctorMappingCone₁Iso (curriedTensor C) φ M).inv = inr φ ▷ M := by
  simpa only [whiskerRight_eq_mapBifunctorMap] using inr_mapBifunctorMappingCone₁Iso_inv _ φ M

/-- `mapBifunctorMappingCone₁Iso_hom_triangle_mor₃` for the tensor product: the isomorphism
`mappingCone φ ⊗ M ≅ mappingCone (φ ▷ M)` is compatible with the third morphisms of the
standard triangles of `φ` and of `φ ▷ M`, through `mapBifunctorShift₁Iso`. -/
@[reassoc]
lemma mapBifunctorMappingCone₁Iso_hom_triangle_mor₃_whiskerRight {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) (M : CochainComplex C ℤ) :
    (mapBifunctorMappingCone₁Iso (curriedTensor C) φ M).hom ≫ (triangle (φ ▷ M)).mor₃ =
      (triangle φ).mor₃ ▷ M ≫ (mapBifunctorShift₁Iso K M (curriedTensor C) 1).hom := by
  simpa only [whiskerRight_eq_mapBifunctorMap] using
    mapBifunctorMappingCone₁Iso_hom_triangle_mor₃ _ φ M

/-- `mapBifunctorMappingCone₁Iso_hom_naturality` for the tensor product: for a commutative
square `φ₁ ≫ b = a ≫ φ₂` and a morphism `g : M ⟶ M'`, the isomorphisms
`mappingCone φᵢ ⊗ M ≅ mappingCone (φᵢ ▷ M)` intertwine `mappingCone.map φ₁ φ₂ a b comm ⊗ₘ g`
with the map of mapping cones induced by `a ⊗ₘ g` and `b ⊗ₘ g`. -/
@[reassoc]
lemma mapBifunctorMappingCone₁Iso_hom_naturality_tensorHom {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    {M M' : CochainComplex C ℤ} (g : M ⟶ M') :
    (map φ₁ φ₂ a b comm ⊗ₘ g) ≫ (mapBifunctorMappingCone₁Iso (curriedTensor C) φ₂ M').hom =
      (mapBifunctorMappingCone₁Iso (curriedTensor C) φ₁ M).hom ≫
        map (φ₁ ▷ M) (φ₂ ▷ M') (a ⊗ₘ g) (b ⊗ₘ g)
          (by
            rw [whiskerRight_eq_mapBifunctorMap, whiskerRight_eq_mapBifunctorMap,
              ← tensorHom_eq_mapBifunctorMap, ← tensorHom_eq_mapBifunctorMap,
              HomologicalComplex.tensorHom_comp_tensorHom,
              HomologicalComplex.tensorHom_comp_tensorHom, comm, id_comp, comp_id]) := by
  simp only [tensorHom_eq_mapBifunctorMap, whiskerRight_eq_mapBifunctorMap]
  exact mapBifunctorMappingCone₁Iso_hom_naturality φ₁ φ₂ a b comm g

section Associator

variable
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  {K L : CochainComplex C ℤ} (φ : K ⟶ L) (M N : CochainComplex C ℤ)

/-- In a monoidal category of cochain complexes, `mapBifunctorMappingCone₁Iso` for the tensor
product is compatible with the associator. For `φ : K ⟶ L` and complexes `M`, `N`, the two
morphisms from `(mappingCone φ ⊗ M) ⊗ N` to `mappingCone (φ ▷ (M ⊗ N))` agree: the first
moves `M` and then `N` into the cone, giving `mappingCone ((φ ▷ M) ▷ N)`, and ends with the map of
mapping cones induced by the associators of `K` and `L`; the second is the associator followed
by moving `M ⊗ N` into the cone. No sign appears. -/
@[reassoc]
lemma mapBifunctorMappingCone₁Iso_hom_associator :
    (mapBifunctorMappingCone₁Iso (curriedTensor C) φ M).hom ▷ N ≫
        (mapBifunctorMappingCone₁Iso (curriedTensor C) (φ ▷ M) N).hom ≫
          map _ _ (α_ K M N).hom (α_ L M N).hom (associator_naturality_left φ M N) =
      (α_ (mappingCone φ) M N).hom ≫
        (mapBifunctorMappingCone₁Iso (curriedTensor C) φ (M ⊗ N)).hom := by
  ext n : 1
  apply mapBifunctor₁₂.hom_ext
  intro p q r h
  have h' : p + (q + r) = n := by simp [ComplexShape.r] at h; omega
  -- `· ▷ Z` is the component at `Z` of the additive functor `curriedTensor C`.
  have add_whiskerRight {X Y : C} (f g : X ⟶ Y) (Z : C) : (f + g) ▷ Z = f ▷ Z + g ▷ Z := by
    simp only [← curriedTensor_map_app, Functor.map_add, NatTrans.app_add]
  have zero_whiskerRight {X Y : C} (Z : C) : (0 : X ⟶ Y) ▷ Z = 0 := by
    simp only [← curriedTensor_map_app, Functor.map_zero, NatTrans.app_zero]
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ _ _ _ (p + q) n rfl h]
  simp only [HomologicalComplex.comp_f, assoc]
  rw [ι_ι_associator_hom_assoc _ _ _ p q r (p + q) (q + r) n rfl rfl h h', ι_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, ι_mapBifunctorMappingCone₁Iso_hom_f]
  simp only [curriedTensor_map_app, add_whiskerRight, add_comp]
  simp only [comp_whiskerRight, assoc]
  -- `φ ▷ M` is `mapBifunctorMap φ (𝟙 M)` by definition; the summand formula for the iso of
  -- `φ ▷ M` and `N` produces the latter.
  dsimp only [whiskerRight_eq_mapBifunctorMap]
  rw [ι_mapBifunctorMappingCone₁Iso_hom_f_assoc, ι_mapBifunctorMappingCone₁Iso_hom_f]
  simp only [curriedTensor_map_app, comp_add, add_comp, assoc]
  simp only [← comp_whiskerRight_assoc, inl_v_fst_v, inl_v_snd_v, inr_f_fst_v, inr_f_snd_v,
    comp_zero, MonoidalCategory.id_whiskerRight, id_comp]
  simp only [comp_whiskerRight, assoc, inl_v_map_f, inr_f_map_f,
    zero_whiskerRight, zero_comp, add_zero, zero_add]
  have hK := ι_ι_associator_hom K M N (p + 1) q r (p + q + 1) (q + r) (n + 1) (by omega) rfl
    (by omega) (by omega)
  have hL := ι_ι_associator_hom L M N p q r (p + q) (q + r) n rfl rfl h h'
  -- The summand formulas for the isos write `K ⊗ M` as `mapBifunctor K M (curriedTensor C) _`,
  -- which it is by definition, and the associator lemmas write it with `⊗`.
  dsimp only [ιTensorObj, MonoidalCategoryStruct.tensorObj, HomologicalComplex.tensorObj] at hK hL ⊢
  rw [reassoc_of% hK, reassoc_of% hL, associator_naturality_left_assoc,
    associator_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc]

/-- Associativity of products into mapping cones. Let `φᵢ : Kᵢ ⟶ Lᵢ` for `i = 1, …, 4` and
`f : M ⊗ N ⟶ M'`. Suppose given three maps of mapping cones, induced by commutative squares:
`(a₁, b₁)` from `φ₁ ▷ M` to `φ₂`, `(a₂, b₂)` from `φ₂ ▷ N` to `φ₃` and `(a₃, b₃)` from `φ₃` to
`φ₄`, and a fourth one, `(a₄, b₄)` from `φ₁ ▷ M'` to `φ₄`. If the two components agree,
`a₁ ▷ N ≫ a₂ ≫ a₃ = α ≫ K₁ ◁ f ≫ a₄` and likewise for the `b`, then so do the induced maps from
`(mappingCone φ₁ ⊗ M) ⊗ N` to `mappingCone φ₄`: the first takes the product with `M` through
`mapBifunctorMappingCone₁Iso`, then with `N`, then maps by `(a₃, b₃)`; the second is the
associator, followed by `mappingCone φ₁ ◁ f` and the product with `M'`. No sign appears. -/
lemma mapBifunctorMappingCone₁Iso_hom_map_associativity
    {K₁ L₁ K₂ L₂ K₃ L₃ K₄ L₄ M N M' : CochainComplex C ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (φ₃ : K₃ ⟶ L₃) (φ₄ : K₄ ⟶ L₄) (f : M ⊗ N ⟶ M')
    (a₁ : K₁ ⊗ M ⟶ K₂) (b₁ : L₁ ⊗ M ⟶ L₂) (comm₁ : φ₁ ▷ M ≫ b₁ = a₁ ≫ φ₂)
    (a₂ : K₂ ⊗ N ⟶ K₃) (b₂ : L₂ ⊗ N ⟶ L₃) (comm₂ : φ₂ ▷ N ≫ b₂ = a₂ ≫ φ₃)
    (a₃ : K₃ ⟶ K₄) (b₃ : L₃ ⟶ L₄) (comm₃ : φ₃ ≫ b₃ = a₃ ≫ φ₄)
    (a₄ : K₁ ⊗ M' ⟶ K₄) (b₄ : L₁ ⊗ M' ⟶ L₄) (comm₄ : φ₁ ▷ M' ≫ b₄ = a₄ ≫ φ₄)
    (ha : a₁ ▷ N ≫ a₂ ≫ a₃ = (α_ K₁ M N).hom ≫ K₁ ◁ f ≫ a₄)
    (hb : b₁ ▷ N ≫ b₂ ≫ b₃ = (α_ L₁ M N).hom ≫ L₁ ◁ f ≫ b₄) :
    ((mapBifunctorMappingCone₁Iso (curriedTensor C) φ₁ M).hom ≫ map (φ₁ ▷ M) φ₂ a₁ b₁ comm₁) ▷ N ≫
        ((mapBifunctorMappingCone₁Iso (curriedTensor C) φ₂ N).hom ≫
          map (φ₂ ▷ N) φ₃ a₂ b₂ comm₂) ≫ map φ₃ φ₄ a₃ b₃ comm₃ =
      (α_ (mappingCone φ₁) M N).hom ≫ mappingCone φ₁ ◁ f ≫
        (mapBifunctorMappingCone₁Iso (curriedTensor C) φ₁ M').hom ≫
          map (φ₁ ▷ M') φ₄ a₄ b₄ comm₄ := by
  rw [← id_tensorHom, ← map_id φ₁, mapBifunctorMappingCone₁Iso_hom_naturality_tensorHom_assoc,
    ← mapBifunctorMappingCone₁Iso_hom_associator_assoc, comp_whiskerRight, assoc,
    ← tensorHom_id (map _ _ a₁ b₁ comm₁), assoc,
    mapBifunctorMappingCone₁Iso_hom_naturality_tensorHom_assoc]
  -- The naturality lemma writes `φ ▷ M` as `mapBifunctorMap φ (𝟙 M)`, which `map_comp` does not
  -- match.
  simp only [← whiskerRight_eq_mapBifunctorMap]
  rw [← map_comp, ← map_comp, ← map_comp, ← map_comp]
  simp only [tensorHom_id, id_tensorHom]
  -- The two remaining components are `ha` and `hb`, which `congr` closes.
  congr 3

end Associator

end Monoidal

end CochainComplex
