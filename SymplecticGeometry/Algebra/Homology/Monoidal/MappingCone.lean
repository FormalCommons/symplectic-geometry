/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.BifunctorHomotopy
import TauCeti.Algebra.Homology.Bifunctor.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Mapping cones and bifunctors of cochain complexes

Let `φ : K ⟶ L` be a morphism of cochain complexes indexed by `ℤ`, `M` a cochain complex, and
`F` a bifunctor that is additive in each variable. This file constructs the isomorphism
`CochainComplex.mapBifunctorMappingCone₁Iso φ M F` between `mapBifunctor (mappingCone φ) M F`
and the mapping cone of `mapBifunctorMap φ (𝟙 M) F`. For the tensor product of complexes
(`F = curriedTensor C`, where `HomologicalComplex.tensorObj` and `HomologicalComplex.tensorHom`
are abbreviations of `mapBifunctor` and `mapBifunctorMap`) this is an isomorphism
`mappingCone φ ⊗ M ≅ mappingCone (φ ▷ M)`.

In degree `n`, the summand `F(K^{p+1} ⊕ L^p, M^q)` with `p + q = n` of the left side goes to
the summands `F(K^{p+1}, M^q)` of `(mapBifunctor K M F)^{n+1}` and `F(L^p, M^q)` of
`(mapBifunctor L M F)^n` of the right side, without signs
(`CochainComplex.ι_mapBifunctorMappingCone₁Iso_hom_f`). No sign appears because, with
Mathlib's conventions, the sign of the total complex falls on the second variable, so that
`mapBifunctor (K⟦1⟧) M F ≅ (mapBifunctor K M F)⟦1⟧` (`CochainComplex.mapBifunctorShift₁Iso`)
has no sign either.

The isomorphism is compatible with
* the inclusions of `L ⊗ M` (`CochainComplex.mapBifunctorMappingCone₁Iso_inr`);
* the third morphisms of the standard triangles, through `CochainComplex.mapBifunctorShift₁Iso`
  (`CochainComplex.mapBifunctorMappingCone₁Iso_hom_triangle_mor₃`);
* the maps of mapping cones induced by commutative squares, together with morphisms in the
  second variable (`CochainComplex.mapBifunctorMappingCone₁Iso_hom_naturality`).

The construction follows the proof of Tau Ceti's `HomologicalComplex₂.totalMappingConeIso`:
the inverse is the morphism out of the mapping cone of `mapBifunctorMap φ (𝟙 M) F` that is
induced by the null-homotopy of `mapBifunctorMap (φ ≫ mappingCone.inr φ) (𝟙 M) F` that Mathlib's
`HomologicalComplex.mapBifunctorMapHomotopy₁` obtains from Tau Ceti's
`CochainComplex.mappingCone.inrCompHomotopy`, and it is shown to be invertible in each degree.
-/

public section

noncomputable section

open CategoryTheory Limits Category Preadditive HomologicalComplex

namespace CochainComplex

namespace mappingCone

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [HasBinaryBiproducts C₁] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  {K L : CochainComplex C₁ ℤ} (φ : K ⟶ L)

/-- Morphisms out of `(F.obj ((mappingCone φ).X p)).obj Y` are determined by their compositions
with the images under `F` of the two inclusions of summands. -/
lemma ext_from_functor_obj (p q : ℤ) (hpq : p + 1 = q) {Y : C₂} {A : D}
    {f g : (F.obj ((mappingCone φ).X p)).obj Y ⟶ A}
    (h₁ : (F.map ((inl φ).v q p (by omega))).app Y ≫ f =
      (F.map ((inl φ).v q p (by omega))).app Y ≫ g)
    (h₂ : (F.map ((inr φ).f p)).app Y ≫ f = (F.map ((inr φ).f p)).app Y ≫ g) : f = g := by
  have h : 𝟙 ((F.obj ((mappingCone φ).X p)).obj Y) =
      (F.map ((fst φ).val.v p q hpq)).app Y ≫ (F.map ((inl φ).v q p (by omega))).app Y +
        (F.map ((snd φ).v p p (add_zero p))).app Y ≫ (F.map ((inr φ).f p)).app Y := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.app_add, ← F.map_comp,
      ← F.map_comp, ← F.map_add, id_X φ p q hpq, F.map_id, NatTrans.id_app]
  rw [← id_comp f, ← id_comp g, h, add_comp, add_comp, assoc, assoc, h₁, h₂, ← assoc, ← assoc]


/-- In components, the third morphism `mappingCone φ ⟶ K⟦1⟧` of the standard triangle is
`-fst φ`. -/
@[reassoc]
lemma triangle_mor₃_f_shiftFunctorObjXIso_hom (p q : ℤ) (hpq : p + 1 = q) :
    (triangle φ).mor₃.f p ≫ (K.shiftFunctorObjXIso 1 p q (by omega)).hom =
      -(fst φ).val.v p q hpq := by
  apply ext_from φ q p hpq
  · simp
  · simp
end mappingCone

open mappingCone

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [HasBinaryBiproducts C₁] [Preadditive C₂] [Preadditive D]
  [HasBinaryBiproducts D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁, (F.obj X₁).Additive]

open mappingCone

variable {K L : CochainComplex C₁ ℤ} (φ : K ⟶ L) (M : CochainComplex C₂ ℤ)
  [HasMapBifunctor K M F] [HasMapBifunctor L M F] [HasMapBifunctor (mappingCone φ) M F]

namespace mapBifunctorMappingCone₁Iso

/-- The null-homotopy of `mapBifunctorMap φ (𝟙 M) F ≫ mapBifunctorMap (inr φ) (𝟙 M) F` that is
induced by the standard null-homotopy of `φ ≫ inr φ`. -/
private def homotopy : Homotopy (mapBifunctorMap φ (𝟙 M) F (.up ℤ) ≫
    mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ)) 0 :=
  (Homotopy.ofEq (by rw [← mapBifunctorMap_comp, comp_id])).trans
    ((mapBifunctorMapHomotopy₁ (inrCompHomotopy φ) (𝟙 M) F (.up ℤ)).trans
      (Homotopy.ofEq (by rw [mapBifunctorMap_zero_left])))

/-- The morphism from the mapping cone of `mapBifunctorMap φ (𝟙 M) F` to
`mapBifunctor (mappingCone φ) M F`; it is the inverse of `mapBifunctorMappingCone₁Iso`. -/
private def invHom :
    mappingCone (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) ⟶ mapBifunctor (mappingCone φ) M F :=
  homotopyCofiber.desc _ (mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ)) (homotopy F φ M)

@[reassoc (attr := simp)]
private lemma inr_inv : inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) ≫ invHom F φ M =
    mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact homotopyCofiber.inrX_desc_f _ _ _ n

@[reassoc (attr := simp)]
private lemma inr_f_inv_f (n : ℤ) :
    (inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).f n ≫ (invHom F φ M).f n =
    (mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ)).f n := by
  rw [← HomologicalComplex.comp_f, inr_inv]

@[reassoc]
private lemma ι_inl_inv_f (p p' q n : ℤ) (hp : p' + 1 = p) (h : p + q = n + 1) :
    ιMapBifunctor K M F p q (n + 1) h ≫
      (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) ≫ (invHom F φ M).f n =
      (F.map ((inl φ).v p p' (by omega))).app (M.X q) ≫
        ιMapBifunctor (mappingCone φ) M F p' q n (by omega) := by
  have hinl : (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) ≫
      (invHom F φ M).f n = (homotopy F φ M).hom (n + 1) n :=
    homotopyCofiber.inlX_desc_f _ _ _ _ _ (by simp)
  rw [hinl]
  simp only [homotopy, Homotopy.trans, Homotopy.ofEq, zero_add, add_zero,
    mapBifunctorMapHomotopy₁]
  rw [mapBifunctorMapHomotopy.ιMapBifunctor_hom₁ _ _ _ _ p' p q _ _ h
    ((ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk p' p hp)), inrCompHomotopy_hom φ p p' hp,
    ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (by dsimp; omega)]
  simp [ComplexShape.ε₁_def]

/-- The components of the inverse of `inv`. -/
private def homX (n : ℤ) : (mapBifunctor (mappingCone φ) M F).X n ⟶
    (mappingCone (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).X n :=
  mapBifunctorDesc fun p q h ↦
    (F.map ((fst φ).val.v p (p + 1) rfl)).app (M.X q) ≫
      ιMapBifunctor K M F (p + 1) q (n + 1) (by dsimp at h ⊢; omega) ≫
        (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) +
    (F.map ((snd φ).v p p (add_zero p))).app (M.X q) ≫ ιMapBifunctor L M F p q n h ≫
      (inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).f n

@[reassoc]
private lemma ι_homX (p q n : ℤ) (h : p + q = n) :
    ιMapBifunctor (mappingCone φ) M F p q n h ≫ homX F φ M n =
      (F.map ((fst φ).val.v p (p + 1) rfl)).app (M.X q) ≫
        ιMapBifunctor K M F (p + 1) q (n + 1) (by omega) ≫
          (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) +
      (F.map ((snd φ).v p p (add_zero p))).app (M.X q) ≫ ιMapBifunctor L M F p q n h ≫
        (inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).f n := by
  simp [homX, ιMapBifunctor]

private lemma homX_inv_f (n : ℤ) : homX F φ M n ≫ (invHom F φ M).f n = 𝟙 _ := by
  apply mapBifunctor.hom_ext
  intro p q h
  apply ext_from_functor_obj F φ p (p + 1) rfl
  · rw [ι_homX_assoc]
    simp only [add_comp, assoc, comp_add, ← NatTrans.comp_app_assoc, ← F.map_comp,
      inl_v_fst_v, inl_v_snd_v, F.map_id, F.map_zero, NatTrans.id_app, NatTrans.app_zero,
      zero_comp, add_zero, id_comp, comp_id]
    have h' : p + 1 + q = n + 1 := by dsimp at h; omega
    rw [ι_inl_inv_f F φ M (p + 1) p q n rfl h']
  · rw [ι_homX_assoc]
    simp only [add_comp, assoc, inr_f_inv_f, ι_mapBifunctorMap, HomologicalComplex.id_f,
      CategoryTheory.Functor.map_id, id_comp, comp_add, ← NatTrans.comp_app_assoc, ← F.map_comp,
      inr_f_fst_v, inr_f_snd_v_assoc, F.map_zero, NatTrans.app_zero, zero_comp, zero_add, comp_id]

private lemma inv_f_homX (n : ℤ) : (invHom F φ M).f n ≫ homX F φ M n = 𝟙 _ := by
  apply ext_from _ (n + 1) n rfl
  · apply mapBifunctor.hom_ext
    intro p q h
    obtain ⟨p, rfl⟩ : ∃ p', p' + 1 = p := ⟨p - 1, by omega⟩
    rw [ι_inl_inv_f_assoc F φ M (p + 1) p q n rfl h, ι_homX]
    simp only [comp_add, ← NatTrans.comp_app_assoc, ← F.map_comp, inl_v_fst_v, inl_v_snd_v,
      F.map_id, F.map_zero, NatTrans.id_app, NatTrans.app_zero, zero_comp, add_zero, id_comp,
      comp_id]
  · apply mapBifunctor.hom_ext
    intro p q h
    rw [inr_f_inv_f_assoc, ι_mapBifunctorMap_assoc, HomologicalComplex.id_f,
      CategoryTheory.Functor.map_id, id_comp,
      ι_homX]
    simp only [comp_add, ← NatTrans.comp_app_assoc, ← F.map_comp, inr_f_fst_v, inr_f_snd_v,
      F.map_id, F.map_zero, NatTrans.id_app, NatTrans.app_zero, zero_comp, zero_add, id_comp,
      comp_id]

private instance (n : ℤ) : IsIso ((invHom F φ M).f n) :=
  ⟨homX F φ M n, inv_f_homX F φ M n, homX_inv_f F φ M n⟩

private instance : IsIso (invHom F φ M) := HomologicalComplex.Hom.isIso_of_components _

end mapBifunctorMappingCone₁Iso

open mapBifunctorMappingCone₁Iso in
/-- The isomorphism `mapBifunctor (mappingCone φ) M F ≅ mappingCone (mapBifunctorMap φ (𝟙 M) F)`;
for the tensor product, `mappingCone φ ⊗ M ≅ mappingCone (φ ▷ M)`. -/
def mapBifunctorMappingCone₁Iso :
    mapBifunctor (mappingCone φ) M F ≅ mappingCone (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) :=
  (asIso (invHom F φ M)).symm


open mapBifunctorMappingCone₁Iso

private lemma mapBifunctorMappingCone₁Iso_inv :
    (mapBifunctorMappingCone₁Iso F φ M).inv = invHom F φ M := rfl

/-- The inverse of `mapBifunctorMappingCone₁Iso` restricts to `mapBifunctorMap (inr φ) (𝟙 M) F`
on `mapBifunctor L M F`. -/
@[reassoc (attr := simp)]
lemma inr_mapBifunctorMappingCone₁Iso_inv :
    inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) ≫ (mapBifunctorMappingCone₁Iso F φ M).inv =
      mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ) := by
  rw [mapBifunctorMappingCone₁Iso_inv, inr_inv]

/-- `mapBifunctorMappingCone₁Iso` sends `mapBifunctorMap (inr φ) (𝟙 M) F` to the inclusion
`inr` of `mapBifunctor L M F` into the mapping cone of `mapBifunctorMap φ (𝟙 M) F`. -/
@[reassoc (attr := simp)]
lemma mapBifunctorMappingCone₁Iso_inr :
    mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ) ≫ (mapBifunctorMappingCone₁Iso F φ M).hom =
      inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) := by
  rw [← inr_mapBifunctorMappingCone₁Iso_inv, assoc, Iso.inv_hom_id, comp_id]

/-- On the summand `F(K^p, M^q)` of `(mapBifunctor K M F)^{n+1}`, followed by `inl`, the inverse
of `mapBifunctorMappingCone₁Iso` is induced by `inl φ`, without sign. -/
@[reassoc]
lemma ι_inl_mapBifunctorMappingCone₁Iso_inv_f (p p' q n : ℤ) (hp : p' + 1 = p)
    (h : p + q = n + 1) :
    ιMapBifunctor K M F p q (n + 1) h ≫
      (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) ≫
        (mapBifunctorMappingCone₁Iso F φ M).inv.f n =
      (F.map ((inl φ).v p p' (by omega))).app (M.X q) ≫
        ιMapBifunctor (mappingCone φ) M F p' q n (by omega) :=
  ι_inl_inv_f F φ M p p' q n hp h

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
  have : (mapBifunctorMappingCone₁Iso F φ M).hom.f n = homX F φ M n := by
    rw [← cancel_epi ((mapBifunctorMappingCone₁Iso F φ M).inv.f n), ← HomologicalComplex.comp_f,
      Iso.inv_hom_id, HomologicalComplex.id_f, mapBifunctorMappingCone₁Iso_inv, inv_f_homX]
  rw [this, ι_homX]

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
morphism `g : M ⟶ M'`, it intertwines the morphism induced by `mappingCone.map φ₁ φ₂ a b` and `g`
with the map of mapping cones induced by `mapBifunctorMap a g F` and `mapBifunctorMap b g F`. -/
@[reassoc]
lemma mapBifunctorMappingCone₁Iso_hom_naturality {K₁ L₁ K₂ L₂ : CochainComplex C₁ ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    {M M' : CochainComplex C₂ ℤ} (g : M ⟶ M')
    [HasMapBifunctor K₁ M F] [HasMapBifunctor L₁ M F] [HasMapBifunctor (mappingCone φ₁) M F]
    [HasMapBifunctor K₂ M' F] [HasMapBifunctor L₂ M' F] [HasMapBifunctor (mappingCone φ₂) M' F] :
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

end CochainComplex
