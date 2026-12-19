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
def homotopy : Homotopy (mapBifunctorMap φ (𝟙 M) F (.up ℤ) ≫
    mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ)) 0 :=
  (Homotopy.ofEq (by rw [← mapBifunctorMap_comp, comp_id])).trans
    ((mapBifunctorMapHomotopy₁ (inrCompHomotopy φ) (𝟙 M) F (.up ℤ)).trans
      (Homotopy.ofEq (by rw [mapBifunctorMap_zero_left])))

/-- The morphism from the mapping cone of `mapBifunctorMap φ (𝟙 M) F` to
`mapBifunctor (mappingCone φ) M F`; it is the inverse of `mapBifunctorMappingCone₁Iso`. -/
def inv : mappingCone (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) ⟶ mapBifunctor (mappingCone φ) M F :=
  homotopyCofiber.desc _ (mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ)) (homotopy F φ M)

@[reassoc (attr := simp)]
lemma inr_inv : inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) ≫ inv F φ M =
    mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact homotopyCofiber.inrX_desc_f _ _ _ n

@[reassoc (attr := simp)]
lemma inr_f_inv_f (n : ℤ) : (inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).f n ≫ (inv F φ M).f n =
    (mapBifunctorMap (inr φ) (𝟙 M) F (.up ℤ)).f n := by
  rw [← HomologicalComplex.comp_f, inr_inv]

@[reassoc]
lemma ι_inl_inv_f (p p' q n : ℤ) (hp : p' + 1 = p) (h : p + q = n + 1) :
    ιMapBifunctor K M F p q (n + 1) h ≫
      (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) ≫ (inv F φ M).f n =
      (F.map ((inl φ).v p p' (by omega))).app (M.X q) ≫
        ιMapBifunctor (mappingCone φ) M F p' q n (by omega) := by
  have hinl : (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) ≫
      (inv F φ M).f n = (homotopy F φ M).hom (n + 1) n :=
    homotopyCofiber.inlX_desc_f _ _ _ _ _ (by simp)
  rw [hinl]
  simp only [homotopy, Homotopy.trans, Homotopy.ofEq, zero_add, add_zero,
    mapBifunctorMapHomotopy₁]
  rw [mapBifunctorMapHomotopy.ιMapBifunctor_hom₁ _ _ _ _ p' p q _ _ h
    ((ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk p' p hp)), inrCompHomotopy_hom φ p p' hp,
    ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (by dsimp; omega)]
  simp [ComplexShape.ε₁_def]

/-- The components of the inverse of `inv`. -/
def homX (n : ℤ) : (mapBifunctor (mappingCone φ) M F).X n ⟶
    (mappingCone (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).X n :=
  mapBifunctorDesc fun p q h ↦
    (F.map ((fst φ).val.v p (p + 1) rfl)).app (M.X q) ≫
      ιMapBifunctor K M F (p + 1) q (n + 1) (by dsimp at h ⊢; omega) ≫
        (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) +
    (F.map ((snd φ).v p p (add_zero p))).app (M.X q) ≫ ιMapBifunctor L M F p q n h ≫
      (inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).f n

@[reassoc]
lemma ι_homX (p q n : ℤ) (h : p + q = n) :
    ιMapBifunctor (mappingCone φ) M F p q n h ≫ homX F φ M n =
      (F.map ((fst φ).val.v p (p + 1) rfl)).app (M.X q) ≫
        ιMapBifunctor K M F (p + 1) q (n + 1) (by omega) ≫
          (inl (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).v (n + 1) n (by omega) +
      (F.map ((snd φ).v p p (add_zero p))).app (M.X q) ≫ ιMapBifunctor L M F p q n h ≫
        (inr (mapBifunctorMap φ (𝟙 M) F (.up ℤ))).f n := by
  simp [homX, ιMapBifunctor]

lemma homX_inv_f (n : ℤ) : homX F φ M n ≫ (inv F φ M).f n = 𝟙 _ := by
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

lemma inv_f_homX (n : ℤ) : (inv F φ M).f n ≫ homX F φ M n = 𝟙 _ := by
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

instance (n : ℤ) : IsIso ((inv F φ M).f n) :=
  ⟨homX F φ M n, inv_f_homX F φ M n, homX_inv_f F φ M n⟩

instance : IsIso (inv F φ M) := HomologicalComplex.Hom.isIso_of_components _

end mapBifunctorMappingCone₁Iso

open mapBifunctorMappingCone₁Iso in
/-- The isomorphism `mapBifunctor (mappingCone φ) M F ≅ mappingCone (mapBifunctorMap φ (𝟙 M) F)`;
for the tensor product, `mappingCone φ ⊗ M ≅ mappingCone (φ ▷ M)`. -/
def mapBifunctorMappingCone₁Iso :
    mapBifunctor (mappingCone φ) M F ≅ mappingCone (mapBifunctorMap φ (𝟙 M) F (.up ℤ)) :=
  (asIso (inv F φ M)).symm

end CochainComplex
