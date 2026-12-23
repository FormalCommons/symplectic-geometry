/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet

/-!
# The filtered colimit of MF-sets is a colimit

For a diagram `F : J ⥤ MFSet` over a filtered category `J : Type u`, the cocone
`SymplecticGeometry.MFSet.filteredColimitCocone F` over the filtered colimit
`SymplecticGeometry.MFSet.filteredColimit F` is a colimit cocone, so that the category of MF-sets
has colimits of shape `J`. Injectivity of the maps of indices is not assumed.

For a cocone `c` over `F`, the morphism `SymplecticGeometry.MFSet.filteredColimit.desc F c` sends a
class of indices to the image of its chosen representative under the corresponding leg of `c`,
with the isomorphism of cells of that leg at the representative. It does not depend on the
representative: two indices with the same class have the same image under the legs of `c`
(`SymplecticGeometry.MFSet.map_eq_map_of_ιColimitType_eq`), and the legs of `c` turn the
comparison isomorphism of their cells into the identity, up to the cast along that equality of
indices (`SymplecticGeometry.MFSet.cellComparison_comp_iso`). This is what makes `desc` compatible
with the face identifications and a morphism of cocones. Uniqueness holds since every class of
indices is the image of its representative
(`SymplecticGeometry.MFSet.filteredColimit.hom_ext`).

Pardon uses such colimits, along injections, to build saturated MF-sets [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.MFSet.filteredColimit.desc`: the morphism from the filtered colimit to the
  point of a cocone.
* `SymplecticGeometry.MFSet.filteredColimit.isColimit`: the filtered colimit cocone is a colimit.

## Main results

* `SymplecticGeometry.MFSet.filteredColimit.hom_ext`: morphisms out of the filtered colimit are
  equal when their composites with the morphisms of the cocone are.
* `SymplecticGeometry.MFSet.filteredColimitι_desc`: `desc` is a morphism of cocones.
* `SymplecticGeometry.MFSet.hasColimitsOfShape_of_isFiltered`: the category of MF-sets has
  colimits of shape `J` for every filtered `J : Type u`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace MFSet

universe u v

variable {J : Type u} [Category.{v} J] (F : J ⥤ MFSet.{u})

section Cocone

variable {F} (c : Limits.Cocone F)

/-- Two indices of a diagram of MF-sets with the same class in the colimit of the types of indices
have the same image under the legs of a cocone. -/
theorem map_eq_map_of_ιColimitType_eq {j j' : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (h : (F ⋙ indexFunctor).ιColimitType j i = (F ⋙ indexFunctor).ιColimitType j' i') :
    (c.ι.app j).map i = (c.ι.app j').map i' :=
  congrArg ((F ⋙ indexFunctor).descColimitType
    ((F ⋙ indexFunctor).coconeTypesEquiv.symm (indexFunctor.mapCocone c))) h

/-- The isomorphism of cells along a morphism `f : j ⟶ k` of the index category, followed by the
isomorphism of cells of the leg of a cocone at `k`, is the isomorphism of cells of the leg at `j`,
followed by the cast along the equality of indices. -/
theorem cellMap_comp_iso {j k : J} (f : j ⟶ k) {i : (F.obj j).ι} {i' : (F.obj k).ι}
    (h : (F.map f).map i = i') :
    cellMap F f h ≫ (c.ι.app k).iso i' =
      (c.ι.app j).iso i ≫
        eqToHom (congrArg c.pt.cell
          ((Hom.congr_map (c.w f) i).symm.trans (congrArg (c.ι.app k).map h))) := by
  subst h
  rw [cellMap_rfl, ← comp_iso]
  exact Hom.congr_iso (c.w f) i

variable [IsFilteredOrEmpty J]

/-- In a filtered diagram of MF-sets, the comparison isomorphism of the cells of two indices with a
common image, followed by the isomorphism of cells of the leg of a cocone at the second, is the
isomorphism of cells of the leg at the first, followed by the cast along the equality of their
images. -/
theorem cellComparison_comp_iso {j j' : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k), (F.map f).map i = (F.map g).map i') :
    cellComparison F h ≫ (c.ι.app j').iso i' =
      (c.ι.app j).iso i ≫ eqToHom (congrArg c.pt.cell (map_eq_map_of_ιColimitType_eq c
        (h.elim fun _ ⟨f, g, hfg⟩ => Functor.ιColimitType_eq_of_map_eq_map _ _ _ f g hfg))) := by
  obtain ⟨k, f, g, hfg⟩ := id h
  have hg : (c.ι.app j').iso i' = cellMap F g hfg.symm ≫ (c.ι.app k).iso ((F.map f).map i) ≫
      eqToHom (congrArg c.pt.cell
        ((Hom.congr_map (c.w g) i').symm.trans
          (congrArg (c.ι.app k).map hfg.symm)).symm) := by
    rw [reassoc_of% cellMap_comp_iso c g hfg.symm, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  rw [hg, cellComparison_comp_cellMap_assoc F h f g rfl hfg.symm, reassoc_of% cellMap_comp_iso c f]
  simp

end Cocone

section FilteredColimit

variable [IsFiltered J]

/-- The isomorphism from the cell of an index to the cell of the chosen representative of its
class, followed by the isomorphism of cells of the leg of a cocone at the representative, is the
isomorphism of cells of the leg at the index, followed by the cast along the equality of their
images. -/
theorem toColimitCell_comp_iso (c : Limits.Cocone F) {j : J} (i : (F.obj j).ι)
    {x : (F ⋙ indexFunctor).ColimitType} (h : (F ⋙ indexFunctor).ιColimitType j i = x) :
    toColimitCell F i h ≫ (c.ι.app (colimitRep F x).1).iso (colimitRep F x).2 =
      (c.ι.app j).iso i ≫ eqToHom (congrArg c.pt.cell
        (map_eq_map_of_ιColimitType_eq c (h.trans (ιColimitType_colimitRep F x).symm))) := by
  rw [toColimitCell_def, cellComparison_comp_iso]

namespace filteredColimit

/-- The morphism from the filtered colimit of a filtered diagram of MF-sets to the point of a
cocone `c`: it sends a class of indices to the image of its chosen representative under the leg of
`c` there, with the isomorphism of cells of that leg at the representative. -/
@[expose]
def desc (c : Limits.Cocone F) : filteredColimit F ⟶ c.pt where
  map x := (c.ι.app (colimitRep F x).1).map (colimitRep F x).2
  iso x := (c.ι.app (colimitRep F x).1).iso (colimitRep F x).2
  -- The face index of a class is, by definition, the class of the face index of its
  -- representative.
  map_faceIdx x s :=
    (map_eq_map_of_ιColimitType_eq c (ιColimitType_colimitRep F _)).trans
      ((c.ι.app (colimitRep F x).1).map_faceIdx (colimitRep F x).2 s)
  faceIso_comp_iso x s := by
    rw [filteredColimit_faceIso, Category.assoc,
      toColimitCell_comp_iso F c _ (x := (filteredColimit F).faceIdx x s) rfl,
      reassoc_of% Hom.faceIso_comp_iso]
    simp

/-- The morphism to the point of a cocone sends a class to the image of its chosen
representative. -/
@[simp]
theorem desc_map (c : Limits.Cocone F) (x : (filteredColimit F).ι) :
    (desc F c).map x = (c.ι.app (colimitRep F x).1).map (colimitRep F x).2 :=
  (rfl)

/-- The isomorphism of cells of the morphism to the point of a cocone at a class is that of the
leg of the cocone at its chosen representative. -/
@[simp]
theorem desc_iso (c : Limits.Cocone F) (x : (filteredColimit F).ι) :
    (desc F c).iso x = (c.ι.app (colimitRep F x).1).iso (colimitRep F x).2 :=
  (rfl)

variable {F} in
/-- Two morphisms out of the filtered colimit of a filtered diagram of MF-sets are equal when
their composites with the morphisms `SymplecticGeometry.MFSet.filteredColimitι` are. -/
@[ext 1100]
theorem hom_ext {V : MFSet.{u}} {φ ψ : filteredColimit F ⟶ V}
    (h : ∀ j, filteredColimitι F j ≫ φ = filteredColimitι F j ≫ ψ) : φ = ψ := by
  -- Every class is the class of its chosen representative.
  have hmap : ∀ x, φ.map x = ψ.map x := fun x => by
    have e := Hom.congr_map (h (colimitRep F x).1) (colimitRep F x).2
    rwa [comp_map, comp_map, filteredColimitι_map, ιColimitType_colimitRep] at e
  refine MFSet.hom_ext hmap fun x => ?_
  have key : ∀ (y : (filteredColimit F).ι)
      (e : (F ⋙ indexFunctor).ιColimitType (colimitRep F x).1 (colimitRep F x).2 = y),
      toColimitCell F (colimitRep F x).2 e ≫ φ.iso y ≫ eqToHom (congrArg V.cell (hmap y)) =
        toColimitCell F (colimitRep F x).2 e ≫ ψ.iso y := by
    rintro y rfl
    have e := Hom.congr_iso (h (colimitRep F x).1) (colimitRep F x).2
    simp only [comp_iso, filteredColimitι_iso] at e
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) e).trans ?_
    -- The two casts are along equalities of cells that hold by definition of the filtered
    -- colimit, so they are composed as terms rather than rewritten.
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans <|
      (congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)
  have := key x (ιColimitType_colimitRep F x)
  rwa [toColimitCell_colimitRep, eqToHom_refl, Category.id_comp, Category.id_comp] at this

end filteredColimit

/-- The morphism from the filtered colimit to the point of a cocone `c` is a morphism of cocones:
its composite with the morphism from `F.obj j` is the leg of `c` at `j`. -/
@[reassoc (attr := simp)]
theorem filteredColimitι_desc (c : Limits.Cocone F) (j : J) :
    filteredColimitι F j ≫ filteredColimit.desc F c = c.ι.app j :=
  hom_ext (fun i => map_eq_map_of_ιColimitType_eq c (ιColimitType_colimitRep F _)) fun i => by
    rw [comp_iso, filteredColimitι_iso, filteredColimit.desc_iso]
    refine (congrArg (· ≫ _) (toColimitCell_comp_iso F c i rfl)).trans ?_
    -- The two casts are along equalities of cells that hold by definition of the filtered
    -- colimit, so they are composed as terms rather than rewritten.
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans <|
      (congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)

/-- The cocone of a filtered diagram of MF-sets over its filtered colimit is a colimit cocone. -/
def filteredColimit.isColimit : Limits.IsColimit (filteredColimitCocone F) where
  desc c := desc F c
  fac c j := filteredColimitι_desc F c j
  uniq c _ hm := hom_ext fun j => (hm j).trans (filteredColimitι_desc F c j).symm

/-- The morphism that the colimit cocone `filteredColimit.isColimit F` gives to the point of a
cocone `c` is `filteredColimit.desc F c`. -/
@[simp]
theorem filteredColimit.isColimit_desc (c : Limits.Cocone F) :
    (filteredColimit.isColimit F).desc c = filteredColimit.desc F c :=
  (rfl)

/-- The category of MF-sets has colimits of shape `J` for every filtered category `J : Type u`. -/
instance hasColimitsOfShape_of_isFiltered : Limits.HasColimitsOfShape J MFSet.{u} where
  has_colimit F := ⟨⟨⟨filteredColimitCocone F, filteredColimit.isColimit F⟩⟩⟩

end FilteredColimit

end MFSet

end SymplecticGeometry

end
