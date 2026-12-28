/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.ChangeSpace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Restrict

/-!
# Sub-circle-MF-sets

A set `S` of indices of the MF-set of bases of a circle MF-set `Y` that contains the face indices
of its members carries a circle MF-set of its own, `SymplecticGeometry.CircleMFSet.restrict Y S
hS`: its MF-set of bases is the sub-MF-set `SymplecticGeometry.MFSet.restrict` of `Y.base` on
`S`, with the space, maps and face shifts of `Y`. Its inclusion
`SymplecticGeometry.CircleMFSet.restrictι Y S hS` into `Y` has the identity as map of spaces,
the inclusion of bases `SymplecticGeometry.MFSet.restrictι` and shifts `0`, and is injective on
indices. A morphism into `Y` whose indices lie in `S` is a morphism into the sub-circle-MF-set
(`SymplecticGeometry.CircleMFSet.restrictLift`).

A morphism `ψ : A ⟶ Z` that is injective on indices is, once the space of `A` is changed along
the map of spaces of `ψ` (`SymplecticGeometry.CircleMFSet.changeSpace`), an isomorphism onto the
sub-circle-MF-set of `Z` on the range of its map of indices
(`SymplecticGeometry.CircleMFSet.isoRestrictRange`). The space of `A` itself is not that of `Z`
in general, so `A` is not isomorphic to that sub-circle-MF-set, as it is for MF-sets.

These are the forms for circle MF-sets of `SymplecticGeometry.MFSet.restrict`,
`SymplecticGeometry.MFSet.restrictι`, `SymplecticGeometry.MFSet.restrictLift`,
`SymplecticGeometry.MFSet.restrictLift_restrictι`, `SymplecticGeometry.MFSet.isoRestrictRange`
and `SymplecticGeometry.MFSet.restrict_data_eq_of_comp`, and use them for the bases.

## Main definitions

* `SymplecticGeometry.CircleMFSet.restrict`: the sub-circle-MF-set on a set of indices closed
  under taking faces.
* `SymplecticGeometry.CircleMFSet.restrictι`: its inclusion.
* `SymplecticGeometry.CircleMFSet.restrictLift`: a morphism with indices in `S`, as a morphism
  into the sub-circle-MF-set on `S`.
* `SymplecticGeometry.CircleMFSet.isoRestrictRange`: a morphism injective on indices, with the
  space of its domain changed along its map of spaces, is an isomorphism onto the
  sub-circle-MF-set on its range.

## Main results

* `SymplecticGeometry.CircleMFSet.restrictι_injective`: the inclusion is injective on indices.
* `SymplecticGeometry.CircleMFSet.restrictLift_restrictι`: the lift, followed by the inclusion,
  is the morphism it comes from.
* `SymplecticGeometry.CircleMFSet.restrict_data_eq_of_comp`: a morphism from a
  sub-circle-MF-set that restricts to a morphism `f` from a smaller one has the indices,
  isomorphisms of cells and shifts of `f` there.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace CircleMFSet

universe v

variable (Y : CircleMFSet.{v}) (S : Set Y.base.ι) (hS : ∀ i ∈ S, ∀ s, Y.base.faceIdx i s ∈ S)

/-- The **sub-circle-MF-set** of `Y` on a set `S` of indices of its bases that contains the face
indices of its members: the sub-MF-set of bases on `S`, with the space, maps and face shifts of
`Y`. -/
@[expose, implicit_reducible]
def restrict : CircleMFSet.{v} where
  base := Y.base.restrict S hS
  space := Y.space
  hasPrincipalOrbitBundle := Y.hasPrincipalOrbitBundle
  map i := Y.map i.val
  faceShift i := Y.faceShift i.val
  isPLMap_faceShift i := Y.isPLMap_faceShift i.val
  smul_map_faceIso i := Y.smul_map_faceIso i.val

@[simp]
theorem restrict_base : (Y.restrict S hS).base = Y.base.restrict S hS :=
  (rfl)

@[simp]
theorem restrict_space : (Y.restrict S hS).space = Y.space :=
  (rfl)

@[simp]
theorem restrict_map (i : (Y.restrict S hS).base.ι) : (Y.restrict S hS).map i = Y.map i.val :=
  (rfl)

@[simp]
theorem restrict_faceShift (i : (Y.restrict S hS).base.ι) :
    (Y.restrict S hS).faceShift i = Y.faceShift i.val :=
  (rfl)

/-- The inclusion of a sub-circle-MF-set: the identity of the space, the inclusion of the
sub-MF-set of bases, and shifts `0`. -/
@[expose]
def restrictι : Y.restrict S hS ⟶ Y :=
  -- The isomorphisms of cells of `MFSet.restrictι` are identities, which `rw` cannot use here
  -- since they depend on the index.
  Hom.ofBase (ContinuousMap.id _) (fun _ _ => rfl) (Y.base.restrictι S hS) fun i n =>
    congrArg (Y.map i.val) (CategoryTheory.id_apply n)

@[simp]
theorem restrictι_spaceMap : Hom.spaceMap (Y.restrictι S hS) = ContinuousMap.id _ :=
  Hom.ofBase_spaceMap _ _ _ _

@[simp]
theorem restrictι_base : Hom.base (Y.restrictι S hS) = Y.base.restrictι S hS :=
  Hom.ofBase_base _ _ _ _

@[simp]
theorem restrictι_shift_apply (i : (Y.restrict S hS).base.ι) (n : (Y.restrict S hS).base.cell i) :
    Hom.shift (Y.restrictι S hS) i n = 0 :=
  Hom.ofBase_shift_apply _ _ _ _ i n

/-- The inclusion of a sub-circle-MF-set is injective on indices. -/
theorem restrictι_injective : Function.Injective (Hom.base (Y.restrictι S hS)).map := by
  rw [restrictι_base]
  exact MFSet.restrictι_injective Y.base S hS

variable {Y S hS} {X : CircleMFSet.{v}}

/-- A morphism of circle MF-sets whose indices lie in `S`, as a morphism into the
sub-circle-MF-set on `S`: the same map of spaces and shifts, and the lift
`MFSet.restrictLift` of its morphism of bases. -/
@[expose]
def restrictLift (f : X ⟶ Y) (h : ∀ x, (Hom.base f).map x ∈ S) : X ⟶ Y.restrict S hS where
  spaceMap := Hom.spaceMap (Y' := Y) f
  spaceMap_smul g x := Hom.spaceMap_smul (Y' := Y) f g x
  base := MFSet.restrictLift (hS := hS) (Hom.base (Y' := Y) f) h
  shift := Hom.shift (Y' := Y) f
  isPLMap_shift := Hom.isPLMap_shift (Y' := Y) f
  smul_map x n := Hom.smul_map (Y' := Y) f x n

@[simp]
theorem restrictLift_spaceMap (f : X ⟶ Y) (h : ∀ x, (Hom.base f).map x ∈ S) :
    Hom.spaceMap (restrictLift (hS := hS) f h) = Hom.spaceMap f :=
  (rfl)

@[simp]
theorem restrictLift_base (f : X ⟶ Y) (h : ∀ x, (Hom.base f).map x ∈ S) :
    Hom.base (restrictLift (hS := hS) f h) = MFSet.restrictLift (hS := hS) (Hom.base f) h :=
  (rfl)

@[simp]
theorem restrictLift_shift_apply (f : X ⟶ Y) (h : ∀ x, (Hom.base f).map x ∈ S) (x : X.base.ι)
    (n : X.base.cell x) : Hom.shift (restrictLift (hS := hS) f h) x n = Hom.shift f x n :=
  (rfl)

/-- The morphism into a sub-circle-MF-set, followed by the inclusion, is the morphism it comes
from. -/
@[reassoc (attr := simp)]
theorem restrictLift_restrictι (f : X ⟶ Y) (h : ∀ x, (Hom.base f).map x ∈ S) :
    restrictLift (hS := hS) f h ≫ Y.restrictι S hS = f :=
  hom_ext (by rw [comp_spaceMap, restrictι_spaceMap, restrictLift_spaceMap]; rfl)
    (by rw [comp_base, restrictι_base, restrictLift_base, MFSet.restrictLift_restrictι])

/-- If a morphism `g` from the sub-circle-MF-set on `T` restricts to `f` on a subset `S`, then at
each index in `S` the index and the isomorphism of cells of the morphism of bases of `g`, and the
shift of `g`, are those of `f`. -/
theorem restrict_data_eq_of_comp {T : Set Y.base.ι} {hT : ∀ i ∈ T, ∀ s, Y.base.faceIdx i s ∈ T}
    (hST : S ⊆ T) {f : Y.restrict S hS ⟶ X} {g : Y.restrict T hT ⟶ X}
    (h : restrictLift (restrictι Y S hS) (fun i => hST i.property) ≫ g = f) (i : S) :
    (⟨(Hom.base g).map ⟨i.val, hST i.property⟩, (Hom.base g).iso ⟨i.val, hST i.property⟩⟩ :
        Σ x : X.base.ι, Y.base.cell i.val ⟶ X.base.cell x) =
      ⟨(Hom.base f).map i, (Hom.base f).iso i⟩ ∧
    Hom.shift g ⟨i.val, hST i.property⟩ = Hom.shift f i := by
  have hb : Hom.base (restrictLift (hS := hT) (restrictι Y S hS) (fun i => hST i.property)) =
      MFSet.restrictLift (hS := hT) (Y.base.restrictι S hS) (fun i => hST i.property) := by
    simp only [restrictLift_base, restrictι_base]
  refine ⟨MFSet.restrict_data_eq_of_comp (hS := hS) (hT := hT) hST (f := Hom.base f)
    (g := Hom.base g) (by rw [← h, comp_base, hb]) i, ?_⟩
  subst h
  funext n
  rw [comp_shift_apply, restrictLift_shift_apply, restrictι_shift_apply, zero_add, hb,
    MFSet.restrictLift_iso, MFSet.restrictι_iso]
  -- The index of `i` under the lift of the inclusion is `⟨i.val, _⟩` by definition.
  exact congrArg (Hom.shift g _) (CategoryTheory.id_apply n).symm

/-! ### The sub-circle-MF-set on the range of a morphism -/

section IsoRestrictRange

variable {A Z : CircleMFSet.{v}} (ψ : A ⟶ Z) (hψ : Function.Injective (Hom.base ψ).map)

/-- A morphism of circle MF-sets `ψ : A ⟶ Z` that is injective on indices, with the space of `A`
changed along the map of spaces of `ψ`, is an isomorphism onto the sub-circle-MF-set of `Z` on
the range of its map of indices. Its forward morphism has the identity as map of spaces, the
lift of the morphism of bases of `ψ` as morphism of bases, and the shifts of `ψ`. -/
def isoRestrictRange :
    A.changeSpace (Hom.spaceMap ψ) (Hom.spaceMap_smul ψ) Z.hasPrincipalOrbitBundle ≅
      Z.restrict (Set.range (Hom.base ψ).map) (MFSet.faceIdx_mem_range_map (Hom.base ψ)) where
  hom :=
    { spaceMap := ContinuousMap.id _
      spaceMap_smul _ _ := rfl
      base := MFSet.restrictLift (Hom.base (Y := A) (Y' := Z) ψ) Set.mem_range_self
      shift := Hom.shift (Y := A) (Y' := Z) ψ
      isPLMap_shift := Hom.isPLMap_shift (Y := A) (Y' := Z) ψ
      smul_map x n := Hom.smul_map (Y := A) (Y' := Z) ψ x n }
  inv :=
    { spaceMap := ContinuousMap.id _
      spaceMap_smul _ _ := rfl
      base := (MFSet.isoRestrictRange (Hom.base ψ) hψ).inv
      shift j n := -Hom.shift ψ ((MFSet.isoRestrictRange (Hom.base ψ) hψ).inv.map j)
        ((MFSet.isoRestrictRange (Hom.base ψ) hψ).inv.iso j n)
      isPLMap_shift j := ((Hom.isPLMap_shift ψ _).comp
        (PLCell.Iso.isPLMap ((MFSet.isoRestrictRange (Hom.base ψ) hψ).inv.iso j))).addCircle_neg
      smul_map j n := by
        set b := MFSet.isoRestrictRange (Hom.base ψ) hψ
        -- The image of `j` under the inverse, followed by the forward morphism, is `j`.
        have key : Z.map (b.hom.map (b.inv.map j)).val (b.hom.iso _ (b.inv.iso j n)) =
            Z.map j.val n := by
          rw [MFSet.iso_iso_apply_of_comp_eq_id b.inv_hom_id]
          exact (Z.base.restrict _ _).apply_eqToHom_cell (fun k => ⇑(Z.map k.val))
            (MFSet.Hom.congr_map b.inv_hom_id j).symm n
        rw [MFSet.isoRestrictRange_hom, MFSet.restrictLift_iso] at key
        rw [ContinuousMap.id_apply, restrict_map, changeSpace_map, ContinuousMap.comp_apply,
          ← Hom.smul_map ψ, ← mul_smul, AddCircle.toCircle_neg, inv_mul_cancel, one_smul]
        -- The index of `b.inv.map j` under `MFSet.restrictLift` is its index under `ψ` by
        -- definition; `MFSet.restrictLift_map_coe` cannot be rewritten in `key`, since the point
        -- depends on it.
        exact key }
  -- The morphisms of bases are those of `MFSet.isoRestrictRange` by `MFSet.isoRestrictRange_hom`.
  hom_inv_id := hom_ext rfl <| by
    rw [comp_base, id_base]
    exact (congrArg (· ≫ _) (MFSet.isoRestrictRange_hom _ hψ).symm).trans
      (MFSet.isoRestrictRange (Hom.base ψ) hψ).hom_inv_id
  inv_hom_id := hom_ext rfl <| by
    rw [comp_base, id_base]
    exact (congrArg (_ ≫ ·) (MFSet.isoRestrictRange_hom _ hψ).symm).trans
      (MFSet.isoRestrictRange (Hom.base ψ) hψ).inv_hom_id

@[simp]
theorem isoRestrictRange_hom_spaceMap :
    Hom.spaceMap (isoRestrictRange ψ hψ).hom = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem isoRestrictRange_hom_base :
    Hom.base (isoRestrictRange ψ hψ).hom =
      MFSet.restrictLift (hS := MFSet.faceIdx_mem_range_map _) (Hom.base ψ) Set.mem_range_self :=
  (rfl)

@[simp]
theorem isoRestrictRange_hom_shift_apply (x : A.base.ι) (n : A.base.cell x) :
    Hom.shift (isoRestrictRange ψ hψ).hom x n = Hom.shift ψ x n :=
  (rfl)

@[simp]
theorem isoRestrictRange_inv_spaceMap :
    Hom.spaceMap (isoRestrictRange ψ hψ).inv = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem isoRestrictRange_inv_base :
    Hom.base (isoRestrictRange ψ hψ).inv = (MFSet.isoRestrictRange (Hom.base ψ) hψ).inv :=
  (rfl)

@[simp]
theorem isoRestrictRange_inv_shift_apply
    (j : (Z.restrict (Set.range (Hom.base ψ).map) (MFSet.faceIdx_mem_range_map _)).base.ι)
    (n : (Z.restrict (Set.range (Hom.base ψ).map) (MFSet.faceIdx_mem_range_map _)).base.cell j) :
    Hom.shift (isoRestrictRange ψ hψ).inv j n =
      -Hom.shift ψ ((MFSet.isoRestrictRange (Hom.base ψ) hψ).inv.map j)
        ((MFSet.isoRestrictRange (Hom.base ψ) hψ).inv.iso j n) :=
  (rfl)

/-- The morphism from `A` to the circle MF-set with space changed along the map of spaces of `ψ`,
followed by `isoRestrictRange ψ hψ`, is `ψ` as a morphism into the sub-circle-MF-set on its
range. -/
@[reassoc (attr := simp)]
theorem toChangeSpace_isoRestrictRange_hom :
    A.toChangeSpace (Hom.spaceMap ψ) (Hom.spaceMap_smul ψ) Z.hasPrincipalOrbitBundle ≫
        (isoRestrictRange ψ hψ).hom =
      restrictLift ψ Set.mem_range_self :=
  hom_ext (by rw [comp_spaceMap, toChangeSpace_spaceMap, isoRestrictRange_hom_spaceMap,
      restrictLift_spaceMap]; rfl)
    (by rw [comp_base, toChangeSpace_base, isoRestrictRange_hom_base, Category.id_comp,
      restrictLift_base])

end IsoRestrictRange

end CircleMFSet

end SymplecticGeometry

end
