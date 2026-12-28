/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.TriangulationCylinder

/-!
# Equivariant maps along an ordered triangulation of a circle MF-set

Let `Y` be a circle MF-set, `τ` an ordered triangulation of its MF-set of bases and `X` a space
with an action of `Circle`. This file builds the map of families along the assignment
`SymplecticGeometry.CircleMFSet.simplicialPLAssignment τ hτ`
(`SymplecticGeometry.MFSet.Family.HomAlong`) from the family of equivariant maps of `Y` to that
of `SymplecticGeometry.CircleMFSet.simplicialPL Y.hasPrincipalOrbitBundle`:
`SymplecticGeometry.CircleMFSet.equivariantFamilyHomAlong`. It is the data of the circle form of
the chain map `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` of
[Pardon2016, Lemma 8.7.7], used in the proof of [Pardon2016, Lemma 8.7.10].

The map is built on the circle MF-set `SymplecticGeometry.CircleMFSet.triangulationCylinder τ hτ`,
as `SymplecticGeometry.MFSet.cellMapFamilyHomAlong` is built on the cylinder MF-set. An
equivariant map `x` over the index `i` of `Y` lifts to the cylinder on `τ.cell i`, as the map
`(n, t, u) ↦ x (n, u)` (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.cylinderLift`); its
second component is the map of the cylinder, `(n, t) ↦ Y.map i n`, moved by `u`. At a simplex `σ`
of `τ.cell i`, the map along the assignment restricts that lift to the face `σ × {1}` of the
cylinder, whose index is the copy of the class of `σ` in `simplicialPL`, and reads it as an
equivariant map of `simplicialPL`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofTriangulationCylinderOne`). That restriction
goes through the face shift of the cylinder at `σ × {1}`, so it is not a plain restriction of
`x`: it moves the circle coordinate by the piecewise-linear shift from `Y.map i` on `σ` to the
chosen representative of its class.

Its two compatibilities are those of the restrictions of the family of equivariant maps of the
cylinder to faces of faces (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.cast_faceAt_faceAt`):
the faces of the copy of `simplicialPL` are those of `simplicialPL`, with its face shifts
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofTriangulationCylinderOne_faceAt`), and the
lift of the restriction of `x` to the face at `s` is the restriction of the lift to the face
`s × Δ¹`, whose face shift is that of `Y` at `s`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.cylinderLift_faceAt`).

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.cylinderLift`: the lift of an equivariant
  map over `i` to the cylinder on `τ.cell i`.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofTriangulationCylinderOne`: an equivariant
  map over the copy of an index of `simplicialPL` in the cylinder, as one of `simplicialPL`.
* `SymplecticGeometry.CircleMFSet.equivariantFamilyHomAlong`: the map of families along
  `simplicialPLAssignment τ hτ`.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.cylinderLift_faceAt`: the lift of the
  restriction to the face at `s` is the restriction of the lift to the face `s × Δ¹`.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofTriangulationCylinderOne_faceAt`: reading
  the maps of the copy of `simplicialPL` in `simplicialPL` commutes with the restrictions.
* `SymplecticGeometry.CircleMFSet.equivariantFamilyHomAlong_app`,
  `SymplecticGeometry.CircleMFSet.equivariantFamilyHomAlong_app_map_apply`: the map along the
  assignment, and its map on points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proofs of
  Lemmas 8.7.7 and 8.7.10 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

namespace SymplecticGeometry.CircleMFSet

open CategoryTheory PLCell PLCell.CylinderIdx MFSet MFSet.Triangulation
open TriangulationCylinderIdx (cyl one)
open TauCeti.SetLike (Face)

universe w

variable {Y : CircleMFSet.{0}} (τ : Y.base.Triangulation) (hτ : τ.IsOrdered)
  {X : Type w} [TopologicalSpace X] [MulAction Circle X]

namespace EquivariantCellMap

/-- The **lift of an equivariant map** `x` over the index `i` of `Y` to the cylinder on
`τ.cell i`: the equivariant map over `cyl i` of `CircleMFSet.triangulationCylinder τ hτ` that
takes a point `(p, u)` of the total cell, `p` a point of the cylinder, to the value of `x` at the
first coordinate of `p`, read in `Y.base.cell i`, and `u` (`cylinderLift_map_apply`). -/
def cylinderLift {i : Y.base.ι} (x : Y.EquivariantCellMap X i) :
    (triangulationCylinder τ hτ).EquivariantCellMap X (cyl i) where
  map := x.map.comp ⟨fun p => ((inv (τ.cellIso i) p.1.1, p.2) : (Y.circleCell i).total),
    ((ContinuousMap.ofClass (ConcreteCategory.hom (inv (τ.cellIso i)))).continuous.comp
      (continuous_fst.comp continuous_fst)).prodMk continuous_snd⟩
  map_add p a b := x.map_add _ a b
  snd_map p := by
    rw [ContinuousMap.comp_apply, x.snd_map, CircleCell.totalMap_apply,
      CircleCell.totalMap_apply]
    simp only [ContinuousMap.coe_mk, circleCell_map, triangulationCylinder_map,
      PLTriangulation.inv_isoToPLCell_apply]
    exact congrArg _ (triangulationCylinderMap_cyl_apply τ hτ i p.1).symm

/-- The lift of `x` to the cylinder takes `(p, u)` to the value of `x` at the first coordinate of
`p`, read in `Y.base.cell i` through the inverse of `τ.cellIso i`, and `u`. -/
@[simp]
theorem cylinderLift_map_apply {i : Y.base.ι} (x : Y.EquivariantCellMap X i)
    (p : ((triangulationCylinder τ hτ).circleCell (cyl i)).total) :
    (x.cylinderLift τ hτ).map p =
      x.map ((inv (τ.cellIso i) p.1.1, p.2) : (Y.circleCell i).total) :=
  (rfl)

/-- The lift to the cylinder of the restriction of `x` to the face at `s` is the restriction of
the lift of `x` to the face of the cylinder at `s × Δ¹`: the face shift of the cylinder there is
that of `Y` at `s`, at the point below. -/
theorem cylinderLift_faceAt {i : Y.base.ι} (x : Y.EquivariantCellMap X i) (s : (τ.cell i).Idx) :
    (x.faceAt s).cylinderLift τ hτ =
      (x.cylinderLift τ hτ).faceAt (interval s : (τ.cell i).CylinderIdx) := by
  refine EquivariantCellMap.ext fun p => ?_
  rw [cylinderLift_map_apply, faceAt_map_apply, faceAt_map_apply, cylinderLift_map_apply]
  -- The first coordinates of the two points of the face of `Y.base.cell i` at `s`.
  have hfst : ∀ q : (Y.base.cell (Y.base.faceIdx i s)),
      q = p.1.1 → (inv (Y.base.faceIso i s) q).val =
        (inv ((triangulationCylinder τ hτ).base.faceIso (cyl i)
          (interval s : (τ.cell i).CylinderIdx)) p.1).val.1 := by
    rintro q rfl
    exact ((fst_inv_triangulationCylinder_faceIso_cyl_interval_apply _ i s p.1).trans
      (τ.inv_faceIso_apply_coe i s _)).symm
  refine congrArg x.map (Prod.ext ?_ ?_)
  · simp only [toMFSet_faceIso, PLTriangulation.inv_isoToPLCell_apply]
    rw [inv_circleShearFaceIso_apply_fst, inv_circleShearFaceIso_apply_fst]
    exact hfst _ rfl
  · simp only [toMFSet_faceIso, PLTriangulation.inv_isoToPLCell_apply]
    rw [inv_circleShearFaceIso_apply_snd,
      inv_circleShearFaceIso_apply_snd (B := (triangulationCylinder τ hτ).base)]
    -- The face shift of the cylinder at `s × Δ¹` is that of `Y` at `s`, at the point below.
    refine congrArg₂ _ rfl (congrArg (Y.faceShift i s) (Subtype.ext ?_))
    refine Eq.trans ?_ (τ.cylinderFaceIntervalFst_coe i s _).symm
    dsimp only
    rw [inv_circleShearFaceIso_apply_fst, inv_circleShearFaceIso_apply_fst]
    exact hfst _ rfl

/-- An **equivariant map over the copy of an index `k` of `simplicialPL`** in the cylinder
`CircleMFSet.triangulationCylinder τ hτ`, read as an equivariant map over `k` of
`CircleMFSet.simplicialPL Y.hasPrincipalOrbitBundle`: the cell of `one k` is that of `k`, and the
map of the cylinder there is that of `simplicialPL` at `k`, so the map is the same. -/
def ofTriangulationCylinderOne {k : (simplicialPL Y.hasPrincipalOrbitBundle).base.ι}
    (x : (triangulationCylinder τ hτ).EquivariantCellMap X (one k)) :
    (simplicialPL Y.hasPrincipalOrbitBundle).EquivariantCellMap X k :=
  ⟨x.map, x.map_add, x.snd_map⟩

/-- An equivariant map over the copy of `k`, read as one of `simplicialPL`, has the same map. -/
@[simp]
theorem ofTriangulationCylinderOne_map {k : (simplicialPL Y.hasPrincipalOrbitBundle).base.ι}
    (x : (triangulationCylinder τ hτ).EquivariantCellMap X (one k)) :
    (x.ofTriangulationCylinderOne τ hτ).map = x.map :=
  (rfl)

/-- Reading an equivariant map over the copy of `k` as one of `simplicialPL` respects heterogeneous
equality along an equality of indices `k = k'`. -/
theorem ofTriangulationCylinderOne_hcongr {k k' : (simplicialPL Y.hasPrincipalOrbitBundle).base.ι}
    (hk : k = k') {x : (triangulationCylinder τ hτ).EquivariantCellMap X (one k)}
    {x' : (triangulationCylinder τ hτ).EquivariantCellMap X (one k')} (hx : x ≍ x') :
    x.ofTriangulationCylinderOne τ hτ ≍ x'.ofTriangulationCylinderOne τ hτ := by
  subst hk
  cases hx
  rfl

/-- Reading the equivariant maps over the copy of `simplicialPL` in the cylinder as maps of
`simplicialPL` commutes with the restrictions to faces: the face identifications and face shifts
of the cylinder at `one k` are those of `simplicialPL` at `k`. -/
theorem ofTriangulationCylinderOne_faceAt {k : (simplicialPL Y.hasPrincipalOrbitBundle).base.ι}
    (x : (triangulationCylinder τ hτ).EquivariantCellMap X (one k))
    (V : ((simplicialPL Y.hasPrincipalOrbitBundle).base.cell k).Idx) :
    (x.ofTriangulationCylinderOne τ hτ).faceAt V =
      (x.faceAt V).ofTriangulationCylinderOne τ hτ := by
  refine EquivariantCellMap.ext fun p => ?_
  rw [faceAt_map_apply, ofTriangulationCylinderOne_map, ofTriangulationCylinderOne_map,
    faceAt_map_apply]
  refine congrArg x.map (Prod.ext ?_ ?_)
  · rw [toMFSet_faceIso, toMFSet_faceIso, inv_circleShearFaceIso_apply_fst,
      inv_circleShearFaceIso_apply_fst]
    -- The face identification of the cylinder at `one k` is that of `simplicialPL` at `k`, by
    -- definition (`MFSet.triangulationCylinder_faceIso_one`).
    rfl
  · rw [toMFSet_faceIso, toMFSet_faceIso, inv_circleShearFaceIso_apply_snd,
      inv_circleShearFaceIso_apply_snd (B := (triangulationCylinder τ hτ).base)]
    -- The face shift of the cylinder at `one k` is that of `simplicialPL` at `k`, by definition
    -- (`CircleMFSet.triangulationCylinderFaceShift_one`).
    refine congrArg₂ _ rfl
      (congrArg ((simplicialPL Y.hasPrincipalOrbitBundle).faceShift k V) (Subtype.ext ?_))
    dsimp only
    rw [inv_circleShearFaceIso_apply_fst, inv_circleShearFaceIso_apply_fst]
    -- As above, for the face identification.
    rfl

end EquivariantCellMap

variable (X) in
/-- The **map along the assignment `CircleMFSet.simplicialPLAssignment τ hτ` of the families of
equivariant maps**, from that of `Y` to that of
`CircleMFSet.simplicialPL Y.hasPrincipalOrbitBundle`: at an index `i` and a simplex `σ` of
`τ.cell i`, an equivariant map `x` over `i` goes to the restriction of its lift to the cylinder
on `τ.cell i` to the face `σ × {1}`, read as an equivariant map of `simplicialPL` over the
class of `σ`. That restriction moves the circle coordinate by the face shift of the cylinder at
`σ × {1}`, the piecewise-linear shift from `Y.map i` on `σ` to the chosen representative of its
class. -/
def equivariantFamilyHomAlong :
    (Y.equivariantFamily X).HomAlong (simplicialPLAssignment τ hτ)
      ((simplicialPL Y.hasPrincipalOrbitBundle).equivariantFamily X) where
  app i σ x := EquivariantCellMap.ofTriangulationCylinderOne τ hτ
    ((EquivariantCellMap.cylinderLift τ hτ x).faceAt (atOne σ : (τ.cell i).CylinderIdx))
  cast_res_app i σ t ρ ht x := by
    refine cast_eq_iff_heq.mpr ?_
    rw [equivariantFamily_res, EquivariantCellMap.ofTriangulationCylinderOne_faceAt]
    refine EquivariantCellMap.ofTriangulationCylinderOne_hcongr τ hτ
      ((simplicialPLAssignment τ hτ).faceIdx_idx i σ t ht) ?_
    -- In the cylinder, the face identification of `cyl i` at `σ × {1}` is
    -- `cylinderFaceAtOneIso σ ≫ (simplicialPLAssignment τ hτ).iso i σ` and the face of `one k`
    -- at `V` is that of `simplicialPL`, both by definition, so the left side is a restriction of
    -- a restriction in the family of equivariant maps of the cylinder.
    refine (heq_of_cast_eq _ ((EquivariantCellMap.cylinderLift τ hτ x).cast_faceAt_faceAt
      (atOne σ : (τ.cell i).CylinderIdx) t)).trans ?_
    exact ((triangulationCylinder τ hτ).equivariantFamily X).res_hcongr rfl (heq_of_eq ht) .rfl
  cast_app_res i s ρ hc x := by
    refine cast_eq_iff_heq.mpr ?_
    rw [equivariantFamily_res, EquivariantCellMap.cylinderLift_faceAt]
    refine EquivariantCellMap.ofTriangulationCylinderOne_hcongr τ hτ
      ((simplicialPLAssignment τ hτ).idx_faceOrderIso i s ρ hc) ?_
    refine HEq.trans ?_ (heq_of_cast_eq _
      ((EquivariantCellMap.cylinderLift τ hτ x).cast_faceAt_faceAt
        (interval s : (τ.cell i).CylinderIdx) ⟨atOne ρ, hc⟩))
    exact ((triangulationCylinder τ hτ).equivariantFamily X).res_hcongr rfl
      (heq_of_eq (τ.cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne i
        ⟨atOne ρ, hc⟩ hc rfl).symm) .rfl

variable (X)

/-- The map along `CircleMFSet.simplicialPLAssignment τ hτ` of the families of equivariant maps,
at a simplex `σ` of `τ.cell i`, is the restriction of the lift to the cylinder to the face
`σ × {1}`, read as an equivariant map of `simplicialPL`. -/
theorem equivariantFamilyHomAlong_app (i : Y.base.ι) (σ : Face (τ.cell i).triangulation.K)
    (x : (Y.equivariantFamily X).obj i) :
    (equivariantFamilyHomAlong τ hτ X).app i σ x =
      EquivariantCellMap.ofTriangulationCylinderOne τ hτ
        ((EquivariantCellMap.cylinderLift τ hτ x).faceAt (atOne σ : (τ.cell i).CylinderIdx)) :=
  (rfl)

/-- The map along `CircleMFSet.simplicialPLAssignment τ hτ` of the families of equivariant maps
takes `x`, at a simplex `σ` of `τ.cell i`, to the equivariant map whose value at a point `(y, u)`
is the value of `x` at `(n, u - c z)`. Here `z` is the point of the face `σ × {1}` of the cylinder
on `τ.cell i` given by the inverses of `(simplicialPLAssignment τ hτ).iso i σ` and of
`PLCell.cylinderFaceAtOneIso σ` at `y`, `n` is its first coordinate, read in `Y.base.cell i`, and
`c` is the face shift `CircleMFSet.triangulationCylinderFaceShift` of the cylinder at `σ × {1}`. -/
@[simp]
theorem equivariantFamilyHomAlong_app_map_apply (i : Y.base.ι)
    (σ : Face (τ.cell i).triangulation.K) (x : (Y.equivariantFamily X).obj i)
    (p : ((simplicialPL Y.hasPrincipalOrbitBundle).circleCell
      ((simplicialPLAssignment τ hτ).idx i σ)).total) :
    EquivariantCellMap.map (X := X) ((equivariantFamilyHomAlong τ hτ X).app i σ x) p =
      EquivariantCellMap.map (X := X) x
        ((inv (τ.cellIso i)
            (inv (cylinderFaceAtOneIso σ) (inv ((simplicialPLAssignment τ hτ).iso i σ) p.1)).val.1,
          HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) p.2
            (triangulationCylinderFaceShift τ hτ (cyl i) (atOne σ)
              (inv (cylinderFaceAtOneIso σ) (inv ((simplicialPLAssignment τ hτ).iso i σ) p.1)))) :
          (Y.circleCell i).total) := by
  rw [equivariantFamilyHomAlong_app, EquivariantCellMap.ofTriangulationCylinderOne_map,
    EquivariantCellMap.faceAt_map_apply, EquivariantCellMap.cylinderLift_map_apply]
  -- The point of the face `σ × {1}` below `p`.
  have hz : (inv ((triangulationCylinder τ hτ).base.faceIso (cyl i)
      (atOne σ : (τ.cell i).CylinderIdx)) p.1).val =
      (inv (cylinderFaceAtOneIso σ) (inv ((simplicialPLAssignment τ hτ).iso i σ) p.1)).val :=
    inv_triangulationCylinder_faceIso_cyl_atOne_apply_coe _ i σ p.1
  refine congrArg x.map (Prod.ext ?_ ?_)
  · rw [toMFSet_faceIso, inv_circleShearFaceIso_apply_fst, hz]
  · rw [toMFSet_faceIso, inv_circleShearFaceIso_apply_snd]
    refine congrArg₂ _ rfl (congrArg (triangulationCylinderFaceShift τ hτ (cyl i) (atOne σ))
      (Subtype.ext ?_))
    exact (inv_circleShearFaceIso_apply_fst _ _ _).trans hz

/-- The map along `CircleMFSet.simplicialPLAssignment τ hτ` of the families of equivariant maps
takes, at a simplex `σ` of `τ.cell i`, at the point `(y, u)` with `y` the image of a point `z` of
the face `σ × {1}` of the cylinder on `τ.cell i` under
`PLCell.cylinderFaceAtOneIso σ ≫ (simplicialPLAssignment τ hτ).iso i σ`, the value of `x` at the
first coordinate of `z`, read in `Y.base.cell i`, and `u` minus the face shift of the cylinder at
`σ × {1}` at `z`. -/
theorem equivariantFamilyHomAlong_app_map_apply_cylinderFaceAtOneIso_comp (i : Y.base.ι)
    (σ : Face (τ.cell i).triangulation.K) (x : (Y.equivariantFamily X).obj i)
    (z : (τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)) (u : AddCircle (1 : ℝ)) :
    EquivariantCellMap.map (X := X) ((equivariantFamilyHomAlong τ hτ X).app i σ x)
        (((cylinderFaceAtOneIso σ ≫ (simplicialPLAssignment τ hτ).iso i σ) z, u) :
          ((simplicialPL Y.hasPrincipalOrbitBundle).circleCell
            ((simplicialPLAssignment τ hτ).idx i σ)).total) =
      EquivariantCellMap.map (X := X) x
        ((inv (τ.cellIso i) z.val.1,
          HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) u
            (triangulationCylinderFaceShift τ hτ (cyl i) (atOne σ) z)) :
          (Y.circleCell i).total) := by
  rw [equivariantFamilyHomAlong_app_map_apply, ConcreteCategory.comp_apply,
    IsIso.hom_inv_id_apply, IsIso.hom_inv_id_apply]

end SymplecticGeometry.CircleMFSet
