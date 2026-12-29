/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.TriangulationCylinder
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Cylinder.Homotopy
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Naturality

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

The lifts are also cylinder data of this map in the family of equivariant maps of the cylinder
(`SymplecticGeometry.CircleMFSet.equivariantFamilyCylinderData`), the circle form of
`SymplecticGeometry.MFSet.cellMapFamilyCylinderData`: the morphisms over the two ends are those
of the inclusions `SymplecticGeometry.CircleMFSet.triangulationCylinderι₀` and
`SymplecticGeometry.CircleMFSet.triangulationCylinderι₁`. At the end `⊤ × {0}` the lift is `x`
on the copy of the cell, with face shift `0`; along `s × Δ¹` the compatibility is
`SymplecticGeometry.CircleMFSet.EquivariantCellMap.cylinderLift_faceAt`; and at `σ × {1}` it is the
definition of the map along the assignment, since the inclusion of the end `1` is the identity on
cells. The proof at the end `0` follows the one in
`SymplecticGeometry.MFSet.cellMapFamilyCylinderData`, and the isomorphisms of total cells of the
two inclusions are handled as in `SymplecticGeometry.CircleMFSet.EquivariantCellMap.pushforward_id`.
The chain map along the assignment (`SymplecticGeometry.CircleMFSet.chainsToSimplicialPL`, an
instance of `SymplecticGeometry.MFSet.Family.chainsAlong`) goes from the equivariant chains of `Y`
to those of `simplicialPL`. For a morphism `h` from the cylinder to `Y` that restricts to the
identity at the end `0`, the cylinder homotopy of these data
(`SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy`), followed by the map of
chains of `h`, is a homotopy from that chain map followed by the map of chains of the restriction
of `h` to the end `1` to the identity
(`SymplecticGeometry.CircleMFSet.chainsToSimplicialPLHomotopy`). Its construction adapts, step
for step, the field `homotopyInvHomId` of
`SymplecticGeometry.MFSet.IsSaturated.chainsPushforwardHomotopyEquiv`, where the same homotopy is
built for the cylinder data `SymplecticGeometry.MFSet.cellMapFamilyCylinderData`.

The chain map to the chains of `simplicialPL`, followed by the orbit map on them
(`SymplecticGeometry.CircleMFSet.simplicialPLToSingular`), is the chain map to singular chains
`SymplecticGeometry.CircleMFSet.chainsToSingular τ hτ`
(`SymplecticGeometry.CircleMFSet.chainsToSimplicialPL_comp_simplicialPLToSingular`). Both are maps
along assignments of the simplices of `τ`, followed by a pushforward in the first case, so the
naturality of `SymplecticGeometry.MFSet.Family.chainsAlong`
(`SymplecticGeometry.MFSet.Family.chainsMap_comp_chainsAlong`,
`SymplecticGeometry.MFSet.Family.chainsAlong_comp_chainsPushforward`) reduces it to the orbit maps
of the map along `simplicialPLAssignment τ hτ`: the face shift at `σ × {1}` moves only the circle
coordinate, which the orbit forgets
(`SymplecticGeometry.CircleMFSet.orbitMap_equivariantFamilyHomAlong_app`).

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.cylinderLift`: the lift of an equivariant
  map over `i` to the cylinder on `τ.cell i`.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofTriangulationCylinderOne`: an equivariant
  map over the copy of an index of `simplicialPL` in the cylinder, as one of `simplicialPL`.
* `SymplecticGeometry.CircleMFSet.equivariantFamilyHomAlong`: the map of families along
  `simplicialPLAssignment τ hτ`.
* `SymplecticGeometry.CircleMFSet.equivariantFamilyCylinderData`: its cylinder data in the family
  of equivariant maps of the cylinder.
* `SymplecticGeometry.CircleMFSet.chainsToSimplicialPL`: the chain map to the equivariant chains
  of `simplicialPL`.
* `SymplecticGeometry.CircleMFSet.chainsToSimplicialPLHomotopy`: the homotopy from that chain map,
  followed by the map of chains of a retraction restricted to the end `1`, to the identity.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.cylinderLift_faceAt`: the lift of the
  restriction to the face at `s` is the restriction of the lift to the face `s × Δ¹`.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofTriangulationCylinderOne_faceAt`: reading
  the maps of the copy of `simplicialPL` in `simplicialPL` commutes with the restrictions.
* `SymplecticGeometry.CircleMFSet.equivariantFamilyHomAlong_app`,
  `SymplecticGeometry.CircleMFSet.equivariantFamilyHomAlong_app_map_apply`: the map along the
  assignment, and its map on points.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.cast_cylinderLift_faceAt_atZero_top`,
  `EquivariantCellMap.pushforward_triangulationCylinderι₁_ofTriangulationCylinderOne`:
  the lift at the end `0`, and the maps of the copy of `simplicialPL` at the end `1`.
* `SymplecticGeometry.CircleMFSet.chainsToSimplicialPL_f_chainsLof_tmul`: the chain map on the
  summand of a generator.
* `SymplecticGeometry.CircleMFSet.orbitMap_equivariantFamilyHomAlong_app`: the orbit maps of the
  map along the assignment are those of `Y` on the simplices.
* `SymplecticGeometry.CircleMFSet.chainsToSimplicialPL_comp_simplicialPLToSingular`: the chain
  map to the chains of `simplicialPL`, followed by `simplicialPLToSingular`, is
  `chainsToSingular τ hτ`.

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

universe w w'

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

/-! ### Cylinder data, the chain map to `simplicialPL` and its homotopy -/

namespace EquivariantCellMap

variable {X}

/-- The restriction of the lift of `x` to the cylinder at the end `⊤ × {0}`, cast along
`Y.base.faceIdx i ⊤ = i`, is the image of `x` under the inclusion of the end `0`: the face of the
cylinder there is the copy of `Y.base.cell i`, on which the lift is `x`, and the face shift of the
cylinder there is that of `Y` at `⊤`, which vanishes. -/
theorem cast_cylinderLift_faceAt_atZero_top (i : Y.base.ι) (x : Y.EquivariantCellMap X i) :
    cast (congrArg ((triangulationCylinder τ hτ).EquivariantCellMap X)
        ((MFSet.triangulationCylinder_faceIdx_cyl_atZero (simplicialPLAssignment τ hτ) i ⊤).trans
          (congrArg TriangulationCylinderIdx.zero (Y.base.faceIdx_top i))))
      ((x.cylinderLift τ hτ).faceAt (atZero ⊤ : (τ.cell i).CylinderIdx)) =
      x.pushforward (triangulationCylinderι₀ τ hτ) := by
  refine (cast_eq_iff ((MFSet.triangulationCylinder_faceIdx_cyl_atZero _ i ⊤).trans
    (congrArg TriangulationCylinderIdx.zero (Y.base.faceIdx_top i))) _ _).mpr fun p => ?_
  refine Eq.trans ?_ (pushforward_map_apply _ x _).symm
  rw [faceAt_map_apply, cylinderLift_map_apply, CircleCell.Hom.inv_totalIso,
    totalIso_inv_cellHom_triangulationCylinderι₀_apply, triangulationCylinderι₀_spaceMap,
    ContinuousMap.coe_id, Prod.map_id, id_eq]
  refine congrArg x.map (Prod.ext ?_ ?_)
  · rw [toMFSet_faceIso, inv_circleShearFaceIso_apply_fst]
    refine (congrArg (fun z => inv (τ.cellIso i) z.1)
      (MFSet.inv_triangulationCylinder_faceIso_cyl_atZero_apply_coe _ i ⊤ p.1)).trans ?_
    dsimp only
    rw [PLCell.fst_cylinderAtZero, τ.inv_faceIso_apply_coe, inv_faceIso_top_apply_coe]
    simp only [PLCell.PLTriangulation.isoToPLCell_apply,
      PLCell.PLTriangulation.inv_isoToPLCell_apply]
  · rw [toMFSet_faceIso, inv_circleShearFaceIso_apply_snd (B := (triangulationCylinder τ hτ).base)]
    exact (congrArg (HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) p.2)
      ((triangulationCylinderFaceShift_cyl_atZero_apply τ hτ i ⊤ _).trans
        (Y.faceShift_top i _))).trans (sub_zero (G := AddCircle (1 : ℝ)) _)

/-- The image under the inclusion `triangulationCylinderι₁ τ hτ` of the end `1` of an equivariant
map over the copy of `k`, read as one of `simplicialPL`, is the map itself: that inclusion is the
identity on the cells and on the space, with shift `0`. -/
@[simp]
theorem pushforward_triangulationCylinderι₁_ofTriangulationCylinderOne
    {k : (simplicialPL Y.hasPrincipalOrbitBundle).base.ι}
    (x : (triangulationCylinder τ hτ).EquivariantCellMap X (one k)) :
    (x.ofTriangulationCylinderOne τ hτ).pushforward (triangulationCylinderι₁ τ hτ) = x := by
  refine EquivariantCellMap.ext fun p => ?_
  rw [pushforward_map_apply, CircleCell.Hom.inv_totalIso,
    totalIso_inv_cellHom_triangulationCylinderι₁_apply τ hτ k p,
    triangulationCylinderι₁_spaceMap, ContinuousMap.coe_id,
    Prod.map_id, id_eq, ofTriangulationCylinderOne_map]
  -- The two sides differ only in the index of `p`, which is
  -- `(Hom.base (triangulationCylinderι₁ τ hτ)).map k` on the left, `one k` by definition.
  rfl

end EquivariantCellMap

/-- The **cylinder data of the map along `CircleMFSet.simplicialPLAssignment τ hτ` of the families
of equivariant maps** (`CircleMFSet.equivariantFamilyHomAlong`), in the family of equivariant maps
of the cylinder `CircleMFSet.triangulationCylinder τ hτ`: the morphisms over the two ends are those
of the inclusions `triangulationCylinderι₀ τ hτ` and `triangulationCylinderι₁ τ hτ`
(`CircleMFSet.equivariantFamilyHomOver`), and the map at `i` is the lift to the cylinder on
`τ.cell i` (`CircleMFSet.EquivariantCellMap.cylinderLift`). This is the circle form of
`SymplecticGeometry.MFSet.cellMapFamilyCylinderData`. -/
def equivariantFamilyCylinderData :
    MFSet.Family.CylinderData (equivariantFamilyHomAlong τ hτ X)
      ((triangulationCylinder τ hτ).equivariantFamily X) where
  ψ₀ := equivariantFamilyHomOver X (triangulationCylinderι₀ τ hτ)
  ψ₁ := equivariantFamilyHomOver X (triangulationCylinderι₁ τ hτ)
  app _ x := EquivariantCellMap.cylinderLift τ hτ x
  cast_res_atZero_top i x := EquivariantCellMap.cast_cylinderLift_faceAt_atZero_top τ hτ i x
  res_interval _ s x := (EquivariantCellMap.cylinderLift_faceAt τ hτ x s).symm
  res_atOne _ _ _ :=
    (EquivariantCellMap.pushforward_triangulationCylinderι₁_ofTriangulationCylinderOne τ hτ _).symm

/-- The morphism over the end `0` of the cylinder data of the families of equivariant maps is that
of the inclusion of the end `0`. -/
@[simp]
theorem equivariantFamilyCylinderData_ψ₀ :
    (equivariantFamilyCylinderData τ hτ X).ψ₀ =
      equivariantFamilyHomOver X (triangulationCylinderι₀ τ hτ) :=
  (rfl)

/-- The morphism over the end `1` of the cylinder data of the families of equivariant maps is that
of the inclusion of the end `1`. -/
@[simp]
theorem equivariantFamilyCylinderData_ψ₁ :
    (equivariantFamilyCylinderData τ hτ X).ψ₁ =
      equivariantFamilyHomOver X (triangulationCylinderι₁ τ hτ) :=
  (rfl)

/-- The map at `i` of the cylinder data of the families of equivariant maps is the lift to the
cylinder on `τ.cell i`. -/
@[simp]
theorem equivariantFamilyCylinderData_app (i : Y.base.ι) (x : (Y.equivariantFamily X).obj i) :
    (equivariantFamilyCylinderData τ hτ X).app i x = EquivariantCellMap.cylinderLift τ hτ x :=
  (rfl)

open scoped TensorProduct

variable (R : Type w') [CommRing R]

/-- The map of chains over `R` of the morphism over the end `0` of the cylinder data of the families
of equivariant maps is the map of chains of the inclusion of the end `0`. It is a `simp` lemma that
fires before `equivariantFamilyCylinderData_ψ₀` rewrites the morphism, since after that rewrite
its morphism of bases is `MFSet.triangulationCylinderι₀ _` and
`MFSet.Family.chainsPushforward_equivariantFamilyHomOver` no longer applies. -/
@[simp↓]
theorem chainsPushforward_equivariantFamilyCylinderData_ψ₀ :
    MFSet.Family.chainsPushforward R (equivariantFamilyCylinderData τ hτ X).ψ₀ =
      chainsPushforward X R (triangulationCylinderι₀ τ hτ) :=
  (rfl)

/-- The map of chains over `R` of the morphism over the end `1` of the cylinder data of the families
of equivariant maps is the map of chains of the inclusion of the end `1`. It is a `simp` lemma that
fires before `equivariantFamilyCylinderData_ψ₁` rewrites the morphism, since after that rewrite
its morphism of bases is `MFSet.triangulationCylinderι₁ _` and
`MFSet.Family.chainsPushforward_equivariantFamilyHomOver` no longer applies. -/
@[simp↓]
theorem chainsPushforward_equivariantFamilyCylinderData_ψ₁ :
    MFSet.Family.chainsPushforward R (equivariantFamilyCylinderData τ hτ X).ψ₁ =
      chainsPushforward X R (triangulationCylinderι₁ τ hτ) :=
  (rfl)

/-- The **chain map from the equivariant chains of `Y` to those of
`CircleMFSet.simplicialPL Y.hasPrincipalOrbitBundle`**, over a commutative ring `R`: the chain map
along the assignment `CircleMFSet.simplicialPLAssignment τ hτ`
(`SymplecticGeometry.MFSet.Family.chainsAlong`) of the map of families of equivariant maps
`CircleMFSet.equivariantFamilyHomAlong τ hτ X`. It sends a generator over an index `i` to the
image of the fundamental chain of the triangulation of `τ.cell i` under the map along the
assignment (`CircleMFSet.chainsToSimplicialPL_f_chainsLof_tmul`). It is the circle form of
`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial`, the chain map of
[Pardon2016, Lemma 8.7.7], as in the proof of [Pardon2016, Lemma 8.7.10]. -/
def chainsToSimplicialPL :
    Y.chains X R ⟶ (simplicialPL Y.hasPrincipalOrbitBundle).chains X R :=
  MFSet.Family.chainsAlong R hτ (equivariantFamilyHomAlong τ hτ X)

/-- `SymplecticGeometry.CircleMFSet.chainsToSimplicialPL` unfolded. -/
theorem chainsToSimplicialPL_def :
    chainsToSimplicialPL τ hτ X R =
      MFSet.Family.chainsAlong R hτ (equivariantFamilyHomAlong τ hτ X) :=
  (rfl)

/-- The chain map to the chains of `simplicialPL` on the summand of a generator `g`, at `r ⊗ z`:
`r` times the image under the map along `equivariantFamilyHomAlong τ hτ X` of the fundamental
chain of the triangulation of `τ.cell g.idx` on the transport of `z` along `τ.cellIso g.idx`. -/
theorem chainsToSimplicialPL_f_chainsLof_tmul {n : ℕ} (g : (Y.equivariantFamily X).Generator n)
    (r : R) (z : (Y.base.cell g.idx).orientation ⊤) :
    ((chainsToSimplicialPL τ hτ X R).f n).hom (MFSet.Family.chainsLof R g (r ⊗ₜ z)) =
      r ⊗ₜ (equivariantFamilyHomAlong τ hτ X).simplicialToIntChains g.idx g.val n
        (LinearEquiv.cast (R := ℤ)
          (M := TauCeti.OrderedSimplicialChain (τ.cell g.idx).triangulation.K ℤ)
          (by rw [g.dim_top_triangulation τ])
          ((τ.cell g.idx).fundamentalChain ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) := by
  rw [chainsToSimplicialPL_def, MFSet.Family.chainsAlong_f_chainsLof_tmul]

variable {τ hτ} in
/-- **The homotopy of the chain map to the chains of `simplicialPL`.** For a morphism
`h : CircleMFSet.triangulationCylinder τ hτ ⟶ Y` that restricts to the identity of `Y` at the end
`0`, the chain map `CircleMFSet.chainsToSimplicialPL τ hτ X R`, followed by the map of chains of
the restriction `triangulationCylinderι₁ τ hτ ≫ h` of `h` to the end `1`, is homotopic to the
identity. It is the cylinder homotopy
`SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy` of the cylinder data
`CircleMFSet.equivariantFamilyCylinderData τ hτ X`, followed by the map of chains of `h`; the
construction adapts the field `homotopyInvHomId` of
`SymplecticGeometry.MFSet.IsSaturated.chainsPushforwardHomotopyEquiv`. Such an
`h` exists when `Y` is saturated
(`CircleMFSet.IsSaturated.exists_triangulationCylinder_retraction`); the homotopy does not ask
for saturation. It plays the part, for the circle MF-sets of this library, of the homotopy given
by the cylinder in Pardon's proof of [Pardon2016, Lemma 8.7.10]. -/
def chainsToSimplicialPLHomotopy {h : triangulationCylinder τ hτ ⟶ Y}
    (hh : triangulationCylinderι₀ τ hτ ≫ h = 𝟙 Y) :
    Homotopy
      (chainsToSimplicialPL τ hτ X R ≫ chainsPushforward X R (triangulationCylinderι₁ τ hτ ≫ h))
      (𝟙 _) :=
  (Homotopy.ofEq (by
    rw [chainsPushforward_comp, chainsToSimplicialPL_def,
      chainsPushforward_equivariantFamilyCylinderData_ψ₁, Category.assoc])).trans <|
    (((equivariantFamilyCylinderData τ hτ X).chainsCylinderHomotopy hτ R).compRight
        (chainsPushforward X R h)).trans <|
      Homotopy.ofEq (by
        rw [chainsPushforward_equivariantFamilyCylinderData_ψ₀, ← chainsPushforward_comp, hh,
          chainsPushforward_id])

variable {τ hτ} in
/-- The components of the homotopy of the chain map to the chains of `simplicialPL` are those of
the cylinder homotopy of the cylinder data of the families of equivariant maps, followed by the map
of chains of `h`. -/
theorem chainsToSimplicialPLHomotopy_hom {h : triangulationCylinder τ hτ ⟶ Y}
    (hh : triangulationCylinderι₀ τ hτ ≫ h = 𝟙 Y) (i j : ℕ) :
    (chainsToSimplicialPLHomotopy X R hh).hom i j =
      ((equivariantFamilyCylinderData τ hτ X).chainsCylinderHomotopy hτ R).hom i j ≫
        (chainsPushforward X R h).f j := by
  rw [chainsToSimplicialPLHomotopy, Homotopy.trans_hom, Homotopy.trans_hom, Homotopy.ofEq_hom,
    Homotopy.ofEq_hom, Pi.zero_apply, Pi.zero_apply, zero_add, add_zero, Homotopy.compRight_hom]

/-! ### The chain map to singular chains through `simplicialPL` -/

/-- **The orbit maps of the map along `CircleMFSet.simplicialPLAssignment τ hτ`**: the orbit map
of the image of `x` at a simplex `σ` of `τ.cell i` is the image of the orbit map of `x` under the
map along the same assignment of the families of continuous maps from the cells
(`MFSet.cellMapFamilyHomAlong`). The face shift of the cylinder at `σ × {1}` only moves the circle
coordinate, which the orbit forgets. -/
theorem orbitMap_equivariantFamilyHomAlong_app (i : Y.base.ι)
    (σ : Face (τ.cell i).triangulation.K) (x : (Y.equivariantFamily X).obj i) :
    EquivariantCellMap.orbitMap (Y := simplicialPL Y.hasPrincipalOrbitBundle)
        ((equivariantFamilyHomAlong τ hτ X).app i σ x) =
      (cellMapFamilyHomAlong (MulAction.orbitRel.Quotient Circle (X × Y.space))
        (simplicialPLAssignment τ hτ)).app i σ (EquivariantCellMap.orbitMap (Y := Y) x) :=
  ContinuousMap.ext fun y => by
    obtain ⟨z, rfl⟩ : ∃ z, (cylinderFaceAtOneIso σ ≫ (simplicialPLAssignment τ hτ).iso i σ) z = y :=
      ⟨inv (cylinderFaceAtOneIso σ ≫ (simplicialPLAssignment τ hτ).iso i σ) y,
        IsIso.inv_hom_id_apply _ _⟩
    rw [cellMapFamilyHomAlong_app_apply_cylinderFaceAtOneIso_comp,
      EquivariantCellMap.orbitMap_apply,
      equivariantFamilyHomAlong_app_map_apply_cylinderFaceAtOneIso_comp]
    refine (EquivariantCellMap.mk_map_eq_orbitMap x _).trans ?_
    simp only [PLTriangulation.inv_isoToPLCell_apply]

/-- **The chain map to the chains of `simplicialPL`, followed by the orbit map on them, is the
chain map to singular chains of `τ`**: `CircleMFSet.chainsToSimplicialPL τ hτ X R` followed by
`CircleMFSet.simplicialPLToSingular Y.hasPrincipalOrbitBundle X R` is
`CircleMFSet.chainsToSingular τ hτ X R`, the chain map to the singular chains of
`(X × Y.space)/S¹` through the chain map `MFSet.Triangulation.chainsToSimplicial` of `τ`. The
proof reduces it, by the naturality of `MFSet.Family.chainsAlong` in the families and under
pushforwards, to two facts: the orbit maps of the map along `simplicialPLAssignment τ hτ` are the
restrictions of those of `Y` (`orbitMap_equivariantFamilyHomAlong_app`), and that assignment
followed by `CircleMFSet.simplicialPLBaseToSimplicial` is the assignment by dimension
`MFSet.Triangulation.simplicialAssignment hτ`. -/
theorem chainsToSimplicialPL_comp_simplicialPLToSingular (X : Type) [TopologicalSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] (R : Type) [CommRing R] :
    chainsToSimplicialPL τ hτ X R ≫ simplicialPLToSingular Y.hasPrincipalOrbitBundle X R =
      chainsToSingular τ hτ X R := by
  rw [simplicialPLToSingular_def, chainsToSingularOfBaseHom_def, chainsToSimplicialPL_def,
    ← MFSet.Family.chainsMap_comp_chainsAlong_assoc R hτ (equivariantFamilyHomAlong τ hτ X)
      (cellMapFamilyHomAlong _ (simplicialPLAssignment τ hτ)) (Y.orbitFamilyHom X)
      ((simplicialPL Y.hasPrincipalOrbitBundle).orbitFamilyHom X)
      fun i σ x => by
        rw [orbitFamilyHom_app, orbitFamilyHom_app]
        exact orbitMap_equivariantFamilyHomAlong_app τ hτ X i σ x,
    MFSet.chainsPushforward_def,
    MFSet.Family.chainsAlong_comp_chainsPushforward_assoc R hτ _ _
      (cellMapFamilyHomAlong _ (simplicialAssignment hτ))
      (fun i σ => by
        rw [simplicialPLBaseToSimplicial_map, simplicialPLAssignment_idx, simplicialAssignment_idx])
      (fun i σ => by
        rw [simplicialPLBaseToSimplicial_iso, simplicialPLAssignment_iso, simplicialAssignment_iso]
        exact heq_of_eq (Category.comp_id _))
      fun i σ x => by
        refine (cast_eq _ _).trans (ContinuousMap.ext fun p => ?_)
        rw [MFSet.cellMapFamilyHomOver_app_apply, cellMapFamilyHomAlong_app_apply]
        refine Eq.trans ?_ (cellMapFamilyHomAlong_app_apply _ _ _ _ _ _).symm
        -- The inverse of the identity isomorphism of cells of `simplicialPLBaseToSimplicial` fixes
        -- `p` (`rw` cannot use `simplicialPLBaseToSimplicial_iso`, since the type of `p` depends on
        -- it), and the identifications of the two assignments are both `stdSimplexIsoSimplex` by
        -- definition (`simplicialPLAssignment_iso`, `simplicialAssignment_iso`).
        exact congrArg (fun q => x (inv (cylinderFaceAtOneIso σ)
          (inv ((simplicialAssignment hτ).iso i σ) q)).val.1) (PLCell.inv_id_apply _ p),
    chainsToSingular_def, MFSet.Triangulation.chainsToSimplicial_def]
  -- The two sides differ only in writing the space of the orbit space as
  -- `(simplicialPL Y.hasPrincipalOrbitBundle).space` or as `Y.space`, the same by definition
  -- (`simplicialPL_space`), which `rw` cannot use inside the types.
  rfl

end SymplecticGeometry.CircleMFSet
