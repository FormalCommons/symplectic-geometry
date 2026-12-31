/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.PL
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Family
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Extension

/-!
# The cylinder of a triangulation of a circle MF-set onto lifted simplices up to PL shifts

Let `Y` be a circle MF-set and `τ` an ordered triangulation of its MF-set of bases. For an index
`i` and a simplex `σ` of the triangulation of the cell `τ.cell i`, the map along the assignment by
dimension `SymplecticGeometry.MFSet.Triangulation.simplicialAssignment` of the families of
continuous maps (`SymplecticGeometry.MFSet.cellMapFamilyHomAlong`) sends `Y.map i` to a
continuous map from the standard simplex of dimension `σ.card - 1` to `Y.space`: `Y.map i` read
on the simplex `σ × {1}` at the end `1` of the cylinder on `τ.cell i`, through the increasing
identification `PLCell.stdSimplexIsoSimplex`. Sending `σ` to the class of that map up to
piecewise-linear shifts gives an assignment of the simplices of `τ` to the MF-set of bases of the
circle MF-set `SymplecticGeometry.CircleMFSet.simplicialPL Y.hasPrincipalOrbitBundle`
(`SymplecticGeometry.CircleMFSet.simplicialPLAssignment`). Its identifications of cells are
those of `simplicialAssignment`, since the cells and face identifications of the base of
`simplicialPL` are those of the standard simplicial MF-set, and its compatibilities of
identifications are those of `simplicialAssignment`.

Its compatibilities of indices are proved on points. The face of the class of a simplex `σ` at a
face `ρ` of `σ` is the class of `ρ`, by the compatibility of `cellMapFamilyHomAlong` with the
faces of simplices. Across a face `s` of `Y.base.cell i`, the map of a simplex `ρ` in that face
and the map of its image under `τ.faceIso i s` differ by the face shift of `Y` at `s`
(`SymplecticGeometry.CircleMFSet.smul_map_faceIso`), which is piecewise linear: the two maps are
not equal, but they have the same class. This is why the end `1` of the cylinder of a
triangulation of a circle MF-set is `simplicialPL` and not the circle MF-set of lifted simplices
themselves; the cylinder is that of Pardon's proof of [Pardon2016, Lemma 8.7.10].

The circle MF-set `SymplecticGeometry.CircleMFSet.triangulationCylinder τ hτ` has space `Y.space`
and as base the cylinder MF-set `SymplecticGeometry.MFSet.triangulationCylinder` of this
assignment. Its maps (`SymplecticGeometry.CircleMFSet.triangulationCylinderMap`) are those of `Y`
on the copy of `Y` at the end `0`, `(n, t) ↦ Y.map i n` on the cylinder on `τ.cell i`
(`SymplecticGeometry.MFSet.cylinderLift`), and those of `simplicialPL` on its copy at the end `1`.
Its face shifts (`SymplecticGeometry.CircleMFSet.triangulationCylinderFaceShift`) are those of `Y`
and of `simplicialPL` on their copies, those of `Y` at the faces `s × Δ¹` and `s × {0}` of a
cylinder, read at the point below in the face of `Y.base.cell i` at `s`, and at a face `σ × {1}`
the piecewise-linear shift of `exists_isPLMap_smul_map_simplicialPLAssignment_idx`, chosen. The
inclusions of the two ends, `SymplecticGeometry.CircleMFSet.triangulationCylinderι₀` and
`SymplecticGeometry.CircleMFSet.triangulationCylinderι₁`, have the identity of `Y.space` as map of
spaces, the inclusions of the ends of `MFSet.triangulationCylinder` as morphisms of bases, and
shift `0`.

When `Y` is saturated, the identity of `Y` extends along the inclusion of the end `0`, which is
injective on indices, to a retraction `h` of the cylinder onto `Y` with the identity of `Y.space`
as map of spaces
(`SymplecticGeometry.CircleMFSet.IsSaturated.exists_triangulationCylinder_retraction`,
from `SymplecticGeometry.CircleMFSet.IsSaturated.exists_comp_eq_of_injective`). Every such `h`, and
its restriction `triangulationCylinderι₁ τ hτ ≫ h` to the end `1`, a morphism from `simplicialPL`
to `Y`, have the identity as map of spaces, as both inclusions of the ends do.

## Main definitions

* `SymplecticGeometry.CircleMFSet.simplicialPLAssignment`: the assignment of the simplices of an
  ordered triangulation of the base of `Y` to the base of `simplicialPL Y.hasPrincipalOrbitBundle`.
* `SymplecticGeometry.CircleMFSet.triangulationCylinderMap`,
  `SymplecticGeometry.CircleMFSet.triangulationCylinderFaceShift`: the maps and face shifts of the
  cylinder.
* `SymplecticGeometry.CircleMFSet.triangulationCylinder`: the cylinder of an ordered
  triangulation of the base of `Y`, as a circle MF-set.
* `SymplecticGeometry.CircleMFSet.triangulationCylinderι₀`,
  `SymplecticGeometry.CircleMFSet.triangulationCylinderι₁`: the inclusions of its two ends.

## Main results

* `SymplecticGeometry.CircleMFSet.simplicialPLAssignment_idx`,
  `SymplecticGeometry.CircleMFSet.simplicialPLAssignment_iso`: its indices and identifications.
* `SymplecticGeometry.CircleMFSet.simplicialPL_faceIdx_cellMapFamilyHomAlong_app`,
  `SymplecticGeometry.CircleMFSet.sigma_mk_cellMapFamilyHomAlong_app_faceOrderIso`: the
  compatibilities of the classes of these maps with the faces of simplices and with the face
  identifications of `τ`.
* `SymplecticGeometry.CircleMFSet.exists_isPLMap_smul_map_simplicialPLAssignment_idx`: the map of
  the index of a simplex in `simplicialPL` is a piecewise-linear shift of the map of the simplex.
* `SymplecticGeometry.CircleMFSet.triangulationCylinderFaceShift_cyl_interval_apply`,
  `SymplecticGeometry.CircleMFSet.smul_map_triangulationCylinderFaceShift_cyl_atOne` and their
  neighbours: the face shifts of the cylinder, case by case.
* `SymplecticGeometry.CircleMFSet.hasCollaredCells_triangulationCylinder_base`: the cells of the
  base of the cylinder are collared when those of `Y.base` are.
* `SymplecticGeometry.CircleMFSet.IsSaturated.exists_triangulationCylinder_retraction`: a
  saturated `Y` retracts the cylinder onto itself.
* `SymplecticGeometry.CircleMFSet.spaceMap_eq_id_of_triangulationCylinderι₀_comp_eq_id`,
  `SymplecticGeometry.CircleMFSet.spaceMap_triangulationCylinderι₁_comp_eq_id`: such a retraction
  and its restriction to the end `1` have the identity as map of spaces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

namespace SymplecticGeometry.CircleMFSet

open CategoryTheory PLCell PLCell.CylinderIdx MFSet MFSet.Triangulation TauCeti.SetLike
open OrderedTriangulation (addCircle isPLMap_const)
open AbstractSimplicialComplex (fintypeCard_face_eq_card_sub_one_add_one)

variable {Y : CircleMFSet.{0}} (τ : Y.base.Triangulation)

/-- For a simplex `σ` of `τ.cell i` and a stratum `t` of the face `σ × {1}` of the cylinder with
`t.val = ρ × {1}`, the face at the image of `t` of the pair of `σ.card - 1` and the class of the
map on `σ`, the image `(MFSet.cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)).app i σ`
of `Y.map i`, is the pair of `ρ.card - 1` and the class of the map on `ρ`. -/
theorem simplicialPL_faceIdx_cellMapFamilyHomAlong_app (hτ : τ.IsOrdered) (i : Y.base.ι)
    (σ : Face (τ.cell i).triangulation.K)
    (t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ) :
    (simplicialPL Y.hasPrincipalOrbitBundle).base.faceIdx
        ⟨⟨σ.val.card - 1⟩, Quotient.mk _
          ((cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)).app i σ (Y.map i))⟩
        ((cylinderFaceAtOneIso σ ≫ (simplicialAssignment hτ).iso i σ).idxIso t) =
      ⟨⟨ρ.val.card - 1⟩, Quotient.mk _
        ((cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)).app i ρ (Y.map i))⟩ := by
  have h := (cast_continuousMap_eq_iff ((simplicialAssignment hτ).faceIdx_idx i σ t ht) _ _).mp
    ((cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)).cast_res_app i σ t ht (Y.map i))
  rw [simplicialPL_faceIdx, plShiftFace_mk]
  refine sigma_mk_plShiftSetoid_eq_of_smul
    (congrArg ULift.down ((simplicialAssignment hτ).faceIdx_idx i σ t ht)) (isPLMap_const _ _ 0)
    fun x => ?_
  rw [AddCircle.toCircle_zero, one_smul, singularFace_apply]
  refine Eq.trans ?_ (h x)
  rw [MFSet.cellMapFamily_res_apply, MFSet.simplicial_faceIso]
  -- Both sides read the face of the standard simplex of dimension `σ.card - 1`, written as the
  -- first component of the index of `simplicialPL` on the left and as
  -- `(simplicialAssignment hτ).idx i σ` on the right (`simplicialAssignment_idx`).
  rfl

/-- For a simplex `ρ` of `τ.cell i` in the face at `s`, the pair of the dimension and the class of
the map on the image `ρ'` of `ρ` under `τ.faceIso i s`, the image of `Y.map (Y.base.faceIdx i s)`
under `MFSet.cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)` at `ρ'`, is the pair for
`ρ` and `Y.map i`: the two maps differ by the face shift of `Y` at `s`, which is piecewise
linear. -/
theorem sigma_mk_cellMapFamilyHomAlong_app_faceOrderIso (hτ : τ.IsOrdered) (i : Y.base.ι)
    (s : (τ.cell i).Idx)
    (ρ : Face (τ.cell i).triangulation.K)
    (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s) :
    (⟨⟨(Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
          (facePreimage ρ.val (atOne_le_interval_iff.mp hc))).val.card - 1⟩,
        Quotient.mk _ ((cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)).app
          (Y.base.faceIdx i s)
          (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
            (facePreimage ρ.val (atOne_le_interval_iff.mp hc))) (Y.map (Y.base.faceIdx i s)))⟩ :
        Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid Y.space n.down)) =
      ⟨⟨ρ.val.card - 1⟩, Quotient.mk _
        ((cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)).app i ρ (Y.map i))⟩ := by
  set ρ' := Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
    (facePreimage ρ.val (atOne_le_interval_iff.mp hc))
  let t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx := ⟨atOne ρ, hc⟩
  have key := (simplicialAssignment hτ).iso_faceOrderIso i s t hc rfl
  set D := cylinderFaceIntervalIso (τ.cell i) s ≫
    Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s) with hD
  set L := D.face t ≫ eqToHom (congrArg (τ.cell (Y.base.faceIdx i s)).cylinder.face
      (τ.cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne i t hc rfl)) ≫
    cylinderFaceAtOneIso ρ' ≫ (simplicialAssignment hτ).iso (Y.base.faceIdx i s) ρ'
  -- The point of the face of `Y.base.cell i` at `s` under a point of the face of the cylinder.
  let π : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).face t →
      (Y.base.cell i).face s := fun z => τ.cylinderFaceIntervalFst i s z.val
  have hπ : ((((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).face
      t).triangulation).IsPLMap
      ((Y.base.cell i).face s).triangulation π :=
    (τ.isPLMap_cylinderFaceIntervalFst i s).comp isPLMap_face_val
  refine sigma_mk_plShiftSetoid_eq_of_smul
    (by rw [Iso.card_faceOrderIso_apply_val, card_coe_facePreimage])
    ((Y.isPLMap_faceShift i s).comp (hπ.comp (Iso.isPLMap (inv L)))) fun x => ?_
  obtain ⟨z, rfl⟩ : ∃ z, L z = x := ⟨inv L x, IsIso.inv_hom_id_apply _ _⟩
  have hz := congrArg (fun f => f z) key
  simp only [ConcreteCategory.comp_apply] at hz
  simp only [Function.comp_apply, IsIso.hom_inv_id_apply]
  simp only [L, ConcreteCategory.comp_apply]
  refine Eq.trans ?_
    (congrArg ((cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)).app i ρ (Y.map i))
      hz).symm
  rw [← ConcreteCategory.comp_apply (cylinderFaceAtOneIso ρ),
    cellMapFamilyHomAlong_app_apply_cylinderFaceAtOneIso_comp,
    eqToHom_face_apply_coe (rfl : t.val = atOne ρ), faceFaceIso_apply_coe]
  rw [← ConcreteCategory.comp_apply (cylinderFaceAtOneIso ρ'),
    cellMapFamilyHomAlong_app_apply_cylinderFaceAtOneIso_comp,
    eqToHom_face_apply_coe
      (τ.cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne i t hc rfl),
    Iso.face_apply_coe, hD, ConcreteCategory.comp_apply, Iso.fst_cylinder_apply]
  rw [faceIso_apply_coe_eq_faceIso_toPLCellFaceIso, ← cylinderFaceIntervalFst_def,
    Y.smul_map_faceIso, cylinderFaceIntervalFst_coe]

/-- The **assignment of the simplices of an ordered triangulation** `τ` of the base of a circle
MF-set `Y` to the base of `CircleMFSet.simplicialPL Y.hasPrincipalOrbitBundle`. A simplex `σ` of
the triangulation of `τ.cell i` goes to the pair of `σ.card - 1` and the class up to
piecewise-linear shifts of the map of `Y` on `σ`: the image of `Y.map i` under the map
`MFSet.cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)` of the families of continuous
maps. Its identification of the standard simplex on the vertices of `σ` is the increasing one,
`PLCell.stdSimplexIsoSimplex`, as in `MFSet.Triangulation.simplicialAssignment`. -/
@[expose, implicit_reducible]
def simplicialPLAssignment (hτ : τ.IsOrdered) :
    τ.SimplexAssignment (simplicialPL Y.hasPrincipalOrbitBundle).base where
  idx i σ := ⟨⟨σ.val.card - 1⟩,
    Quotient.mk _ ((cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)).app i σ (Y.map i))⟩
  iso _ σ := stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)
  faceIdx_idx i σ t _ ht := simplicialPL_faceIdx_cellMapFamilyHomAlong_app τ hτ i σ t ht
  -- The cells and face identifications of the base of `simplicialPL` are those of
  -- `MFSet.simplicial`, so the identifications are compatible as in `simplicialAssignment`.
  faceIso_iso i σ t _ ht := (simplicialAssignment hτ).faceIso_iso i σ t ht
  idx_faceOrderIso i s ρ hc := sigma_mk_cellMapFamilyHomAlong_app_faceOrderIso τ hτ i s ρ hc
  iso_faceOrderIso i s t _ hc ht := (simplicialAssignment hτ).iso_faceOrderIso i s t hc ht

variable (hτ : τ.IsOrdered)

/-- The assignment `CircleMFSet.simplicialPLAssignment τ hτ` sends a simplex `σ` to the pair of
`σ.card - 1` and the class of the map of `Y` on `σ`. -/
@[simp]
theorem simplicialPLAssignment_idx (i : Y.base.ι) (σ : Face (τ.cell i).triangulation.K) :
    (simplicialPLAssignment τ hτ).idx i σ =
      ⟨⟨σ.val.card - 1⟩, Quotient.mk _
        ((cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)).app i σ (Y.map i))⟩ :=
  (rfl)

/-- The assignment `CircleMFSet.simplicialPLAssignment τ hτ` identifies the standard simplex on
the vertices of `σ` with the standard simplex of dimension `σ.card - 1` by the increasing
identification. -/
@[simp]
theorem simplicialPLAssignment_iso (i : Y.base.ι) (σ : Face (τ.cell i).triangulation.K) :
    (simplicialPLAssignment τ hτ).iso i σ =
      stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ) :=
  (rfl)

/-- The map of `CircleMFSet.simplicialPL Y.hasPrincipalOrbitBundle` at the index of a simplex `σ`
of `τ` is a piecewise-linear shift of `Y.map i` on the end `σ × {1}` of the cylinder on
`τ.cell i`: there is a piecewise-linear map `c` from that face to `AddCircle 1` such that, at
each point `x`, the map at the index of `σ`, at the image of `x` under
`PLCell.cylinderFaceAtOneIso σ` and the identification of the assignment, moved by `c x`, is
`Y.map i` at the first coordinate of `x`. -/
theorem exists_isPLMap_smul_map_simplicialPLAssignment_idx (i : Y.base.ι)
    (σ : Face (τ.cell i).triangulation.K) :
    ∃ c : (τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx) → AddCircle (1 : ℝ),
      ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).triangulation.IsPLMap
          addCircle c ∧
        ∀ x, (c x).toCircle • (simplicialPL Y.hasPrincipalOrbitBundle).map
            ((simplicialPLAssignment τ hτ).idx i σ)
            ((cylinderFaceAtOneIso σ ≫ (simplicialPLAssignment τ hτ).iso i σ) x) =
          Y.map i x.val.1 := by
  obtain ⟨p, hp, h⟩ := exists_isPLMap_smul_out_eq
    ((cellMapFamilyHomAlong Y.space (simplicialAssignment hτ)).app i σ (Y.map i))
  refine ⟨fun x => p ((cylinderFaceAtOneIso σ ≫
    stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)) x),
    hp.comp (Iso.isPLMap _), fun x => ?_⟩
  exact (h _).trans (cellMapFamilyHomAlong_app_apply_cylinderFaceAtOneIso_comp _ _ i σ _ x)

/-! ### The circle MF-set of the cylinder -/

open TriangulationCylinderIdx (zero cyl one)

/-- The maps of `CircleMFSet.triangulationCylinder τ hτ` to `Y.space`: `Y.map i` on the copy
`zero i` of `Y`, the map `(n, t) ↦ Y.map i n` on the cylinder `cyl i` on `τ.cell i`
(`MFSet.cylinderLift`), and the map of `simplicialPL Y.hasPrincipalOrbitBundle` on the copy
`one k`. -/
@[expose]
def triangulationCylinderMap :
    (j : (triangulationCylinder (simplicialPLAssignment τ hτ)).ι) →
      C((triangulationCylinder (simplicialPLAssignment τ hτ)).cell j, Y.space)
  | zero i => Y.map i
  | cyl i => cylinderLift Y.space (simplicialPLAssignment τ hτ) i (Y.map i)
  | one k => (simplicialPL Y.hasPrincipalOrbitBundle).map k

/-- On the copy `zero i` of `Y`, the map of the cylinder is `Y.map i`. -/
@[simp]
theorem triangulationCylinderMap_zero (i : Y.base.ι) :
    triangulationCylinderMap τ hτ (zero i) = Y.map i :=
  (rfl)

/-- On the cylinder `cyl i`, the map of the cylinder takes a point to the value of `Y.map i` at
its first coordinate. -/
@[simp]
theorem triangulationCylinderMap_cyl_apply (i : Y.base.ι) (p : (τ.cell i).cylinder) :
    triangulationCylinderMap τ hτ (cyl i) p = Y.map i p.1 :=
  cylinderLift_apply _ _ i _ p

/-- On the copy `one k` of an index of `simplicialPL`, the map of the cylinder is the map of
`simplicialPL` at `k`. -/
@[simp]
theorem triangulationCylinderMap_one (k : (simplicialPL Y.hasPrincipalOrbitBundle).base.ι) :
    triangulationCylinderMap τ hτ (one k) = (simplicialPL Y.hasPrincipalOrbitBundle).map k :=
  (rfl)

/-- The face shifts of `CircleMFSet.triangulationCylinder τ hτ`: those of `Y` on the copies of
`Y`, and at the faces `s × Δ¹` and `s × {0}` of a cylinder, read at the point of the face of
`Y.base.cell i` at `s` below; those of `simplicialPL Y.hasPrincipalOrbitBundle` on its copies;
and at the face `σ × {1}` of the cylinder of `i`, a piecewise-linear shift between `Y.map i` and
the map of the index of `σ` in `simplicialPL`, chosen by
`CircleMFSet.exists_isPLMap_smul_map_simplicialPLAssignment_idx`. -/
@[expose]
def triangulationCylinderFaceShift :
    (j : (triangulationCylinder (simplicialPLAssignment τ hτ)).ι) →
      (s : ((triangulationCylinder (simplicialPLAssignment τ hτ)).cell j).Idx) →
      ((triangulationCylinder (simplicialPLAssignment τ hτ)).cell j).face s →
        AddCircle (1 : ℝ)
  | zero i, s => Y.faceShift i s
  | cyl i, interval s => fun x => Y.faceShift i s (τ.cylinderFaceIntervalFst i s x)
  | cyl i, atZero s => fun x =>
    Y.faceShift i s
      ((τ.plTriangulation i).toPLCellFaceIso s ((τ.cell i).cylinderFaceAtZeroIso s x))
  | cyl i, atOne σ => (exists_isPLMap_smul_map_simplicialPLAssignment_idx τ hτ i σ).choose
  | one k, V => (simplicialPL Y.hasPrincipalOrbitBundle).faceShift k V

/-- On the copy `zero i` of `Y`, the face shifts of the cylinder are those of `Y`. -/
@[simp]
theorem triangulationCylinderFaceShift_zero (i : Y.base.ι) (s : (Y.base.cell i).Idx) :
    triangulationCylinderFaceShift τ hτ (zero i) s = Y.faceShift i s :=
  (rfl)

/-- At the face `s × Δ¹` of the cylinder `cyl i`, the face shift of the cylinder is that of `Y`
at `s`, at the point of the face of `Y.base.cell i` at `s` below. -/
@[simp]
theorem triangulationCylinderFaceShift_cyl_interval_apply (i : Y.base.ι)
    (s : (Y.base.cell i).Idx)
    (x : (τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)) :
    triangulationCylinderFaceShift τ hτ (cyl i) (interval s) x =
      Y.faceShift i s (τ.cylinderFaceIntervalFst i s x) :=
  (rfl)

/-- At the face `s × {0}` of the cylinder `cyl i`, the face shift of the cylinder is that of `Y`
at `s`, at the point of the face of `Y.base.cell i` at `s` below. -/
@[simp]
theorem triangulationCylinderFaceShift_cyl_atZero_apply (i : Y.base.ι)
    (s : (Y.base.cell i).Idx)
    (x : (τ.cell i).cylinder.face (atZero s : (τ.cell i).CylinderIdx)) :
    triangulationCylinderFaceShift τ hτ (cyl i) (atZero s) x =
      Y.faceShift i s
        ((τ.plTriangulation i).toPLCellFaceIso s ((τ.cell i).cylinderFaceAtZeroIso s x)) :=
  (rfl)

/-- At the face `σ × {1}` of the cylinder `cyl i`, the face shift of the cylinder moves the map of
the index of `σ` in `simplicialPL Y.hasPrincipalOrbitBundle` to `Y.map i`: at each point `x`,
the map at the index of `σ`, at the image of `x` under `PLCell.cylinderFaceAtOneIso σ` and the
identification of the assignment, moved by the shift at `x`, is `Y.map i` at the first coordinate
of `x`. -/
theorem smul_map_triangulationCylinderFaceShift_cyl_atOne (i : Y.base.ι)
    (σ : Face (τ.cell i).triangulation.K)
    (x : (τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)) :
    (triangulationCylinderFaceShift τ hτ (cyl i) (atOne σ) x).toCircle •
        (simplicialPL Y.hasPrincipalOrbitBundle).map ((simplicialPLAssignment τ hτ).idx i σ)
          ((cylinderFaceAtOneIso σ ≫ (simplicialPLAssignment τ hτ).iso i σ) x) =
      Y.map i x.val.1 :=
  (exists_isPLMap_smul_map_simplicialPLAssignment_idx τ hτ i σ).choose_spec.2 x

/-- On the copy `one k` of an index of `simplicialPL`, the face shifts of the cylinder are those
of `simplicialPL` at `k`. -/
@[simp]
theorem triangulationCylinderFaceShift_one (k : (simplicialPL Y.hasPrincipalOrbitBundle).base.ι)
    (V : ((simplicialPL Y.hasPrincipalOrbitBundle).base.cell k).Idx) :
    triangulationCylinderFaceShift τ hτ (one k) V =
      (simplicialPL Y.hasPrincipalOrbitBundle).faceShift k V :=
  (rfl)

/-- The face shifts of `CircleMFSet.triangulationCylinder τ hτ` are piecewise linear. -/
theorem isPLMap_triangulationCylinderFaceShift :
    ∀ (j : (triangulationCylinder (simplicialPLAssignment τ hτ)).ι)
      (s : ((triangulationCylinder (simplicialPLAssignment τ hτ)).cell j).Idx),
      (((triangulationCylinder (simplicialPLAssignment τ hτ)).cell j).face
        s).triangulation.IsPLMap addCircle (triangulationCylinderFaceShift τ hτ j s)
  | zero i, s => Y.isPLMap_faceShift i s
  | cyl i, interval s => (Y.isPLMap_faceShift i s).comp (τ.isPLMap_cylinderFaceIntervalFst i s)
  | cyl i, atZero s => (Y.isPLMap_faceShift i s).comp ((Iso.isPLMap _).comp (Iso.isPLMap _))
  | cyl i, atOne σ => (exists_isPLMap_smul_map_simplicialPLAssignment_idx τ hτ i σ).choose_spec.1
  | one k, V => (simplicialPL Y.hasPrincipalOrbitBundle).isPLMap_faceShift k V

/-- The face identifications of `CircleMFSet.triangulationCylinder τ hτ`, followed by its face
shifts, commute with its maps to `Y.space`. -/
theorem smul_triangulationCylinderMap_faceIso :
    ∀ (j : (triangulationCylinder (simplicialPLAssignment τ hτ)).ι)
      (s : ((triangulationCylinder (simplicialPLAssignment τ hτ)).cell j).Idx)
      (x : ((triangulationCylinder (simplicialPLAssignment τ hτ)).cell j).face s),
      (triangulationCylinderFaceShift τ hτ j s x).toCircle •
          triangulationCylinderMap τ hτ ((triangulationCylinder _).faceIdx j s)
            ((triangulationCylinder (simplicialPLAssignment τ hτ)).faceIso j s x) =
        triangulationCylinderMap τ hτ j x.val
  | zero i, s, x => Y.smul_map_faceIso i s x
  | cyl i, interval s, x => by
    -- The face index and face identification of the cylinder at `s × Δ¹` are, by definition,
    -- `cyl (Y.base.faceIdx i s)` and the cylinder of `τ.faceIso i s`; `rw` cannot reach them
    -- through `triangulationCylinder_faceIso_cyl_interval`, since the point depends on them.
    change (Y.faceShift i s (τ.cylinderFaceIntervalFst i s x)).toCircle •
        triangulationCylinderMap τ hτ (cyl (Y.base.faceIdx i s))
          ((cylinderFaceIntervalIso (τ.cell i) s ≫
            Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)) x) =
      triangulationCylinderMap τ hτ (cyl i) x.val
    rw [triangulationCylinderMap_cyl_apply, triangulationCylinderMap_cyl_apply,
      ConcreteCategory.comp_apply, Iso.fst_cylinder_apply,
      faceIso_apply_coe_eq_faceIso_toPLCellFaceIso, ← cylinderFaceIntervalFst_def,
      Y.smul_map_faceIso, cylinderFaceIntervalFst_coe]
  | cyl i, atZero s, x => by
    -- As above, for the face at `s × {0}`, of index `zero (Y.base.faceIdx i s)`.
    change (Y.faceShift i s ((τ.plTriangulation i).toPLCellFaceIso s
          ((τ.cell i).cylinderFaceAtZeroIso s x))).toCircle •
        Y.map (Y.base.faceIdx i s) (((τ.cell i).cylinderFaceAtZeroIso s ≫ τ.faceIso i s ≫
          inv (τ.cellIso (Y.base.faceIdx i s))) x) =
      triangulationCylinderMap τ hτ (cyl i) x.val
    rw [triangulationCylinderMap_cyl_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, PLTriangulation.inv_isoToPLCell_apply,
      faceIso_apply_coe_eq_faceIso_toPLCellFaceIso, Y.smul_map_faceIso,
      PLTriangulation.toPLCellFaceIso_apply_coe, cylinderFaceAtZeroIso_apply_coe]
  | cyl i, atOne σ, x =>
    (smul_map_triangulationCylinderFaceShift_cyl_atOne τ hτ i σ x).trans
      (triangulationCylinderMap_cyl_apply τ hτ i x.val).symm
  | one k, V, x => (simplicialPL Y.hasPrincipalOrbitBundle).smul_map_faceIso k V x


/-- The **cylinder of an ordered triangulation** `τ` of the base of a circle MF-set `Y`, as a circle
MF-set with space `Y.space`. Its base is the cylinder MF-set `MFSet.triangulationCylinder` of the
assignment `CircleMFSet.simplicialPLAssignment τ hτ`: a copy of `Y` at the end `0`, the cylinder
on `τ.cell i` for each index `i`, with the map `(n, t) ↦ Y.map i n`, and a copy of
`simplicialPL Y.hasPrincipalOrbitBundle` at the end `1`. Its face shifts are those of `Y` and of
`simplicialPL` on their copies and at the faces `s × Δ¹` and `s × {0}` of the cylinders, and at
the face `σ × {1}` of a cylinder, a piecewise-linear shift between `Y.map i` on `σ` and the map of
its class in `simplicialPL` (`CircleMFSet.triangulationCylinderFaceShift`). This is the cylinder
of Pardon's proof of [Pardon2016, Lemma 8.7.10]. -/
@[expose, implicit_reducible]
def triangulationCylinder : CircleMFSet.{0} where
  base := MFSet.triangulationCylinder (simplicialPLAssignment τ hτ)
  space := Y.space
  hasPrincipalOrbitBundle := Y.hasPrincipalOrbitBundle
  map := triangulationCylinderMap τ hτ
  faceShift := triangulationCylinderFaceShift τ hτ
  isPLMap_faceShift := isPLMap_triangulationCylinderFaceShift τ hτ
  smul_map_faceIso := smul_triangulationCylinderMap_faceIso τ hτ

/-- The base of `CircleMFSet.triangulationCylinder τ hτ` is the cylinder MF-set of the assignment
`CircleMFSet.simplicialPLAssignment τ hτ`. -/
@[simp]
theorem triangulationCylinder_base :
    (triangulationCylinder τ hτ).base = MFSet.triangulationCylinder (simplicialPLAssignment τ hτ) :=
  (rfl)

/-- The space of `CircleMFSet.triangulationCylinder τ hτ` is that of `Y`. -/
@[simp]
theorem triangulationCylinder_space : (triangulationCylinder τ hτ).space = Y.space :=
  (rfl)

/-- The maps of `CircleMFSet.triangulationCylinder τ hτ` are
`CircleMFSet.triangulationCylinderMap τ hτ`. -/
@[simp]
theorem triangulationCylinder_map :
    (triangulationCylinder τ hτ).map = triangulationCylinderMap τ hτ :=
  (rfl)

/-- The face shifts of `CircleMFSet.triangulationCylinder τ hτ` are
`CircleMFSet.triangulationCylinderFaceShift τ hτ`. -/
@[simp]
theorem triangulationCylinder_faceShift :
    (triangulationCylinder τ hτ).faceShift = triangulationCylinderFaceShift τ hτ :=
  (rfl)

/-- If the cells of the base of `Y` are collared, so are those of the base of
`CircleMFSet.triangulationCylinder τ hτ`, since the cells of `simplicialPL` are collared. -/
theorem hasCollaredCells_triangulationCylinder_base (hY : Y.base.HasCollaredCells) :
    (triangulationCylinder τ hτ).base.HasCollaredCells :=
  MFSet.hasCollaredCells_triangulationCylinder _ hY (hasCollaredCells_simplicialPL_base _)

/-- The inclusion of `Y` into `CircleMFSet.triangulationCylinder τ hτ` at the end `0`: the
identity of `Y.space`, the inclusion `MFSet.triangulationCylinderι₀` of bases, and shift `0`. -/
@[expose]
def triangulationCylinderι₀ : Y ⟶ triangulationCylinder τ hτ :=
  Hom.ofBase (ContinuousMap.id _) (fun _ _ => rfl)
    (MFSet.triangulationCylinderι₀ (simplicialPLAssignment τ hτ)) fun i n =>
      -- The isomorphism of cells at `i` is the identity of `Y.base.cell i`
      -- (`MFSet.triangulationCylinderι₀_iso`), and the map at `zero i` is `Y.map i`.
      congrArg (Y.map i) (CategoryTheory.id_apply n)

/-- The inclusion of `simplicialPL Y.hasPrincipalOrbitBundle` into
`CircleMFSet.triangulationCylinder τ hτ` at the end `1`: the identity of `Y.space`, the inclusion
`MFSet.triangulationCylinderι₁` of bases, and shift `0`. -/
@[expose]
def triangulationCylinderι₁ : simplicialPL Y.hasPrincipalOrbitBundle ⟶ triangulationCylinder τ hτ :=
  Hom.ofBase (ContinuousMap.id _) (fun _ _ => rfl)
    (MFSet.triangulationCylinderι₁ (simplicialPLAssignment τ hτ)) fun k n =>
      -- The isomorphism of cells at `k` is the identity of the cell of `k`
      -- (`MFSet.triangulationCylinderι₁_iso`), and the map at `one k` is that of `simplicialPL`.
      congrArg ((simplicialPL Y.hasPrincipalOrbitBundle).map k) (CategoryTheory.id_apply n)

/-- The map of spaces of the inclusion at the end `0` is the identity of `Y.space`. -/
@[simp]
theorem triangulationCylinderι₀_spaceMap :
    Hom.spaceMap (triangulationCylinderι₀ τ hτ) = ContinuousMap.id _ :=
  (rfl)

/-- The morphism of bases of the inclusion at the end `0` is `MFSet.triangulationCylinderι₀`. -/
@[simp]
theorem triangulationCylinderι₀_base :
    Hom.base (triangulationCylinderι₀ τ hτ) =
      MFSet.triangulationCylinderι₀ (simplicialPLAssignment τ hτ) :=
  (rfl)

/-- The shifts of the inclusion at the end `0` vanish. -/
@[simp]
theorem triangulationCylinderι₀_shift_apply (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (triangulationCylinderι₀ τ hτ) i n = 0 :=
  (rfl)

/-- The map of spaces of the inclusion at the end `1` is the identity of `Y.space`. -/
@[simp]
theorem triangulationCylinderι₁_spaceMap :
    Hom.spaceMap (triangulationCylinderι₁ τ hτ) = ContinuousMap.id _ :=
  (rfl)

/-- The morphism of bases of the inclusion at the end `1` is `MFSet.triangulationCylinderι₁`. -/
@[simp]
theorem triangulationCylinderι₁_base :
    Hom.base (triangulationCylinderι₁ τ hτ) =
      MFSet.triangulationCylinderι₁ (simplicialPLAssignment τ hτ) :=
  (rfl)

/-- The shifts of the inclusion at the end `1` vanish. -/
@[simp]
theorem triangulationCylinderι₁_shift_apply (k : (simplicialPL Y.hasPrincipalOrbitBundle).base.ι)
    (n : (simplicialPL Y.hasPrincipalOrbitBundle).base.cell k) :
    Hom.shift (triangulationCylinderι₁ τ hτ) k n = 0 :=
  (rfl)

/-- The isomorphism of total cells at `i` of the inclusion at the end `0` is the identity on
points: its isomorphism of bases is the identity and its shift is `0`. -/
-- The equation is at the type of `q`: at the total cell of the image of `i`, which is that type
-- only by unfolding, `simp` would rewrite the left side but not close `a = a`.
@[simp]
theorem totalIso_cellHom_triangulationCylinderι₀_apply (i : Y.base.ι)
    (q : (Y.circleCell i).total) :
    @Eq (Y.circleCell i).total
      (CircleCell.Hom.totalIso (Hom.cellHom (triangulationCylinderι₀ τ hτ) i) q) q := by
  rw [Hom.totalIso_cellHom_apply, triangulationCylinderι₀_shift_apply, zero_add]
  exact Prod.ext (CategoryTheory.id_apply q.1) rfl

/-- The isomorphism of total cells at `i` of the inverse of the cell morphism of the inclusion
at the end `0` is the identity on points. -/
@[simp]
theorem totalIso_inv_cellHom_triangulationCylinderι₀_apply (i : Y.base.ι)
    (q : (Y.circleCell i).total) :
    CircleCell.Hom.totalIso (inv (Hom.cellHom (triangulationCylinderι₀ τ hτ) i)) q = q := by
  rw [← CircleCell.Hom.inv_totalIso]
  have h := IsIso.hom_inv_id_apply
    (CircleCell.Hom.totalIso (Hom.cellHom (triangulationCylinderι₀ τ hτ) i)) q
  rwa [totalIso_cellHom_triangulationCylinderι₀_apply] at h

/-- The isomorphism of total cells at `k` of the inclusion at the end `1` is the identity on
points: its isomorphism of bases is the identity and its shift is `0`. -/
-- The equation is at the type of `q`, as in `totalIso_cellHom_triangulationCylinderι₀_apply`.
@[simp]
theorem totalIso_cellHom_triangulationCylinderι₁_apply
    (k : (simplicialPL Y.hasPrincipalOrbitBundle).base.ι)
    (q : ((simplicialPL Y.hasPrincipalOrbitBundle).circleCell k).total) :
    @Eq ((simplicialPL Y.hasPrincipalOrbitBundle).circleCell k).total
      (CircleCell.Hom.totalIso (Hom.cellHom (triangulationCylinderι₁ τ hτ) k) q) q := by
  rw [Hom.totalIso_cellHom_apply, triangulationCylinderι₁_shift_apply, zero_add]
  exact Prod.ext (CategoryTheory.id_apply q.1) rfl

/-- The isomorphism of total cells at `k` of the inverse of the cell morphism of the inclusion
at the end `1` is the identity on points. -/
@[simp]
theorem totalIso_inv_cellHom_triangulationCylinderι₁_apply
    (k : (simplicialPL Y.hasPrincipalOrbitBundle).base.ι)
    (q : ((simplicialPL Y.hasPrincipalOrbitBundle).circleCell k).total) :
    CircleCell.Hom.totalIso (inv (Hom.cellHom (triangulationCylinderι₁ τ hτ) k)) q = q := by
  rw [← CircleCell.Hom.inv_totalIso]
  have h := IsIso.hom_inv_id_apply
    (CircleCell.Hom.totalIso (Hom.cellHom (triangulationCylinderι₁ τ hτ) k)) q
  rwa [totalIso_cellHom_triangulationCylinderι₁_apply] at h

/-! ### The retraction onto `Y` -/

/-- A morphism `h` out of `CircleMFSet.triangulationCylinder τ hτ` that restricts to the identity
of `Y` at the end `0` has the identity of `Y.space` as map of spaces, since the inclusion
`CircleMFSet.triangulationCylinderι₀` has. -/
theorem spaceMap_eq_id_of_triangulationCylinderι₀_comp_eq_id
    {h : triangulationCylinder τ hτ ⟶ Y} (hh : triangulationCylinderι₀ τ hτ ≫ h = 𝟙 Y) :
    Hom.spaceMap h = ContinuousMap.id Y.space := by
  simpa using congrArg Hom.spaceMap hh

/-- The restriction `triangulationCylinderι₁ τ hτ ≫ h` to the end `1`, a morphism
`simplicialPL Y.hasPrincipalOrbitBundle ⟶ Y`, of a morphism `h` that restricts to the identity
of `Y` at the end `0` has the identity of `Y.space` as map of spaces. -/
theorem spaceMap_triangulationCylinderι₁_comp_eq_id
    {h : triangulationCylinder τ hτ ⟶ Y} (hh : triangulationCylinderι₀ τ hτ ≫ h = 𝟙 Y) :
    Hom.spaceMap (triangulationCylinderι₁ τ hτ ≫ h) = ContinuousMap.id Y.space := by
  simpa using spaceMap_eq_id_of_triangulationCylinderι₀_comp_eq_id τ hτ hh

/-- **A saturated circle MF-set retracts the cylinder of an ordered triangulation onto itself.**
If `Y` is saturated, there is `h : CircleMFSet.triangulationCylinder τ hτ ⟶ Y` with
`triangulationCylinderι₀ τ hτ ≫ h = 𝟙 Y` and the identity of `Y.space` as map of spaces: the
extension of `𝟙 Y` along the inclusion of the end `0`, which is injective on indices, given by
`CircleMFSet.IsSaturated.exists_comp_eq_of_injective`. Its restriction to the end `1` is a
morphism `simplicialPL Y.hasPrincipalOrbitBundle ⟶ Y` with the identity as map of spaces
(`CircleMFSet.spaceMap_triangulationCylinderι₁_comp_eq_id`). This is the circle form of
`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_retraction`, without its
condition at the end `1`, and gives the retraction of the cylinder of Pardon's proof of
[Pardon2016, Lemma 8.7.10], here for the saturation `SymplecticGeometry.CircleMFSet.IsSaturated`
of this library, which is not Pardon's. -/
theorem IsSaturated.exists_triangulationCylinder_retraction (hY : Y.IsSaturated) :
    ∃ h : triangulationCylinder τ hτ ⟶ Y,
      triangulationCylinderι₀ τ hτ ≫ h = 𝟙 Y ∧ Hom.spaceMap h = ContinuousMap.id Y.space :=
  hY.exists_comp_eq_of_injective
    (hasCollaredCells_triangulationCylinder_base τ hτ hY.hasCollaredCells)
    (triangulationCylinderι₀ τ hτ) (MFSet.triangulationCylinderι₀_map_injective _) (𝟙 Y)
    (ContinuousMap.id Y.space) (fun _ _ => rfl) (ContinuousMap.comp_id _)

end SymplecticGeometry.CircleMFSet

end
