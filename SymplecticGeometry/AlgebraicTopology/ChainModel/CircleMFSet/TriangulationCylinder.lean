/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.PL
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.TriangulationCylinder

/-!
# The simplices of a triangulation of a circle MF-set, up to piecewise-linear shifts

Let `Y` be a circle MF-set and `τ` a triangulation of its MF-set of bases. For an index `i` and a
simplex `σ` of the triangulation of the cell `τ.cell i`, the map `Y.map i`, read on the standard
simplex of dimension `σ.card - 1` through the increasing identification
`PLCell.stdSimplexIsoSimplex` of the simplex `σ × {1}` at the end `1` of the cylinder on
`τ.cell i` (`SymplecticGeometry.CircleMFSet.triangulationSimplexMap`), is a continuous map from
the standard simplex to `Y.space`. For `τ` ordered, sending `σ` to its class up to
piecewise-linear shifts gives an assignment of the simplices of `τ` to the MF-set of bases of the
circle MF-set `SymplecticGeometry.CircleMFSet.simplicialPL Y.hasPrincipalOrbitBundle`
(`SymplecticGeometry.CircleMFSet.simplicialPLAssignment`). Its identifications of cells are
those of the assignment by dimension
`SymplecticGeometry.MFSet.Triangulation.simplicialAssignment`, since the cells and face
identifications of the base of `simplicialPL` are those of the standard simplicial MF-set, and
its compatibilities of identifications are those of `simplicialAssignment`.

Its compatibilities of indices are proved on points, from the compatibilities of
identifications. The face of the class of a simplex `σ` at a face `ρ` of `σ` is the class of
`ρ`, since the two maps agree. Across a face `s` of `Y.base.cell i`, the map of a simplex `ρ` in
that face and the map of its image under `τ.faceIso i s` differ by the face shift of `Y` at `s`
(`SymplecticGeometry.CircleMFSet.smul_map_faceIso`), which is piecewise linear: the two maps are
not equal, but they have the same class. This is why the end `1` of the cylinder of a
triangulation of a circle MF-set is `simplicialPL` and not the circle MF-set of lifted simplices
themselves; the cylinder is that of Pardon's proof of [Pardon2016, Lemma 8.7.10].

## Main definitions

* `SymplecticGeometry.CircleMFSet.triangulationSimplexMap`: the map of a circle MF-set on a
  simplex of a triangulation of its base, read on the standard simplex.
* `SymplecticGeometry.CircleMFSet.simplicialPLAssignment`: the assignment of the simplices of an
  ordered triangulation of the base of `Y` to the base of `simplicialPL Y.hasPrincipalOrbitBundle`.

## Main results

* `SymplecticGeometry.CircleMFSet.triangulationSimplexMap_apply`: the map at the image of a point
  of the end `σ × {1}` of the cylinder.
* `SymplecticGeometry.CircleMFSet.simplicialPLAssignment_idx`,
  `SymplecticGeometry.CircleMFSet.simplicialPLAssignment_iso`: its indices and identifications.
* `SymplecticGeometry.CircleMFSet.simplicialPL_faceIdx_triangulationSimplexMap`,
  `SymplecticGeometry.CircleMFSet.sigma_mk_triangulationSimplexMap_faceOrderIso`: the
  compatibilities of the classes of these maps with the faces of simplices and with the face
  identifications of `τ`.
* `SymplecticGeometry.CircleMFSet.exists_isPLMap_smul_map_simplicialPLAssignment_idx`: the map of
  the index of a simplex in `simplicialPL` is a piecewise-linear shift of the map of the simplex.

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

/-- The **map of a circle MF-set `Y` on a simplex `σ` of a triangulation `τ` of its base**, read
on the standard simplex of dimension `σ.card - 1`: the map `Y.map i`, read on the triangulated
cell `τ.cell i`, at the first coordinate of the point of the end `σ × {1}` of the cylinder on
`τ.cell i` that `PLCell.cylinderFaceAtOneIso σ`, followed by the increasing identification
`PLCell.stdSimplexIsoSimplex`, sends to the given point. -/
def triangulationSimplexMap (i : Y.base.ι) (σ : Face (τ.cell i).triangulation.K) :
    C(simplex.{0} (σ.val.card - 1), Y.space) :=
  (τ.cellMap i (Y.map i)).comp
    ⟨fun y => (inv (cylinderFaceAtOneIso σ ≫
      stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)) y).val.1,
      continuous_fst.comp (continuous_subtypeVal.comp
        (map_continuous (ConcreteCategory.hom (inv (cylinderFaceAtOneIso σ ≫
          stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ))))))⟩

/-- The map of `Y` on a simplex `σ` of `τ` takes, at the image of a point `x` of the end
`σ × {1}` of the cylinder on `τ.cell i`, the value of `Y.map i` at the first coordinate of
`x`. -/
theorem triangulationSimplexMap_apply (i : Y.base.ι) (σ : Face (τ.cell i).triangulation.K)
    (x : (τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)) :
    triangulationSimplexMap τ i σ ((cylinderFaceAtOneIso σ ≫
        stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)) x) =
      Y.map i x.val.1 := by
  refine (cellMap_apply τ i (Y.map i) _).trans ?_
  exact congrArg (fun p => Y.map i p.val.1) (IsIso.hom_inv_id_apply (cylinderFaceAtOneIso σ ≫
    stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)) x)

/-- The face of the class of the map on a simplex `σ` at the image of a stratum `ρ × {1}` is the
class of the map on `ρ`: the two maps agree, read through `PLCell.simplexFaceIso`. -/
theorem simplicialPL_faceIdx_triangulationSimplexMap (i : Y.base.ι)
    (σ : Face (τ.cell i).triangulation.K)
    (t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ) :
    (simplicialPL Y.hasPrincipalOrbitBundle).base.faceIdx
        ⟨⟨σ.val.card - 1⟩, Quotient.mk _ (triangulationSimplexMap τ i σ)⟩
        ((cylinderFaceAtOneIso σ ≫
          stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)).idxIso t) =
      ⟨⟨ρ.val.card - 1⟩, Quotient.mk _ (triangulationSimplexMap τ i ρ)⟩ := by
  set F := cylinderFaceAtOneIso σ ≫
    stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)
  have key := cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_face_comp_simplexFaceIso
    (fintypeCard_face_eq_card_sub_one_add_one σ) t ht (fintypeCard_face_eq_card_sub_one_add_one ρ)
  rw [simplicialPL_faceIdx, plShiftFace_mk]
  refine sigma_mk_plShiftSetoid_eq_of_smul
    (congrArg (· - 1) (card_coe_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_idxIso_apply
      (fintypeCard_face_eq_card_sub_one_add_one σ) ht)) (isPLMap_const _ _ 0) fun x => ?_
  obtain ⟨z, rfl⟩ : ∃ z, (F.face t ≫ simplexFaceIso _ (F.idxIso t)) z = x :=
    ⟨inv (F.face t ≫ simplexFaceIso _ (F.idxIso t)) x, IsIso.inv_hom_id_apply _ _⟩
  have hz := congrArg (fun f => f z) key
  simp only [ConcreteCategory.comp_apply] at hz
  rw [AddCircle.toCircle_zero, one_smul, ConcreteCategory.comp_apply]
  refine Eq.trans ?_ (congrArg (triangulationSimplexMap τ i ρ) hz).symm
  rw [← ConcreteCategory.comp_apply (cylinderFaceAtOneIso ρ), triangulationSimplexMap_apply,
    singularFace_apply, IsIso.hom_inv_id_apply, Iso.face_apply_coe, triangulationSimplexMap_apply,
    eqToHom_face_apply_coe, faceFaceIso_apply_coe]
  exact ht

/-- Across a face `s` of `Y.base.cell i`, the class of the map on a simplex `ρ` in that face is
the class of the map on its image under `τ.faceIso i s`: the two maps differ by the face shift of
`Y` at `s`, which is piecewise linear. -/
theorem sigma_mk_triangulationSimplexMap_faceOrderIso (hτ : τ.IsOrdered) (i : Y.base.ι)
    (s : (τ.cell i).Idx)
    (ρ : Face (τ.cell i).triangulation.K)
    (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s) :
    (⟨⟨(Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
          (facePreimage ρ.val (atOne_le_interval_iff.mp hc))).val.card - 1⟩,
        Quotient.mk _ (triangulationSimplexMap τ (Y.base.faceIdx i s)
          (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
            (facePreimage ρ.val (atOne_le_interval_iff.mp hc))))⟩ :
        Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid Y.space n.down)) =
      ⟨⟨ρ.val.card - 1⟩, Quotient.mk _ (triangulationSimplexMap τ i ρ)⟩ := by
  set ρ' := Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
    (facePreimage ρ.val (atOne_le_interval_iff.mp hc))
  let t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx := ⟨atOne ρ, hc⟩
  have key := (simplicialAssignment hτ).iso_faceOrderIso i s t hc rfl
  set D := cylinderFaceIntervalIso (τ.cell i) s ≫
    Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s) with hD
  set L := D.face t ≫ eqToHom (congrArg (τ.cell (Y.base.faceIdx i s)).cylinder.face
      (τ.cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne i t hc rfl)) ≫
    cylinderFaceAtOneIso ρ' ≫ stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one ρ')
  -- The point of the face of `Y.base.cell i` at `s` under a point of the face of the cylinder.
  let π : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).face t →
      (Y.base.cell i).face s := fun z =>
    (τ.plTriangulation i).toPLCellFaceIso s (cylinderFaceIntervalIso (τ.cell i) s z.val).1
  have hπ : ((((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).face
      t).triangulation).IsPLMap
      ((Y.base.cell i).face s).triangulation π :=
    (Iso.isPLMap _).comp ((isPLMap_cylinder_fst _).comp ((Iso.isPLMap _).comp isPLMap_face_val))
  refine sigma_mk_plShiftSetoid_eq_of_smul
    (by rw [Iso.card_faceOrderIso_apply_val, card_coe_facePreimage])
    ((Y.isPLMap_faceShift i s).comp (hπ.comp (Iso.isPLMap (inv L)))) fun x => ?_
  obtain ⟨z, rfl⟩ : ∃ z, L z = x := ⟨inv L x, IsIso.inv_hom_id_apply _ _⟩
  have hz := congrArg (fun f => f z) key
  simp only [simplicialAssignment_iso, ConcreteCategory.comp_apply] at hz
  simp only [Function.comp_apply, IsIso.hom_inv_id_apply]
  simp only [L, ConcreteCategory.comp_apply]
  refine Eq.trans ?_ (congrArg (triangulationSimplexMap τ i ρ) hz).symm
  rw [← ConcreteCategory.comp_apply (cylinderFaceAtOneIso ρ), triangulationSimplexMap_apply,
    eqToHom_face_apply_coe (rfl : t.val = atOne ρ), faceFaceIso_apply_coe]
  rw [← ConcreteCategory.comp_apply (cylinderFaceAtOneIso ρ'), triangulationSimplexMap_apply,
    eqToHom_face_apply_coe
      (τ.cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne i t hc rfl),
    Iso.face_apply_coe, hD, ConcreteCategory.comp_apply, Iso.fst_cylinder_apply]
  have e : (τ.faceIso i s (cylinderFaceIntervalIso (τ.cell i) s z.val).1 :
      Y.base.cell (Y.base.faceIdx i s)) = Y.base.faceIso i s (π z) :=
    (τ.faceIso_apply_coe i s _).trans
      (congrArg _ (Subtype.ext (PLTriangulation.toPLCellFaceIso_apply_coe _ _ _).symm))
  rw [e, Y.smul_map_faceIso, PLTriangulation.toPLCellFaceIso_apply_coe,
    cylinderFaceIntervalIso_apply_fst_coe]

/-- The **assignment of the simplices of an ordered triangulation** `τ` of the base of a circle
MF-set `Y` to the base of `CircleMFSet.simplicialPL Y.hasPrincipalOrbitBundle`: a simplex `σ` of
the triangulation of `τ.cell i` goes to the pair of `σ.card - 1` and the class up to
piecewise-linear shifts of the map `CircleMFSet.triangulationSimplexMap τ i σ` of `Y` on `σ`,
through the increasing identification `PLCell.stdSimplexIsoSimplex` of the standard simplex on
the vertices of `σ`, as in `MFSet.Triangulation.simplicialAssignment`. -/
@[expose, implicit_reducible]
def simplicialPLAssignment (hτ : τ.IsOrdered) :
    τ.SimplexAssignment (simplicialPL Y.hasPrincipalOrbitBundle).base where
  idx i σ := ⟨⟨σ.val.card - 1⟩, Quotient.mk _ (triangulationSimplexMap τ i σ)⟩
  iso _ σ := stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)
  faceIdx_idx i σ t _ ht := simplicialPL_faceIdx_triangulationSimplexMap τ i σ t ht
  -- The cells and face identifications of the base of `simplicialPL` are those of
  -- `MFSet.simplicial`, so the identifications are compatible as in `simplicialAssignment`.
  faceIso_iso i σ t _ ht := (simplicialAssignment hτ).faceIso_iso i σ t ht
  idx_faceOrderIso i s ρ hc := sigma_mk_triangulationSimplexMap_faceOrderIso τ hτ i s ρ hc
  iso_faceOrderIso i s t _ hc ht := (simplicialAssignment hτ).iso_faceOrderIso i s t hc ht

variable (hτ : τ.IsOrdered)

/-- The assignment `CircleMFSet.simplicialPLAssignment τ hτ` sends a simplex `σ` to the pair of
`σ.card - 1` and the class of the map of `Y` on `σ`. -/
@[simp]
theorem simplicialPLAssignment_idx (i : Y.base.ι) (σ : Face (τ.cell i).triangulation.K) :
    (simplicialPLAssignment τ hτ).idx i σ =
      ⟨⟨σ.val.card - 1⟩, Quotient.mk _ (triangulationSimplexMap τ i σ)⟩ :=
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
  obtain ⟨p, hp, h⟩ := exists_isPLMap_smul_out_eq (triangulationSimplexMap τ i σ)
  refine ⟨fun x => p ((cylinderFaceAtOneIso σ ≫
    stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)) x),
    hp.comp (Iso.isPLMap _), fun x => ?_⟩
  exact (h _).trans (triangulationSimplexMap_apply τ i σ x)

end SymplecticGeometry.CircleMFSet

end
