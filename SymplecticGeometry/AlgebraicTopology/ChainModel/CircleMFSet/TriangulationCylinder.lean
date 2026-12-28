/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.PL
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Family

/-!
# The simplices of a triangulation of a circle MF-set, up to piecewise-linear shifts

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

## Main definitions

* `SymplecticGeometry.CircleMFSet.simplicialPLAssignment`: the assignment of the simplices of an
  ordered triangulation of the base of `Y` to the base of `simplicialPL Y.hasPrincipalOrbitBundle`.

## Main results

* `SymplecticGeometry.CircleMFSet.simplicialPLAssignment_idx`,
  `SymplecticGeometry.CircleMFSet.simplicialPLAssignment_iso`: its indices and identifications.
* `SymplecticGeometry.CircleMFSet.simplicialPL_faceIdx_cellMapFamilyHomAlong_app`,
  `SymplecticGeometry.CircleMFSet.sigma_mk_cellMapFamilyHomAlong_app_faceOrderIso`: the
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
  have e : (τ.faceIso i s (cylinderFaceIntervalIso (τ.cell i) s z.val).1 :
      Y.base.cell (Y.base.faceIdx i s)) = Y.base.faceIso i s (π z) :=
    (τ.faceIso_apply_coe i s _).trans
      (congrArg _ (Subtype.ext (PLTriangulation.toPLCellFaceIso_apply_coe _ _ _).symm))
  rw [e, Y.smul_map_faceIso, PLTriangulation.toPLCellFaceIso_apply_coe,
    cylinderFaceIntervalIso_apply_fst_coe]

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

end SymplecticGeometry.CircleMFSet

end
