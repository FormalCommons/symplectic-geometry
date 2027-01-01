/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtOne.Simplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Triangulation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Sigma
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.StdSimplexFace
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Extension

/-!
# The cylinder MF-set of a triangulation

For an MF-set `Y`, a triangulation `τ : Y.Triangulation` and an MF-set `S`, an assignment of the
simplices of `τ` to `S` (`SymplecticGeometry.MFSet.Triangulation.SimplexAssignment`) gives, for
each index `i` of `Y` and each simplex `σ` of the triangulation of `τ.cell i`, an index
`a.idx i σ` of `S` and an identification `a.iso i σ` of the standard simplex on the vertices of
`σ` with its cell, compatible with the faces of simplices and with the face identifications of
`τ`. This file defines the MF-set `SymplecticGeometry.MFSet.triangulationCylinder a`. It has three
kinds of indices (`SymplecticGeometry.MFSet.TriangulationCylinderIdx`): a copy `zero i` of each
index of `Y`, with the cell `Y.cell i`, at the end `0`; the cylinder `cyl i` on the triangulated
cell `τ.cell i`, which is isomorphic to `Y.cell i` through `τ.cellIso i`; and a copy `one k` of
each index of `S`, with the cell `S.cell k`, at the end `1`. The faces are as follows.

* On the copies of `Y` and of `S`, the faces are those of `Y` and of `S`.
* On the cylinder of `i`, the face at `s × {0}` is the copy of `Y.faceIdx i s`, through
  `PLCell.cylinderFaceAtZeroIso s`, the face identification `τ.faceIso i s` of the triangulated
  cells and the inverse of `τ.cellIso`; the face at `s × Δ¹` is the cylinder of `Y.faceIdx i s`,
  through `PLCell.cylinderFaceIntervalIso` and the cylinder (`PLCell.Iso.cylinder`) of
  `τ.faceIso i s`, realized by `τ.vertexEquiv i s`; and the face at `σ × {1}` is the copy of
  `a.idx i σ`, through `PLCell.cylinderFaceAtOneIso σ` and `a.iso i σ`.

The axioms of an MF-set follow from those of `Y` and of `S` and from the compatibilities of `a`.
On the cylinders, the faces at `s × Δ¹` use the face axioms of the cylinders of the face
identifications of `τ`
(`SymplecticGeometry.MFSet.Triangulation.cylinder_face_comp_cylinder_faceIso`,
`SymplecticGeometry.MFSet.Triangulation.cylinderFaceIntervalIso_top_comp_cylinder_faceIso`),
together with the compatibilities of the identifications of the faces of a cylinder with faces of
faces (`SymplecticGeometry.PLCell.faceFaceIso_comp_cylinderFaceIntervalIso`,
`SymplecticGeometry.PLCell.Iso.cylinder_face_interval_comp_cylinderFaceIntervalIso`). The two
cases that end at the copy of `Y`, at strata `w × {0}`, are compared on points, through the face
axiom of `Y` in the form `SymplecticGeometry.MFSet.faceIso_faceIso_apply_of_eq`.

The cylinder between `Y` and the standard simplices is the case of the standard simplicial MF-set
`SymplecticGeometry.MFSet.simplicial`, for `τ` ordered, with the assignment by dimension
`SymplecticGeometry.MFSet.Triangulation.simplicialAssignment`: a simplex `σ` goes to the standard
simplex of dimension `σ.card - 1`, through the increasing identification
`PLCell.stdSimplexIsoSimplex`. Its compatibility with the faces of `τ` uses the statements of
`SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtOne.Simplex`: at a stratum
`ρ × {1}` of the face at `s × Δ¹`, the cylinder of `τ.faceIso i s` maps the vertices of `ρ` by
`τ.vertexEquiv i s`, and the standard simplices at the two sides agree because this equivalence is
increasing on `ρ`: this is where the hypothesis that `τ` is ordered is used. The case of
`SymplecticGeometry.MFSet.simplicial` with its standard triangulation
(`SymplecticGeometry.MFSet.simplicialTriangulation`), whose cells are the standard simplices and
their cylinders, is read through the standard simplices in
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.SimplicialCylinder`. Such cylinders
between an MF-set and the standard simplices appear in Pardon's proof of
[Pardon2016, Lemma 8.7.7].

The two ends, `SymplecticGeometry.MFSet.triangulationCylinderι₀ : Y ⟶ _` and
`SymplecticGeometry.MFSet.triangulationCylinderι₁ : S ⟶ _`, are the identity on cells. They are
injective on indices with disjoint images, so the morphism `SymplecticGeometry.MFSet.sigmaDesc`
from the coproduct of `Y` and `S` that they give is injective on indices.

When the cells of `Y` and of `S` are collared, so are those of `triangulationCylinder a`
(`SymplecticGeometry.MFSet.hasCollaredCells_triangulationCylinder`): `τ.cellIso i` carries a
collar of `Y.cell i` to `τ.cell i`, and the cylinder of a collared cell is collared
(`SymplecticGeometry.PLCell.IsCollared.cylinder`). So if `Z` is saturated, the extension property
`SymplecticGeometry.MFSet.IsSaturated.exists_comp_eq_of_injective`, applied along the morphism from
the coproduct of the two ends, extends the morphism from that coproduct to `Z` given by any
`f : Y ⟶ Z` and `g : S ⟶ Z`. This gives a morphism `triangulationCylinder a ⟶ Z` that is `f` at
the end `0` and `g` at the end `1`
(`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_hom`). For `Y` saturated and
`f := 𝟙 Y` it is a retraction onto `Y`
(`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_retraction`); for the cylinder
of `SymplecticGeometry.MFSet.simplicialTriangulation` it joins two morphisms from
`MFSet.simplicial`
(`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_simplicialTriangulation_hom`).
These are the cylinders of Pardon's proof of [Pardon2016, Lemma 8.7.7], built there by induction
on dimension.

## Main definitions

* `SymplecticGeometry.MFSet.Triangulation.SimplexAssignment`: an assignment of the simplices of a
  triangulation to an MF-set, compatible with faces.
* `SymplecticGeometry.MFSet.Triangulation.simplicialAssignment`: the assignment by dimension of
  the simplices of an ordered triangulation to the standard simplicial MF-set.
* `SymplecticGeometry.MFSet.TriangulationCylinderIdx`: the indices.
* `SymplecticGeometry.MFSet.triangulationCylinder`: the cylinder MF-set of a triangulation with an
  assignment of its simplices.
* `SymplecticGeometry.MFSet.triangulationCylinderι₀`,
  `SymplecticGeometry.MFSet.triangulationCylinderι₁`: the inclusions of the two ends.
* `SymplecticGeometry.MFSet.triangulationCylinderEnds`,
  `SymplecticGeometry.MFSet.triangulationCylinderEndsι`: the two ends as a family indexed by
  `ULift Bool`, and the family of the two inclusions.

## Main results

* `SymplecticGeometry.MFSet.triangulationCylinder_cell_zero`, …,
  `SymplecticGeometry.MFSet.triangulationCylinder_faceIso_one`: the cells, face indices and face
  identifications of each kind of index.
* `SymplecticGeometry.MFSet.triangulationCylinderι₀_map_injective`,
  `SymplecticGeometry.MFSet.triangulationCylinderι₁_map_injective`,
  `SymplecticGeometry.MFSet.triangulationCylinderι₀_map_ne_triangulationCylinderι₁_map`: the two
  inclusions are injective on indices, with disjoint images.
* `SymplecticGeometry.MFSet.sigmaDesc_triangulationCylinderEndsι_injective`: the morphism from the
  coproduct of the two ends given by the two inclusions is injective on indices.
* `SymplecticGeometry.MFSet.hasCollaredCells_triangulationCylinder`: if `Y` and `S` have collared
  cells, so does the cylinder MF-set.
* `SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_hom`: for `Y` and `S` with
  collared cells, `Z` saturated, `f : Y ⟶ Z` and `g : S ⟶ Z`, a morphism
  `triangulationCylinder a ⟶ Z` that is `f` at the end `0` and `g` at the end `1`.
* `SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_retraction`: for `Y`
  saturated, `S` with collared cells and `f : S ⟶ Y`, a morphism `triangulationCylinder a ⟶ Y`
  that is `𝟙 Y` at the end `0` and `f` at the end `1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

universe u

open AbstractSimplicialComplex (fintypeCard_face_eq_card_sub_one_add_one)

namespace MFSet

open PLCell PLCell.CylinderIdx

variable {Y S : MFSet.{u}}

namespace Triangulation

variable (τ : Y.Triangulation)

/-- An **assignment of the simplices of a triangulation** `τ` of `Y` to an MF-set `S`: for each
index `i` of `Y` and each simplex `σ` of the triangulation of `τ.cell i`, an index `idx i σ` of
`S` and an identification `iso i σ` of the standard simplex on the vertices of `σ` with its cell,
compatible with faces. The compatibilities are stated on the faces of the cylinder on `τ.cell i`
at the end `1`, where they are used (`SymplecticGeometry.MFSet.triangulationCylinder`):

* `faceIdx_idx`, `faceIso_iso`: for a face `ρ` of `σ`, the face of `S` at the image of `ρ` is the
  index of `ρ`, with the face identification of `S` matching the identification of `ρ`;
* `idx_faceOrderIso`, `iso_faceOrderIso`: for a simplex `ρ` in the face of `τ.cell i` at `s`, the
  index of its image in `τ.cell (Y.faceIdx i s)` under `τ.faceIso i s` is that of `ρ`, with the
  identifications matching through the cylinder of `τ.faceIso i s`.

The assignment of the standard simplicial MF-set by dimension, for `τ` ordered, is
`SymplecticGeometry.MFSet.Triangulation.simplicialAssignment`. -/
@[ext]
structure SimplexAssignment (S : MFSet.{u}) where
  /-- The index of `S` of a simplex of the triangulation of `τ.cell i`. -/
  idx (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) : S.ι
  /-- The identification of the standard simplex on the vertices of `σ` with the cell of its
  index. -/
  iso (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) :
    PLCell.stdSimplex.{u} σ.val ⟶ S.cell (idx i σ)
  /-- The face index of `S` at the image of a face `ρ` of `σ` is the index of `ρ`. -/
  faceIdx_idx (i : Y.ι) (σ : Face (τ.cell i).triangulation.K)
    (t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ) :
    S.faceIdx (idx i σ) ((cylinderFaceAtOneIso σ ≫ iso i σ).idxIso t) = idx i ρ
  /-- The face identifications of `S` match the identifications of the faces of `σ`. -/
  faceIso_iso (i : Y.ι) (σ : Face (τ.cell i).triangulation.K)
    (t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ) :
    (cylinderFaceAtOneIso σ ≫ iso i σ).face t ≫
        S.faceIso (idx i σ) ((cylinderFaceAtOneIso σ ≫ iso i σ).idxIso t) ≫
        eqToHom (congrArg S.cell (faceIdx_idx i σ t ht)) =
      (τ.cell i).cylinder.faceFaceIso (atOne σ : (τ.cell i).CylinderIdx) t ≫
        eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ cylinderFaceAtOneIso ρ ≫ iso i ρ
  /-- A simplex in the face of `τ.cell i` at `s` and its image under `τ.faceIso i s` have the
  same index. -/
  idx_faceOrderIso (i : Y.ι) (s : (τ.cell i).Idx) (ρ : Face (τ.cell i).triangulation.K)
    (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s) :
    idx (Y.faceIdx i s) (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s)
      (τ.realizes_faceIso i s) (facePreimage ρ.val (atOne_le_interval_iff.mp hc))) = idx i ρ
  /-- The identifications of a simplex in the face of `τ.cell i` at `s` and of its image under
  `τ.faceIso i s` match through the cylinder of `τ.faceIso i s`. -/
  iso_faceOrderIso (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s)
    (ht : t.val = atOne ρ) :
    (cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).face t ≫
        eqToHom (congrArg (τ.cell (Y.faceIdx i s)).cylinder.face
          (τ.cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne i t hc ht)) ≫
        (cylinderFaceAtOneIso _ ≫ iso (Y.faceIdx i s) _) ≫
        eqToHom (congrArg S.cell (idx_faceOrderIso i s ρ hc)) =
      (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
        eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ cylinderFaceAtOneIso ρ ≫ iso i ρ

variable {τ}

/-- The greatest stratum of the cell of the index of a simplex `σ` has dimension `σ.card - 1`,
since `a.iso i σ` identifies that cell with the standard simplex on the vertices of `σ`. -/
theorem SimplexAssignment.dim_top_cell_idx (a : τ.SimplexAssignment S) (i : Y.ι)
    (σ : Face (τ.cell i).triangulation.K) :
    (S.cell (a.idx i σ)).dim ⊤ = σ.val.card - 1 := by
  rw [← (Iso.idxIso (a.iso i σ)).map_top, Iso.dim_idxIso, stdSimplex_dim_top, Fintype.card_coe]

/-- The greatest stratum of the cell of the index of a simplex `σ` with `n + 1` vertices has
dimension `n`. -/
theorem SimplexAssignment.dim_top_cell_idx_of_card_eq (a : τ.SimplexAssignment S) (i : Y.ι)
    {σ : Face (τ.cell i).triangulation.K} {n : ℕ} (hσ : σ.val.card = n + 1) :
    (S.cell (a.idx i σ)).dim ⊤ = n :=
  (a.dim_top_cell_idx i σ).trans (Nat.sub_eq_of_eq_add hσ)

/-- For `τ` ordered, the increasing identifications with standard simplices of a simplex `ρ` in the
face of `τ.cell i` at `s` and of its image under `τ.faceIso i s` match through the cylinder of
`τ.faceIso i s`: the face at `ρ × {1}` of `PLCell.cylinderFaceIntervalIso` followed by the
cylinder of `τ.faceIso i s`, then `PLCell.cylinderFaceAtOneIso` and the increasing identification
at the image, is `PLCell.faceFaceIso` followed by `PLCell.cylinderFaceAtOneIso ρ` and the
increasing identification at `ρ`. -/
theorem cylinder_faceIso_face_atOne_comp_stdSimplexIsoSimplex (hτ : τ.IsOrdered) (i : Y.ι)
    (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s)
    (ht : t.val = atOne ρ) {m : ℕ}
    (hm : (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
      (facePreimage ρ.val (atOne_le_interval_iff.mp hc))).val.card - 1 = m)
    (hρ : Fintype.card ρ.val = m + 1) :
    (cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).face t ≫
        eqToHom (congrArg (τ.cell (Y.faceIdx i s)).cylinder.face
          (τ.cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne i t hc ht)) ≫
        (cylinderFaceAtOneIso _ ≫
          stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one _)) ≫
        eqToHom (congrArg simplex hm) =
      (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
        eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ cylinderFaceAtOneIso ρ ≫
        stdSimplexIsoSimplex hρ := by
  set ρ' := facePreimage ρ.val (atOne_le_interval_iff.mp hc)
  have hρ' : Fintype.card ρ'.val = m + 1 := by
    rw [Fintype.card_coe, card_coe_facePreimage, ← Fintype.card_coe, hρ]
  have h2 : (cylinderFaceIntervalIso (τ.cell i) s).idxIso t = atOne ρ' := by
    obtain ⟨c, hc'⟩ := t
    subst ht
    exact cylinderFaceIntervalIso_idxIso_apply_atOne hc
  have L : (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
      eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ cylinderFaceAtOneIso ρ ≫
        stdSimplexIsoSimplex hρ =
      (cylinderFaceIntervalIso (τ.cell i) s).face t ≫
        eqToHom (congrArg ((τ.cell i).face s).cylinder.face h2) ≫ cylinderFaceAtOneIso ρ' ≫
        stdSimplexIsoSimplex hρ' := by
    obtain ⟨c, hc'⟩ := t
    -- the goal depends on `ht`, and `subst` replaces `c` only once `ht` is stated on `c`
    change c = atOne ρ at ht
    subst ht
    simpa using faceFaceIso_comp_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex hc hρ hρ'
  rw [Iso.face_comp, (comp_eqToHom_iff _ _ _).mp (eqToHom_naturality (Iso.face _) h2),
    Category.assoc, L]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [stdSimplexIsoSimplex_comp_eqToHom _ hm
      (by rw [← hm]; exact fintypeCard_face_eq_card_sub_one_add_one _),
    Iso.cylinder_face_atOne_comp_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex _ _ _
      (τ.isOrdered_def.mp hτ i s ρ'.property) hρ']

/-- The **assignment by dimension** of the simplices of an ordered triangulation `τ` to the
standard simplicial MF-set `SymplecticGeometry.MFSet.simplicial`: a simplex `σ` goes to the
standard simplex of dimension `σ.card - 1`, through the increasing identification
`PLCell.stdSimplexIsoSimplex` of the standard simplex on its vertices. That `τ` is ordered makes it
compatible with the face identifications of `τ`. -/
@[expose, implicit_reducible]
def simplicialAssignment (hτ : τ.IsOrdered) : τ.SimplexAssignment simplicial.{u} where
  idx _ σ := ⟨σ.val.card - 1⟩
  iso _ σ := stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)
  faceIdx_idx _ σ _ _ ht := congrArg (fun k => ULift.up (k - 1))
    (card_coe_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_idxIso_apply
      (fintypeCard_face_eq_card_sub_one_add_one σ) ht)
  faceIso_iso _ σ t ρ ht := cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_face_comp_simplexFaceIso
    (fintypeCard_face_eq_card_sub_one_add_one σ) t ht (fintypeCard_face_eq_card_sub_one_add_one ρ)
  idx_faceOrderIso i s ρ hc := congrArg (fun k => ULift.up (k - 1)) <| by
    rw [Iso.card_faceOrderIso_apply_val, card_coe_facePreimage]
  iso_faceOrderIso i s t ρ hc ht :=
    cylinder_faceIso_face_atOne_comp_stdSimplexIsoSimplex hτ i s t hc ht
    (m := ρ.val.card - 1) (by rw [Iso.card_faceOrderIso_apply_val, card_coe_facePreimage])
    (fintypeCard_face_eq_card_sub_one_add_one ρ)

variable (hτ : τ.IsOrdered)

/-- The assignment by dimension sends a simplex `σ` to the standard simplex of dimension
`σ.card - 1`. -/
@[simp]
theorem simplicialAssignment_idx (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) :
    (simplicialAssignment hτ).idx i σ = ⟨σ.val.card - 1⟩ :=
  (rfl)

/-- The assignment by dimension identifies the standard simplex on the vertices of `σ` with the
standard simplex of dimension `σ.card - 1` by the increasing identification. -/
@[simp]
theorem simplicialAssignment_iso (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) :
    (simplicialAssignment hτ).iso i σ =
      stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ) :=
  (rfl)

/-- The assignment by dimension carries the standard orientation of the standard simplex on the
vertices of `σ` to the standard orientation of the standard simplex of dimension `σ.card - 1`. -/
theorem simplicialAssignment_iso_orientationEquiv_stdSimplexOrientation (i : Y.ι)
    (σ : Face (τ.cell i).triangulation.K) :
    ((simplicialAssignment hτ).iso i σ).orientationEquiv (OrderIso.map_top _)
        (stdSimplexOrientation ⊤) =
      (stdSimplexOrientation ⊤ : (simplex.{u} (σ.val.card - 1)).orientation ⊤) :=
  (LinearEquiv.congr_fun (Iso.orientationEquiv_congr (simplicialAssignment_iso hτ i σ) _
    (OrderIso.map_top _)) _).trans
    (Iso.orientationEquiv_stdSimplexIsoSimplex_stdSimplexOrientation _)

end Triangulation

/-- The indices of the cylinder MF-set `SymplecticGeometry.MFSet.triangulationCylinder` of a
triangulation of `Y` with an assignment of its simplices to `S`: a copy of each index of `Y` at
the end `0`, the cylinder on the cell of each index of `Y`, and a copy of each index of `S` at the
end `1`. -/
inductive TriangulationCylinderIdx (Y S : MFSet.{u}) : Type u
  /-- The cell of an index of `Y`, at the end `0`. -/
  | zero (i : Y.ι)
  /-- The cylinder on the triangulated cell of an index of `Y`. -/
  | cyl (i : Y.ι)
  /-- The cell of an index of `S`, at the end `1`. -/
  | one (k : S.ι)

namespace TriangulationCylinderIdx

variable (τ : Y.Triangulation)

/-- The cell of an index of `triangulationCylinder a`: the cell `Y.cell i` for `zero i`, the
cylinder on the triangulated cell `τ.cell i` for `cyl i`, and the cell `S.cell k` for `one k`.

The body is exposed and `implicit_reducible`, so that `(cell τ (cyl i)).Idx` unfolds to the strata
`(τ.cell i).CylinderIdx` of the cylinder when implicit arguments are unified. -/
@[expose, implicit_reducible]
def cell : TriangulationCylinderIdx Y S → PLCell.{u}
  | zero i => Y.cell i
  | cyl i => (τ.cell i).cylinder
  | one k => S.cell k

variable {τ} (a : τ.SimplexAssignment S)

/-- The index of the face of the cell of an index of `triangulationCylinder a` at a stratum: on
the copy of `Y`, the copy of the face index of `Y`; on the cylinder of `i`, the copy of
`Y.faceIdx i s` for `s × {0}`, the cylinder of `Y.faceIdx i s` for `s × Δ¹`, and the copy of the
index `a.idx i σ` of `S` for `σ × {1}`; on the copy of `S`, the copy of the face index of `S`. -/
@[expose, implicit_reducible]
def faceIdx : (i : TriangulationCylinderIdx Y S) → (cell τ i).Idx → TriangulationCylinderIdx Y S
  | zero i, s => zero (Y.faceIdx i s)
  | cyl i, interval s => cyl (Y.faceIdx i s)
  | cyl i, atZero s => zero (Y.faceIdx i s)
  | cyl i, atOne σ => one (a.idx i σ)
  | one k, V => one (S.faceIdx k V)

/-- The identification of the face of the cell of an index of `triangulationCylinder a` with the
cell of its face index: on the copy of `Y`, the face identification of `Y`; on the cylinder of
`i`, `PLCell.cylinderFaceAtZeroIso` followed by `τ.faceIso i s` and the inverse of `τ.cellIso` at
`s × {0}`, `PLCell.cylinderFaceIntervalIso` followed by the cylinder of `τ.faceIso i s` at
`s × Δ¹`, and `PLCell.cylinderFaceAtOneIso σ` followed by `a.iso i σ` at `σ × {1}`; on the copy
of `S`, the face identification of `S`. -/
@[expose]
def faceIso : (i : TriangulationCylinderIdx Y S) → (s : (cell τ i).Idx) →
    (cell τ i).face s ⟶ cell τ (faceIdx a i s)
  | zero i, s => Y.faceIso i s
  | cyl i, interval s => cylinderFaceIntervalIso (τ.cell i) s ≫
      Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
  | cyl i, atZero s => (τ.cell i).cylinderFaceAtZeroIso s ≫ τ.faceIso i s ≫
      inv (τ.cellIso (Y.faceIdx i s))
  | cyl i, atOne σ => cylinderFaceAtOneIso σ ≫ a.iso i σ
  | one k, V => S.faceIso k V

/-- The face of the cell of an index at its greatest stratum has that index. -/
private theorem faceIdx_top (i : TriangulationCylinderIdx Y S) : faceIdx a i ⊤ = i := by
  rcases i with i | i | k
  · exact congrArg zero (Y.faceIdx_top i)
  · exact congrArg cyl (Y.faceIdx_top i)
  · exact congrArg one (S.faceIdx_top k)

/-- At the greatest stratum, the face identification is `PLCell.faceTopIso`, followed by the cast
along `faceIdx_top`. -/
private theorem faceIso_top (i : TriangulationCylinderIdx Y S) :
    faceIso a i ⊤ = (cell τ i).faceTopIso ≫ eqToHom (congrArg (cell τ) (faceIdx_top a i).symm) := by
  rcases i with i | i | k
  · exact Y.faceIso_top i
  · exact τ.cylinderFaceIntervalIso_top_comp_cylinder_faceIso i
  · exact S.faceIso_top k

/-- The map of strata of the face identification at `s × {0}` of the cylinder of `i` is that of
`τ.faceIso i s`, after the map of strata of `PLCell.cylinderFaceAtZeroIso`. -/
private theorem faceIso_cyl_atZero_idxIso (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (atZero s : (τ.cell i).CylinderIdx)).Idx) :
    (faceIso a (cyl i) (atZero s)).idxIso t =
      (τ.faceIso i s).idxIso (((τ.cell i).cylinderFaceAtZeroIso s).idxIso t) := by
  rw [faceIso, comp_idxIso, comp_idxIso, OrderIso.trans_apply, OrderIso.trans_apply,
    PLTriangulation.inv_isoToPLCell_idxIso_apply]

/-- The map of strata of the face identification at `s × Δ¹` of the cylinder of `i` is that of
the cylinder of `τ.faceIso i s`, after the map of strata of `PLCell.cylinderFaceIntervalIso`. -/
private theorem faceIso_cyl_interval_idxIso (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx) :
    (faceIso a (cyl i) (interval s)).idxIso t =
      (Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).idxIso
        ((cylinderFaceIntervalIso (τ.cell i) s).idxIso t) := by
  rw [faceIso, comp_idxIso, OrderIso.trans_apply]

/-- The map of strata of the face identification at `s × Δ¹` of the cylinder of `i` sends
`w × Δ¹` to the cylinder on the image of `w` under `τ.faceIso i s`. -/
private theorem faceIso_cyl_interval_idxIso_interval (i : Y.ι) {s : (τ.cell i).Idx}
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {w : ((τ.cell i).face s).Idx} (ht : t.val = interval w.val) :
    (faceIso a (cyl i) (interval s)).idxIso t = interval ((τ.faceIso i s).idxIso w) := by
  rw [faceIso_cyl_interval_idxIso]
  obtain ⟨c, hc⟩ := t
  subst ht
  exact (congrArg _ (cylinderFaceIntervalIso_idxIso_apply_interval hc)).trans
    (Iso.cylinder_idxIso_interval _ _ _ _)

/-- The map of strata of the face identification at `s × Δ¹` of the cylinder of `i` sends
`w × {0}` to the end `0` at the image of `w` under `τ.faceIso i s`. -/
private theorem faceIso_cyl_interval_idxIso_atZero (i : Y.ι) {s : (τ.cell i).Idx}
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {w : ((τ.cell i).face s).Idx} (ht : t.val = atZero w.val) :
    (faceIso a (cyl i) (interval s)).idxIso t = atZero ((τ.faceIso i s).idxIso w) := by
  rw [faceIso_cyl_interval_idxIso]
  obtain ⟨c, hc⟩ := t
  subst ht
  exact (congrArg _ (cylinderFaceIntervalIso_idxIso_apply_atZero hc)).trans
    (Iso.cylinder_idxIso_atZero _ _ _ _)

/-- The face index, at the image of a stratum `t` of the face at `s`, of the face index at `s` is
the face index at `t`. -/
private theorem faceIdx_faceIdx (i : TriangulationCylinderIdx Y S) (s : (cell τ i).Idx)
    (t : ((cell τ i).face s).Idx) :
    faceIdx a (faceIdx a i s) ((faceIso a i s).idxIso t) = faceIdx a i t.val := by
  rcases i with i | i | n
  · exact congrArg zero (Y.faceIdx_faceIdx i s t)
  · obtain ⟨c, hc⟩ := t
    rcases s with s | s | σ <;> rcases c with w | w | ρ
    · refine (congrArg (faceIdx a (cyl (Y.faceIdx i s)))
        (faceIso_cyl_interval_idxIso_interval a i ⟨interval w, hc⟩
          (w := ⟨w, interval_le_interval_iff.mp hc⟩) rfl)).trans ?_
      exact congrArg cyl (τ.faceIdx_faceIdx i s ⟨w, interval_le_interval_iff.mp hc⟩)
    · refine (congrArg (faceIdx a (cyl (Y.faceIdx i s)))
        (faceIso_cyl_interval_idxIso_atZero a i ⟨atZero w, hc⟩
          (w := ⟨w, atZero_le_interval_iff.mp hc⟩) rfl)).trans ?_
      exact congrArg zero (τ.faceIdx_faceIdx i s ⟨w, atZero_le_interval_iff.mp hc⟩)
    · refine (congrArg (faceIdx a (cyl (Y.faceIdx i s)))
        (τ.cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne i ⟨atOne ρ, hc⟩ hc
          rfl)).trans ?_
      exact congrArg one (a.idx_faceOrderIso i s ρ hc)
    · exact absurd hc not_interval_le_atZero
    · refine (congrArg (faceIdx a (zero (Y.faceIdx i s)))
        (faceIso_cyl_atZero_idxIso a i s ⟨atZero w, hc⟩)).trans ?_
      refine congrArg zero ((τ.faceIdx_faceIdx i s _).trans ?_)
      exact congrArg (Y.faceIdx i) (cylinderFaceAtZeroIso_idxIso_apply_mk_coe hc)
    · exact absurd hc not_atOne_le_atZero
    · exact absurd hc not_interval_le_atOne
    · exact absurd hc not_atZero_le_atOne
    · exact congrArg one (a.faceIdx_idx i σ ⟨atOne ρ, hc⟩ rfl)
  · exact congrArg one (S.faceIdx_faceIdx n s t)

/-- The face identification of the cylinder of `i` at `s × Δ¹`. -/
private theorem faceIso_cyl_interval (i : Y.ι) (s : (τ.cell i).Idx) :
    faceIso a (cyl i) (interval s) = cylinderFaceIntervalIso (τ.cell i) s ≫
      Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s) :=
  (rfl)

/-- The axiom `faceIso_faceIso` on the cylinder of `i`, at a stratum `t = w × Δ¹` of the face at
`s × Δ¹`. -/
private theorem faceIso_faceIso_cyl_interval_interval (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {w : ((τ.cell i).face s).Idx} (ht : t.val = interval w.val) :
    (cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).face t ≫
        eqToHom (congrArg (τ.cell (Y.faceIdx i s)).cylinder.face
          (faceIso_cyl_interval_idxIso_interval a i t ht)) ≫
        faceIso a (cyl (Y.faceIdx i s)) (interval ((τ.faceIso i s).idxIso w)) ≫
        eqToHom (congrArg (fun k => (τ.cell k).cylinder) (τ.faceIdx_faceIdx i s w)) =
      (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
        eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ faceIso a (cyl i) (interval w.val) := by
  have h2 : (cylinderFaceIntervalIso (τ.cell i) s).idxIso t = interval w := by
    obtain ⟨c, hc⟩ := t
    subst ht
    exact cylinderFaceIntervalIso_idxIso_apply_interval hc
  have L : (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
      eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ cylinderFaceIntervalIso (τ.cell i) w.val =
      (cylinderFaceIntervalIso (τ.cell i) s).face t ≫
        eqToHom (congrArg ((τ.cell i).face s).cylinder.face h2) ≫
        cylinderFaceIntervalIso ((τ.cell i).face s) w ≫ (τ.cell i).cylinderFaceFaceIso s w := by
    obtain ⟨c, hc⟩ := t
    -- the goal depends on `ht`, and `subst` replaces `c` only once `ht` is stated on `c`
    change c = _ at ht
    subst ht
    rw [eqToHom_refl, Category.id_comp]
    exact faceFaceIso_comp_cylinderFaceIntervalIso (τ.cell i) w.property
  simp only [faceIso_cyl_interval]
  rw [Iso.face_comp, (comp_eqToHom_iff _ _ _).mp (eqToHom_naturality (Iso.face _) h2),
    Category.assoc, reassoc_of% L]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [Iso.cylinder_face_interval_comp_cylinderFaceIntervalIso_assoc]
  exact congrArg (fun g => _ ≫ _ ≫ _ ≫ g) (τ.cylinder_face_comp_cylinder_faceIso i s w)

/-- The face identification of the cylinder of `i` at `s × {0}`. -/
private theorem faceIso_cyl_atZero (i : Y.ι) (s : (τ.cell i).Idx) :
    faceIso a (cyl i) (atZero s) = (τ.cell i).cylinderFaceAtZeroIso s ≫ τ.faceIso i s ≫
      inv (τ.cellIso (Y.faceIdx i s)) :=
  (rfl)

/-- The face identification at `s × {0}` of the cylinder of `i` maps a point `(x, 0)` to the image
of `x` under the face identification of `Y` at `s`. -/
private theorem faceIso_cyl_atZero_apply (i : Y.ι) (s : (τ.cell i).Idx)
    (p : (τ.cell i).cylinder.face (atZero s : (τ.cell i).CylinderIdx)) :
    faceIso a (cyl i) (atZero s) p = Y.faceIso i s
      ⟨((τ.cell i).cylinderFaceAtZeroIso s p).val,
        ((τ.cell i).cylinderFaceAtZeroIso s p).property⟩ := by
  rw [faceIso_cyl_atZero, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    PLTriangulation.inv_isoToPLCell_apply]
  exact τ.faceIso_apply_coe i s _

/-- The axiom `faceIso_faceIso` on the cylinder of `i`, at a stratum `t = w × {0}` of the face at
`s × {0}`. -/
private theorem faceIso_faceIso_cyl_atZero_atZero (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (atZero s : (τ.cell i).CylinderIdx)).Idx)
    {w : (τ.cell i).Idx} (ht : t.val = atZero w)
    (h : Y.faceIdx (Y.faceIdx i s) ((faceIso a (cyl i) (atZero s)).idxIso t) = Y.faceIdx i w) :
    (faceIso a (cyl i) (atZero s)).face t ≫
        Y.faceIso (Y.faceIdx i s) ((faceIso a (cyl i) (atZero s)).idxIso t) ≫
        eqToHom (congrArg Y.cell h) =
      (τ.cell i).cylinder.faceFaceIso (atZero s : (τ.cell i).CylinderIdx) t ≫
        eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ faceIso a (cyl i) (atZero w) := by
  set A := (τ.cell i).cylinderFaceAtZeroIso s ≫ (τ.plTriangulation i).toPLCellFaceIso s
  have hu : (Y.faceIso i s).idxIso (A.idxIso t) = (faceIso a (cyl i) (atZero s)).idxIso t := by
    rw [faceIso_cyl_atZero_idxIso, τ.faceIso_idxIso_apply, comp_idxIso, OrderIso.trans_apply]
  have hw : (A.idxIso t).val = w := by
    rw [comp_idxIso, OrderIso.trans_apply, PLTriangulation.toPLCellFaceIso_idxIso_apply_coe]
    exact CylinderIdx.atZero.inj ((atZero_cylinderFaceAtZeroIso_idxIso_apply_coe t).trans ht)
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  simp only [ConcreteCategory.comp_apply]
  rw [faceIso_cyl_atZero_apply]
  refine Y.faceIso_faceIso_apply_of_eq (Iso.face A t x) hu hw h _ ?_ _ ?_
  · rw [Iso.face_apply_coe, Iso.face_apply_coe, faceIso_cyl_atZero_apply]
    exact congrArg _ (Subtype.ext (by simp [A]))
  · simp [A, eqToHom_face_apply_coe ht]

/-- The axiom `faceIso_faceIso` on the cylinder of `i`, at a stratum `t = w × {0}` of the face at
`s × Δ¹`. -/
private theorem faceIso_faceIso_cyl_interval_atZero (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {w : ((τ.cell i).face s).Idx} (ht : t.val = atZero w.val) :
    (cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).face t ≫
        eqToHom (congrArg (τ.cell (Y.faceIdx i s)).cylinder.face
          (faceIso_cyl_interval_idxIso_atZero a i t ht)) ≫
        faceIso a (cyl (Y.faceIdx i s)) (atZero ((τ.faceIso i s).idxIso w)) ≫
        eqToHom (congrArg Y.cell (τ.faceIdx_faceIdx i s w)) =
      (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
        eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ faceIso a (cyl i) (atZero w.val) := by
  have h2 : (cylinderFaceIntervalIso (τ.cell i) s).idxIso t = atZero w := by
    obtain ⟨c, hc⟩ := t
    subst ht
    exact cylinderFaceIntervalIso_idxIso_apply_atZero hc
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  simp only [ConcreteCategory.comp_apply]
  rw [faceIso_cyl_atZero_apply, faceIso_cyl_atZero_apply]
  refine Y.faceIso_faceIso_apply_of_eq
    (Iso.face ((τ.plTriangulation i).toPLCellFaceIso s) w
      (((τ.cell i).face s).cylinderFaceAtZeroIso w
        (eqToHom (congrArg ((τ.cell i).face s).cylinder.face h2)
          (Iso.face (cylinderFaceIntervalIso (τ.cell i) s) t x))))
    (τ.faceIso_idxIso_apply i s w).symm
    (PLTriangulation.toPLCellFaceIso_idxIso_apply_coe _ _ w) (τ.faceIdx_faceIdx i s w) _ ?_ _ ?_
  · have h3 : (cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).idxIso t =
        atZero ((τ.faceIso i s).idxIso w) := faceIso_cyl_interval_idxIso_atZero a i t ht
    simp only [eqToHom_face_apply_coe h3,
      Iso.face_apply_coe, ConcreteCategory.comp_apply, Iso.fst_cylinder_apply,
      eqToHom_face_apply_coe h2,
      cylinderFaceAtZeroIso_apply_coe]
    rw [τ.faceIso_apply_coe]
    exact congrArg _ (Subtype.ext (by simp))
  · simp [eqToHom_face_apply_coe ht, eqToHom_face_apply_coe h2, Iso.face_apply_coe]

/-- A step of `faceIso_faceIso`: the axiom at `t` follows from the same identity read at a stratum
`u` equal to the image of `t` and at a stratum `v` equal to `t`, with the casts along these
equalities. -/
private theorem faceIso_faceIso_of_eq {i : TriangulationCylinderIdx Y S} {s : (cell τ i).Idx}
    {t : ((cell τ i).face s).Idx} {u : (cell τ (faceIdx a i s)).Idx}
    (h : (faceIso a i s).idxIso t = u) {v : (cell τ i).Idx} (hv : t.val = v)
    (hcell : cell τ (faceIdx a (faceIdx a i s) u) = cell τ (faceIdx a i v))
    (L : (faceIso a i s).face t ≫ eqToHom (congrArg (cell τ (faceIdx a i s)).face h) ≫
        faceIso a (faceIdx a i s) u ≫ eqToHom hcell =
      (cell τ i).faceFaceIso s t ≫ eqToHom (congrArg (cell τ i).face hv) ≫ faceIso a i v) :
    (faceIso a i s).face t ≫ faceIso a (faceIdx a i s) ((faceIso a i s).idxIso t) ≫
        eqToHom (congrArg (cell τ) (faceIdx_faceIdx a i s t)) =
      (cell τ i).faceFaceIso s t ≫ faceIso a i t.val := by
  subst h hv
  simpa only [eqToHom_refl, Category.id_comp] using L

/-- The face identifications are strictly transitive: the face at `t` of the identification at
`s`, followed by the identification at the image of `t` and the cast along `faceIdx_faceIdx`, is
`PLCell.faceFaceIso` followed by the identification at `t`. -/
private theorem faceIso_faceIso (i : TriangulationCylinderIdx Y S)
    (s : (cell τ i).Idx) (t : ((cell τ i).face s).Idx) :
    (faceIso a i s).face t ≫ faceIso a (faceIdx a i s) ((faceIso a i s).idxIso t) ≫
        eqToHom (congrArg (cell τ) (faceIdx_faceIdx a i s t)) =
      (cell τ i).faceFaceIso s t ≫ faceIso a i t.val := by
  rcases i with i | i | n
  · exact Y.faceIso_faceIso i s t
  · obtain ⟨c, hc⟩ := t
    rcases s with s | s | σ <;> rcases c with w | w | ρ
    · exact faceIso_faceIso_of_eq a (faceIso_cyl_interval_idxIso_interval a i ⟨interval w, hc⟩
        (w := ⟨w, interval_le_interval_iff.mp hc⟩) rfl) rfl _
        (faceIso_faceIso_cyl_interval_interval a i s ⟨interval w, hc⟩
          (w := ⟨w, interval_le_interval_iff.mp hc⟩) rfl)
    · exact faceIso_faceIso_of_eq a (faceIso_cyl_interval_idxIso_atZero a i ⟨atZero w, hc⟩
        (w := ⟨w, atZero_le_interval_iff.mp hc⟩) rfl) rfl _
        (faceIso_faceIso_cyl_interval_atZero a i s ⟨atZero w, hc⟩
          (w := ⟨w, atZero_le_interval_iff.mp hc⟩) rfl)
    · exact faceIso_faceIso_of_eq a
        (τ.cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne i ⟨atOne ρ, hc⟩ hc rfl)
        rfl _ (a.iso_faceOrderIso i s ⟨atOne ρ, hc⟩ hc rfl)
    · exact absurd hc not_interval_le_atZero
    · have L := faceIso_faceIso_cyl_atZero_atZero a i s ⟨atZero w, hc⟩ (w := w) rfl
        (zero.inj (faceIdx_faceIdx a (cyl i) (atZero s) ⟨atZero w, hc⟩))
      rw [eqToHom_refl, Category.id_comp] at L
      exact L
    · exact absurd hc not_atOne_le_atZero
    · exact absurd hc not_interval_le_atOne
    · exact absurd hc not_atZero_le_atOne
    · have L := a.faceIso_iso i σ ⟨atOne ρ, hc⟩ rfl
      rw [eqToHom_refl, Category.id_comp] at L
      exact L
  · exact S.faceIso_faceIso n s t

end TriangulationCylinderIdx

open TriangulationCylinderIdx

/-- The **cylinder MF-set of a triangulation** `τ` of an MF-set `Y` with an assignment `a` of its
simplices to an MF-set `S`. Its indices are a copy `zero i` of each index of `Y`, with the cell
`Y.cell i`; the cylinder `cyl i` on the triangulated cell `τ.cell i`; and a copy `one k` of each
index of `S`, with the cell `S.cell k`. The faces of the copies of `Y` and of `S` are those of `Y`
and of `S`. The face of the cylinder of `i` at `s × {0}` is the copy of `Y.faceIdx i s`, through
`PLCell.cylinderFaceAtZeroIso s`, `τ.faceIso i s` and the inverse of `τ.cellIso`; its face at
`s × Δ¹` is the cylinder of `Y.faceIdx i s`, through `PLCell.cylinderFaceIntervalIso` and the
cylinder of `τ.faceIso i s`; and its face at `σ × {1}` is the copy of `a.idx i σ`, through
`PLCell.cylinderFaceAtOneIso σ` and `a.iso i σ`. The compatibilities of `a` make these faces agree
where they meet.

For `τ` ordered, the cylinder between `Y` and the standard simplices is the case of
`SymplecticGeometry.MFSet.simplicial` with the assignment by dimension,
`triangulationCylinder (τ.simplicialAssignment hτ)`. -/
@[expose, implicit_reducible]
def triangulationCylinder {τ : Y.Triangulation} (a : τ.SimplexAssignment S) : MFSet.{u} where
  ι := TriangulationCylinderIdx Y S
  cell := TriangulationCylinderIdx.cell τ
  faceIdx := TriangulationCylinderIdx.faceIdx a
  faceIso := TriangulationCylinderIdx.faceIso a
  faceIdx_top := by exact TriangulationCylinderIdx.faceIdx_top a
  faceIso_top := by exact TriangulationCylinderIdx.faceIso_top a
  faceIdx_faceIdx := by exact TriangulationCylinderIdx.faceIdx_faceIdx a
  faceIso_faceIso := by exact TriangulationCylinderIdx.faceIso_faceIso a

variable {τ : Y.Triangulation} (a : τ.SimplexAssignment S)

/-- The indices of `triangulationCylinder a` are `TriangulationCylinderIdx Y S`. -/
@[simp]
theorem triangulationCylinder_ι : (triangulationCylinder a).ι = TriangulationCylinderIdx Y S :=
  (rfl)

/-- The cell of `zero i` in `triangulationCylinder a` is the cell of `i` in `Y`. -/
@[simp]
theorem triangulationCylinder_cell_zero (i : Y.ι) :
    (triangulationCylinder a).cell (zero i) = Y.cell i :=
  (rfl)

/-- The cell of `cyl i` in `triangulationCylinder a` is the cylinder on the triangulated cell
`τ.cell i`. -/
@[simp]
theorem triangulationCylinder_cell_cyl (i : Y.ι) :
    (triangulationCylinder a).cell (cyl i) = (τ.cell i).cylinder :=
  (rfl)

/-- The cell of `one k` in `triangulationCylinder a` is the cell of `k` in `S`. -/
@[simp]
theorem triangulationCylinder_cell_one (k : S.ι) :
    (triangulationCylinder a).cell (one k) = S.cell k :=
  (rfl)

/-- In `triangulationCylinder a`, the face of the copy of `Y.cell i` at `s` has the index
`zero (Y.faceIdx i s)`. -/
@[simp]
theorem triangulationCylinder_faceIdx_zero (i : Y.ι) (s : (Y.cell i).Idx) :
    (triangulationCylinder a).faceIdx (zero i) s = zero (Y.faceIdx i s) :=
  (rfl)

/-- In `triangulationCylinder a`, the face of the cylinder of `i` at `s × Δ¹` has the index
`cyl (Y.faceIdx i s)`. -/
@[simp]
theorem triangulationCylinder_faceIdx_cyl_interval (i : Y.ι) (s : (τ.cell i).Idx) :
    (triangulationCylinder a).faceIdx (cyl i) (interval s : (τ.cell i).CylinderIdx) =
      cyl (Y.faceIdx i s) :=
  (rfl)

/-- In `triangulationCylinder a`, the face of the cylinder of `i` at `s × {0}` has the index
`zero (Y.faceIdx i s)`. -/
@[simp]
theorem triangulationCylinder_faceIdx_cyl_atZero (i : Y.ι) (s : (τ.cell i).Idx) :
    (triangulationCylinder a).faceIdx (cyl i) (atZero s : (τ.cell i).CylinderIdx) =
      zero (Y.faceIdx i s) :=
  (rfl)

/-- In `triangulationCylinder a`, the face of the cylinder of `i` at `σ × {1}` has the index
`one (a.idx i σ)`. -/
@[simp]
theorem triangulationCylinder_faceIdx_cyl_atOne (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) :
    (triangulationCylinder a).faceIdx (cyl i) (atOne σ : (τ.cell i).CylinderIdx) =
      one (a.idx i σ) :=
  (rfl)

/-- In `triangulationCylinder a`, the face of the copy of `S.cell k` at `V` has the index
`one (S.faceIdx k V)`. -/
@[simp]
theorem triangulationCylinder_faceIdx_one (k : S.ι) (V : (S.cell k).Idx) :
    (triangulationCylinder a).faceIdx (one k) V = one (S.faceIdx k V) :=
  (rfl)

/-- In `triangulationCylinder a`, the face of the copy of `Y.cell i` at `s` is identified with
the copy of the cell of its index by the face identification `Y.faceIso i s` of `Y`. -/
@[simp]
theorem triangulationCylinder_faceIso_zero (i : Y.ι) (s : (Y.cell i).Idx) :
    (triangulationCylinder a).faceIso (zero i) s = Y.faceIso i s :=
  (rfl)

/-- In `triangulationCylinder a`, the face of the cylinder of `i` at `s × Δ¹` is identified
with the cylinder of `Y.faceIdx i s` by `PLCell.cylinderFaceIntervalIso`, followed by the cylinder
of the face identification `τ.faceIso i s`. -/
@[simp]
theorem triangulationCylinder_faceIso_cyl_interval (i : Y.ι) (s : (τ.cell i).Idx) :
    (triangulationCylinder a).faceIso (cyl i) (interval s : (τ.cell i).CylinderIdx) =
      cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s) :=
  (rfl)

/-- In `triangulationCylinder a`, the inverse of the face identification of the cylinder of
`i` at `s × Δ¹` sends a point `x` of the cylinder of `Y.faceIdx i s` to a point of the cylinder
of `i` whose first coordinate is the image of the first coordinate of `x` under the inverse of
`τ.faceIso i s`. -/
theorem fst_inv_triangulationCylinder_faceIso_cyl_interval_apply (i : Y.ι)
    (s : (τ.cell i).Idx)
    (x : (triangulationCylinder a).cell
      ((triangulationCylinder a).faceIdx (cyl i) (interval s : (τ.cell i).CylinderIdx))) :
    (inv ((triangulationCylinder a).faceIso (cyl i) (interval s : (τ.cell i).CylinderIdx))
      x).val.1 = (inv (τ.faceIso i s) (x : (τ.cell (Y.faceIdx i s)).cylinder).1).val := by
  simp only [triangulationCylinder_faceIso_cyl_interval, IsIso.inv_comp,
    CategoryTheory.comp_apply]
  rw [inv_cylinderFaceIntervalIso_apply_coe, Iso.fst_inv_cylinder_apply]

/-- In `triangulationCylinder a`, the face of the cylinder of `i` at `s × {0}` is identified
with the copy of `Y.cell (Y.faceIdx i s)` by `PLCell.cylinderFaceAtZeroIso`, followed by the face
identification `τ.faceIso i s` and the inverse of `τ.cellIso`. -/
@[simp]
theorem triangulationCylinder_faceIso_cyl_atZero (i : Y.ι) (s : (τ.cell i).Idx) :
    (triangulationCylinder a).faceIso (cyl i) (atZero s : (τ.cell i).CylinderIdx) =
      (τ.cell i).cylinderFaceAtZeroIso s ≫ τ.faceIso i s ≫ inv (τ.cellIso (Y.faceIdx i s)) :=
  (rfl)

/-- In `triangulationCylinder a`, the inverse of the face identification of the cylinder of `i`
at `s × {0}` maps a point `x` of the cell of `zero (Y.faceIdx i s)` to the point `(y, 0)` of the
cylinder, where `y` is the image of `x` under `τ.cellIso (Y.faceIdx i s)` followed by the inverse
of the face identification `τ.faceIso i s`. -/
theorem inv_triangulationCylinder_faceIso_cyl_atZero_apply_coe (i : Y.ι) (s : (τ.cell i).Idx)
    (x : (triangulationCylinder a).cell
      ((triangulationCylinder a).faceIdx (cyl i) (atZero s : (τ.cell i).CylinderIdx))) :
    (inv ((triangulationCylinder a).faceIso (cyl i) (atZero s : (τ.cell i).CylinderIdx))
      x).val =
      (τ.cell i).cylinderAtZero (inv (τ.faceIso i s) (τ.cellIso (Y.faceIdx i s) x)).val := by
  simp only [triangulationCylinder_faceIso_cyl_atZero, IsIso.inv_comp, IsIso.inv_inv,
    CategoryTheory.comp_apply]
  exact PLCell.inv_cylinderFaceAtZeroIso_apply_coe _

/-- In `triangulationCylinder a`, the inverse of the face identification of the cylinder of `i`
at `⊤ × {0}` sends a point `x` of the cell of `zero (Y.faceIdx i ⊤)` to a point of the cylinder
whose first coordinate, taken back to `Y.cell i` by the inverse of `τ.cellIso i`, is `x`, read in
the cell of `zero i`, which is `Y.cell i`, along `Y.faceIdx i ⊤ = i`. -/
theorem inv_cellIso_fst_inv_triangulationCylinder_faceIso_cyl_atZero_top_apply (i : Y.ι)
    (x : (triangulationCylinder a).cell
      ((triangulationCylinder a).faceIdx (cyl i) (atZero ⊤ : (τ.cell i).CylinderIdx))) :
    inv (τ.cellIso i)
        (inv ((triangulationCylinder a).faceIso (cyl i) (atZero ⊤ : (τ.cell i).CylinderIdx))
          x).val.1 =
      ConcreteCategory.hom (eqToHom (congrArg (triangulationCylinder a).cell
        ((triangulationCylinder_faceIdx_cyl_atZero a i ⊤).trans
          (congrArg zero (Y.faceIdx_top i))))) x := by
  rw [inv_triangulationCylinder_faceIso_cyl_atZero_apply_coe, PLCell.fst_cylinderAtZero,
    τ.inv_faceIso_apply_coe, inv_faceIso_top_apply_coe]
  -- The two casts then differ only in being read in `Y.cell` or in the cells of the cylinder,
  -- whose cell at `zero j` is `Y.cell j` by definition (`triangulationCylinder_cell_zero`).
  simp only [PLCell.PLTriangulation.isoToPLCell_apply,
    PLCell.PLTriangulation.inv_isoToPLCell_apply]

/-- In `triangulationCylinder a`, the face of the cylinder of `i` at `σ × {1}` is identified
with the cell of `a.idx i σ` by `PLCell.cylinderFaceAtOneIso σ`, followed by `a.iso i σ`. -/
@[simp]
theorem triangulationCylinder_faceIso_cyl_atOne (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) :
    (triangulationCylinder a).faceIso (cyl i) (atOne σ : (τ.cell i).CylinderIdx) =
      cylinderFaceAtOneIso σ ≫ a.iso i σ :=
  (rfl)

/-- In `triangulationCylinder a`, the inverse of the identification of the face of the cylinder
of `i` at `σ × {1}` sends a point `x` of the cell of `a.idx i σ` to the point of the cylinder on
`τ.cell i` given by the inverses of `a.iso i σ` and of `PLCell.cylinderFaceAtOneIso σ`. -/
theorem inv_triangulationCylinder_faceIso_cyl_atOne_apply_coe (i : Y.ι)
    (σ : Face (τ.cell i).triangulation.K)
    (x : (triangulationCylinder a).cell
      ((triangulationCylinder a).faceIdx (cyl i) (atOne σ : (τ.cell i).CylinderIdx))) :
    (inv ((triangulationCylinder a).faceIso (cyl i) (atOne σ : (τ.cell i).CylinderIdx))
      x).val = (inv (cylinderFaceAtOneIso σ) (inv (a.iso i σ) (x : S.cell (a.idx i σ)))).val := by
  simp only [triangulationCylinder_faceIso_cyl_atOne, IsIso.inv_comp, CategoryTheory.comp_apply]

/-- In `triangulationCylinder a`, the face of the copy of `S.cell k` at `V` is identified with
the copy of the cell of its index by the face identification `S.faceIso k V` of `S`. -/
@[simp]
theorem triangulationCylinder_faceIso_one (k : S.ι) (V : (S.cell k).Idx) :
    (triangulationCylinder a).faceIso (one k) V = S.faceIso k V :=
  (rfl)

/-! ### The two ends -/

/-- The inclusion of `Y` into `triangulationCylinder a` at the end `0`: it sends `i` to
`zero i`, with the identity of the cell `Y.cell i`. -/
@[expose]
def triangulationCylinderι₀ : Y ⟶ triangulationCylinder a where
  map := zero
  iso i := 𝟙 (Y.cell i)
  map_faceIdx _ _ := rfl
  -- The cells and face identifications at these indices are those of `Y`.
  faceIso_comp_iso := Hom.faceIso_comp_iso (𝟙 Y)

/-- The inclusion of `S` into `triangulationCylinder a` at the end `1`: it sends `k` to `one k`,
with the identity of the cell `S.cell k`. -/
@[expose]
def triangulationCylinderι₁ : S ⟶ triangulationCylinder a where
  map := one
  iso k := 𝟙 (S.cell k)
  map_faceIdx _ _ := rfl
  -- The cells and face identifications at these indices are those of `S`.
  faceIso_comp_iso := Hom.faceIso_comp_iso (𝟙 S)

/-- The inclusion at the end `0` sends `i` to `zero i`. -/
@[simp]
theorem triangulationCylinderι₀_map (i : Y.ι) : (triangulationCylinderι₀ a).map i = zero i :=
  (rfl)

-- Not `@[simp]`: the right side is the identity of `Y.cell i`, which is the cell of `zero i`
-- only by unfolding, so after this rewrite `IsIso.inv_id` no longer matches `inv` of it. The
-- `simp` lemma is the pointwise `inv_triangulationCylinderι₀_iso_apply`; the same holds at the
-- end `1`.
/-- The isomorphisms of cells of the inclusion at the end `0` are identities. -/
theorem triangulationCylinderι₀_iso (i : Y.ι) :
    (triangulationCylinderι₀ a).iso i = 𝟙 (Y.cell i) :=
  (rfl)

/-- The inverse of the isomorphism of cells of the inclusion at the end `0` fixes each point. -/
-- The equation is at the type of `x`: at the cell of `Y`, which is that type only by unfolding,
-- `simp` would rewrite the left side but not close `a = a`.
@[simp]
theorem inv_triangulationCylinderι₀_iso_apply (i : Y.ι)
    (x : (triangulationCylinder a).cell ((triangulationCylinderι₀ a).map i)) :
    @Eq ((triangulationCylinder a).cell ((triangulationCylinderι₀ a).map i))
      (inv ((triangulationCylinderι₀ a).iso i) x) x := by
  rw [triangulationCylinderι₀_iso]
  exact PLCell.inv_id_apply _ x

/-- The inclusion at the end `1` sends `k` to `one k`. -/
@[simp]
theorem triangulationCylinderι₁_map (k : S.ι) : (triangulationCylinderι₁ a).map k = one k :=
  (rfl)

/-- The isomorphisms of cells of the inclusion at the end `1` are identities. -/
theorem triangulationCylinderι₁_iso (k : S.ι) :
    (triangulationCylinderι₁ a).iso k = 𝟙 (S.cell k) :=
  (rfl)

/-- The transport of orientations along the isomorphism of cells of the inclusion at the end `0`
is the identity. -/
theorem orientationEquiv_triangulationCylinderι₀_iso_apply (i : Y.ι) (s : (Y.cell i).Idx)
    (h : ((triangulationCylinderι₀ a).iso i).idxIso s = s) (z : (Y.cell i).orientation s) :
    Iso.orientationEquiv ((triangulationCylinderι₀ a).iso i) h z = z :=
  Iso.orientationEquiv_apply_of_eq_id (triangulationCylinderι₀_iso a i) h z

/-- The transport of orientations along the isomorphism of cells of the inclusion at the end `1`
is the identity. -/
theorem orientationEquiv_triangulationCylinderι₁_iso_apply (k : S.ι)
    (s : (S.cell k).Idx) (h : ((triangulationCylinderι₁ a).iso k).idxIso s = s)
    (z : (S.cell k).orientation s) :
    Iso.orientationEquiv ((triangulationCylinderι₁ a).iso k) h z = z :=
  Iso.orientationEquiv_apply_of_eq_id (triangulationCylinderι₁_iso a k) h z

/-- The inverse of the isomorphism of cells of the inclusion at the end `1` fixes each point. -/
-- The equation is at the type of `x`, as in `inv_triangulationCylinderι₀_iso_apply`.
@[simp]
theorem inv_triangulationCylinderι₁_iso_apply (k : S.ι)
    (x : (triangulationCylinder a).cell ((triangulationCylinderι₁ a).map k)) :
    @Eq ((triangulationCylinder a).cell ((triangulationCylinderι₁ a).map k))
      (inv ((triangulationCylinderι₁ a).iso k) x) x := by
  rw [triangulationCylinderι₁_iso]
  exact PLCell.inv_id_apply _ x

/-- The inclusion of `Y` at the end `0` is injective on indices. -/
theorem triangulationCylinderι₀_map_injective :
    Function.Injective (triangulationCylinderι₀ a).map := fun _ _ h =>
  zero.inj h

/-- The inclusion of `S` at the end `1` is injective on indices. -/
theorem triangulationCylinderι₁_map_injective :
    Function.Injective (triangulationCylinderι₁ a).map := fun _ _ h =>
  one.inj h

/-- The two ends of `triangulationCylinder a` have disjoint images. -/
theorem triangulationCylinderι₀_map_ne_triangulationCylinderι₁_map (i : Y.ι) (k : S.ι) :
    (triangulationCylinderι₀ a).map i ≠ (triangulationCylinderι₁ a).map k :=
  nofun

variable (Y S) in
/-- The two ends of the cylinder MF-set of a triangulation of `Y` with an assignment of its
simplices to `S`, as a family indexed by `ULift Bool`: `Y` at `false` and `S` at `true`. It is
reducible, so that a morphism out of one of its values has the type of a morphism out of that
end. -/
abbrev triangulationCylinderEnds : ULift.{u} Bool → MFSet.{u}
  | ⟨false⟩ => Y
  | ⟨true⟩ => S

/-- The inclusions of the two ends into `triangulationCylinder a`, as a family of morphisms out
of `triangulationCylinderEnds Y S`: `triangulationCylinderι₀` at `false` and
`triangulationCylinderι₁` at `true`. -/
@[expose]
def triangulationCylinderEndsι :
    ∀ b, triangulationCylinderEnds Y S b ⟶ triangulationCylinder a
  | ⟨false⟩ => triangulationCylinderι₀ a
  | ⟨true⟩ => triangulationCylinderι₁ a

/-- The inclusion of the end at `false` is `triangulationCylinderι₀`. -/
@[simp]
theorem triangulationCylinderEndsι_false :
    triangulationCylinderEndsι a ⟨false⟩ = triangulationCylinderι₀ a :=
  (rfl)

/-- The inclusion of the end at `true` is `triangulationCylinderι₁`. -/
@[simp]
theorem triangulationCylinderEndsι_true :
    triangulationCylinderEndsι a ⟨true⟩ = triangulationCylinderι₁ a :=
  (rfl)

/-- The morphism into `triangulationCylinder a` from the coproduct of its two ends, `Y` and
`S`, given by the two inclusions, is injective on indices. -/
theorem sigmaDesc_triangulationCylinderEndsι_injective :
    Function.Injective (sigmaDesc (triangulationCylinderEndsι a)).map :=
  sigmaDesc_injective_uliftBool (triangulationCylinderι₀_map_injective a)
    (triangulationCylinderι₁_map_injective a)
    (triangulationCylinderι₀_map_ne_triangulationCylinderι₁_map a)

/-- The cylinder MF-set of a triangulation of an MF-set `Y` with collared cells, with an assignment
of its simplices to an MF-set `S` with collared cells, has collared cells: the cells at the two
ends are those of `Y` and of `S`, and the cylinder of `i` is the cylinder of `τ.cell i`, which is
isomorphic to `Y.cell i` and so collared. -/
theorem hasCollaredCells_triangulationCylinder (hY : Y.HasCollaredCells)
    (hS : S.HasCollaredCells) : (triangulationCylinder a).HasCollaredCells :=
  hasCollaredCells_iff.mpr fun
  | .zero i => by rw [triangulationCylinder_cell_zero]; exact hY.isCollared_cell i
  | .cyl i => by
    rw [triangulationCylinder_cell_cyl]
    exact ((hY.isCollared_cell i).of_iso (τ.cellIso i)).cylinder
  | .one k => by rw [triangulationCylinder_cell_one]; exact hS.isCollared_cell k

/-- **Morphisms from the cylinder of a triangulation into a saturated MF-set.** If the cells of
`Y` and of `S` are collared, `a` is an assignment of the simplices of a triangulation `τ` of `Y`
to `S`, `Z` is saturated, `f : Y ⟶ Z` and `g : S ⟶ Z`, there is
`h : triangulationCylinder a ⟶ Z` with `triangulationCylinderι₀ a ≫ h = f` and
`triangulationCylinderι₁ a ≫ h = g`. These are the cylinders of Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7], built there by induction on dimension, here for the saturation
`SymplecticGeometry.MFSet.IsSaturated` of this library, which is not Pardon's, and for its
triangulations, which are simplicial complexes with ordered vertices where Pardon's are
semisimplicial. -/
theorem IsSaturated.exists_triangulationCylinder_hom {Z : MFSet.{u}} (hZ : Z.IsSaturated)
    (hY : Y.HasCollaredCells) (hS : S.HasCollaredCells) (f : Y ⟶ Z) (g : S ⟶ Z) :
    ∃ h : triangulationCylinder a ⟶ Z,
      triangulationCylinderι₀ a ≫ h = f ∧ triangulationCylinderι₁ a ≫ h = g := by
  obtain ⟨h, hh⟩ := hZ.exists_comp_eq_of_injective
    (hasCollaredCells_triangulationCylinder a hY hS) _
    (sigmaDesc_triangulationCylinderEndsι_injective a)
    (sigmaDesc (Y := triangulationCylinderEnds Y S) fun | ⟨false⟩ => f | ⟨true⟩ => g)
  exact ⟨h, by simpa using sigmaι _ ⟨false⟩ ≫= hh, by simpa using sigmaι _ ⟨true⟩ ≫= hh⟩

/-- **A saturated MF-set retracts the cylinder of a triangulation onto itself and a morphism from
the other end.** If `Y` is saturated, `a` is an assignment of the simplices of a triangulation
`τ` of `Y` to an MF-set `S` with collared cells and `f : S ⟶ Y`, there is
`h : triangulationCylinder a ⟶ Y` with `triangulationCylinderι₀ a ≫ h = 𝟙 Y` and
`triangulationCylinderι₁ a ≫ h = f`: the case `Z := Y` and `𝟙 Y` at the end `0` of
`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_hom`. These are the cylinders
over the triangulated cells of `Y`, folded back into `Y`, of Pardon's proof of his Lemma 8.7.7
[Pardon2016, §8.7]. -/
theorem IsSaturated.exists_triangulationCylinder_retraction (hY : Y.IsSaturated)
    (hS : S.HasCollaredCells) (f : S ⟶ Y) :
    ∃ h : triangulationCylinder a ⟶ Y,
      triangulationCylinderι₀ a ≫ h = 𝟙 Y ∧ triangulationCylinderι₁ a ≫ h = f :=
  hY.exists_triangulationCylinder_hom a hY.hasCollaredCells hS (𝟙 Y) f

end MFSet

end SymplecticGeometry

end
