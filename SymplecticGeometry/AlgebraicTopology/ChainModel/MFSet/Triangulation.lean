/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.GlueStep
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Iso
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Iso.Face
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Collar.Extend
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.MapFace
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoVertex
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Restrict
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.StratumDim
import SymplecticGeometry.AlgebraicTopology.ChainModel.StratumDim

/-!
# Compatible triangulations of an MF-set

A **triangulation** of an MF-set `Y`, `SymplecticGeometry.MFSet.Triangulation Y`, chooses for each
index `i` a PL triangulation of the cell `Y.cell i`
(`SymplecticGeometry.PLCell.PLTriangulation`), so that every face identification of `Y` becomes
simplicial. The cell triangulated by the choice at `i` is `τ.cell i`, and `τ.cellIso i` is the
isomorphism from `Y.cell i` to it whose map is the identity; a continuous map on `Y.cell i`
is read on `τ.cell i` through its inverse as `τ.cellMap i`. The face identification
`Y.faceIso i s`, read through these isomorphisms, is `τ.faceIso i s`, and the triangulation records
an equivalence `τ.vertexEquiv i s` of the vertices of the triangulations that realizes it: it
pushes the barycentric coordinates of a point forward to those of its image. This is the form in
which an isomorphism of cells is given to `SymplecticGeometry.PLCell.Iso.cylinder` and to
`SymplecticGeometry.PLCell.Iso.subdivision`.

A triangulation is **ordered**, `SymplecticGeometry.MFSet.Triangulation.IsOrdered`, when each of
these equivalences of vertices is strictly monotone on every simplex: the face identifications
then keep the order of the vertices along each simplex, in which fundamental chains and the faces
of cylinders are read.

The **subdivision** of a triangulation, `SymplecticGeometry.MFSet.Triangulation.subdivision`,
replaces each triangulated cell by its barycentric subdivision
(`SymplecticGeometry.PLCell.subdivision`). Its face identifications are the isomorphism from the
face of a subdivided cell to the subdivision of the face
(`SymplecticGeometry.PLCell.subdivisionFaceIso`), followed by the subdivision of the face
identification of the triangulation (`SymplecticGeometry.PLCell.Iso.subdivision`). Barycentric
subdivision orders the vertices of each simplex by decreasing rank, which both of these keep, so
the subdivision of any triangulation is ordered
(`SymplecticGeometry.MFSet.Triangulation.isOrdered_subdivision`). This is why Pardon's proof of
[Pardon2016, Lemma 8.7.7] is followed here after a subdivision: the triangulations that it builds
need not be ordered.

The inductive step of that proof triangulates a cell of `Y` once its proper faces are
triangulated. Given PL triangulations `P j` of the cells, chain-stratified at the faces of
`Y.cell i` and with face identifications realized by equivalences of vertices, the triangulations
`P (Y.faceIdx i s)`, carried to the faces of `Y.cell i` along the inverses of the
`Y.faceIso i s`, are compatible where the faces meet, by the axioms of an MF-set. So they glue to
a chain-stratified PL triangulation of the boundary of `Y.cell i` that restricts to each of them
(`SymplecticGeometry.MFSet.exists_isChainStratified_boundaryPLTriangulation_restrictsTo`). When the
cell is collared, that triangulation of the boundary extends to a chain-stratified PL
triangulation `Q` of `Y.cell i`
(`SymplecticGeometry.PLCell.IsCollared.exists_isChainStratified_isVertexRealized_face`),
and each face identification `Y.faceIso i s` at a proper stratum, from the face of `Q` to
`P (Y.faceIdx i s)`, is then realized by an equivalence of vertices
(`SymplecticGeometry.MFSet.exists_isChainStratified_realizes_faceIso_of_isCollared`).

Repeating this step by induction on dimension triangulates every MF-set `Y` with collared cells
(`SymplecticGeometry.MFSet.HasCollaredCells.exists_triangulation`). Given a morphism `f : X ⟶ Y`
injective on indices and a triangulation `σ` of `X` with chain-stratified PL triangulations, the
induction starts from those of `σ`, carried along `f.iso`, on the image of `f`: their face
identifications are realized, since those of `X` are. Every other index gets the triangulation of
the step once the indices of smaller dimension have theirs: the indices dealt with before the
step at dimension `k` are those of `SymplecticGeometry.MFSet.rangeUnionDimLt f k`, the stages of
the induction of `SymplecticGeometry.MFSet.IsSaturated.exists_comp_eq_of_injective`. The face
identification at the greatest stratum is realized for any choice, as the face of a cell at `⊤`
has the vertices of the cell (`SymplecticGeometry.PLCell.faceTopVertexEquiv`). For a saturated
`Y` and `f : MFSet.simplicial ⟶ Y`, which is injective on indices
(`SymplecticGeometry.MFSet.map_injective_of_simplicial`), and for `σ` the subdivision of the
standard triangulation `SymplecticGeometry.MFSet.simplicialTriangulation` of the standard
simplices, this is `SymplecticGeometry.MFSet.IsSaturated.exists_triangulation`: the cell of
`f.map n` is triangulated as the barycentric subdivision of the standard `n`-simplex, through
`f.iso n`.

## Main definitions

* `SymplecticGeometry.MFSet.Triangulation`: a compatible choice of PL triangulations of the cells
  of an MF-set.
* `SymplecticGeometry.MFSet.simplicialTriangulation`: the standard triangulation of the standard
  simplicial MF-set.
* `SymplecticGeometry.MFSet.Triangulation.faceIso`: the face identifications of `Y` between the
  triangulated cells.
* `SymplecticGeometry.MFSet.Triangulation.IsOrdered`: the equivalences of vertices that realize
  them are strictly monotone on simplices.
* `SymplecticGeometry.MFSet.Triangulation.subdivision`: the barycentric subdivision of a
  triangulation.
* `SymplecticGeometry.MFSet.Triangulation.IsSubdividedOn`: on the cell of each `f.map n`, for
  `f : MFSet.simplicial ⟶ Y`, the triangulation is the barycentric subdivision of the standard
  `n`-simplex, carried by `f.iso n`.

## Main results

* `SymplecticGeometry.MFSet.Triangulation.faceIso_apply_coe`,
  `SymplecticGeometry.MFSet.Triangulation.inv_faceIso_apply_coe`: the face identifications of the
  triangulated cells, and their inverses, map points as those of `Y` do.
* `SymplecticGeometry.MFSet.Triangulation.faceIso_top`,
  `SymplecticGeometry.MFSet.Triangulation.faceIdx_faceIdx`,
  `SymplecticGeometry.MFSet.Triangulation.faceIso_faceIso`: the face identifications of the
  triangulated cells satisfy the axioms of the face identifications of an MF-set.
* `SymplecticGeometry.MFSet.Triangulation.cylinderFaceIntervalIso_top_comp_cylinder_faceIso`,
  `SymplecticGeometry.MFSet.Triangulation.cylinder_face_comp_cylinder_faceIso`: the same two
  axioms for the cylinders of the face identifications (`SymplecticGeometry.PLCell.Iso.cylinder`).
* `SymplecticGeometry.MFSet.Triangulation.ext`: a triangulation is determined by its PL
  triangulations of the cells.
* `SymplecticGeometry.MFSet.Triangulation.subdivision_cellIso`,
  `SymplecticGeometry.MFSet.Triangulation.subdivision_faceIso`: the isomorphisms to the cells of
  the subdivision are those of the triangulation followed by `subdivisionIso`, and its face
  identifications are the subdivisions of those of the triangulation, after `subdivisionFaceIso`.
* `SymplecticGeometry.MFSet.Triangulation.isOrdered_subdivision`: the subdivision of a
  triangulation is ordered.
* `SymplecticGeometry.MFSet.isOrdered_simplicialTriangulation`: the standard triangulation of
  the standard simplicial MF-set is ordered.
* `SymplecticGeometry.MFSet.exists_isChainStratified_boundaryPLTriangulation_restrictsTo`: the
  triangulations of the proper faces of a cell glue to a chain-stratified PL triangulation of its
  boundary that restricts to each of them.
* `SymplecticGeometry.MFSet.exists_isChainStratified_realizes_faceIso_of_isCollared`: a collared
  cell has a chain-stratified PL triangulation on whose proper faces the face identifications are
  realized by equivalences of vertices with the given triangulations of the other cells.
* `SymplecticGeometry.MFSet.HasCollaredCells.exists_triangulation`: an MF-set with collared cells
  has a triangulation with chain-stratified PL triangulations that extends one given on the image
  of a morphism injective on indices.
* `SymplecticGeometry.MFSet.IsSaturated.exists_triangulation`: a saturated MF-set has a
  triangulation with chain-stratified PL triangulations that, on the image of a morphism from
  the standard simplicial MF-set, is the barycentric subdivision of the standard simplices.
* `SymplecticGeometry.MFSet.HasCollaredCells.exists_triangulation_isOrdered`: an MF-set with
  collared cells has an ordered triangulation.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u

namespace MFSet

variable {Y : MFSet.{u}}

/-- The face identification `Y.faceIso i s` read between triangulated cells, for a PL
triangulation `S` of the cell `Y.cell i` and a PL triangulation `T` of the cell
`Y.cell (Y.faceIdx i s)`: the isomorphism `S.toPLCellFaceIso s` from the face of `S.toPLCell` at
`s` to that of `Y.cell i`, then `Y.faceIso i s`, then `T.isoToPLCell`. Its map of points is that
of `Y.faceIso i s` (`MFSet.triangulatedFaceIso_apply`). -/
def triangulatedFaceIso {i : Y.ι} (s : (Y.cell i).Idx) (S : (Y.cell i).PLTriangulation)
    (T : (Y.cell (Y.faceIdx i s)).PLTriangulation) : S.toPLCell.face s ⟶ T.toPLCell :=
  S.toPLCellFaceIso s ≫ Y.faceIso i s ≫ T.isoToPLCell

theorem triangulatedFaceIso_def {i : Y.ι} (s : (Y.cell i).Idx) (S : (Y.cell i).PLTriangulation)
    (T : (Y.cell (Y.faceIdx i s)).PLTriangulation) :
    triangulatedFaceIso s S T = S.toPLCellFaceIso s ≫ Y.faceIso i s ≫ T.isoToPLCell :=
  (rfl)

/-- The face identifications between triangulated cells map a point of a face as the face
identification of `Y` does. -/
theorem triangulatedFaceIso_apply {i : Y.ι} (s : (Y.cell i).Idx) (S : (Y.cell i).PLTriangulation)
    (T : (Y.cell (Y.faceIdx i s)).PLTriangulation) (x : S.toPLCell.face s) :
    (triangulatedFaceIso s S T x : Y.cell (Y.faceIdx i s)) =
      Y.faceIso i s ⟨x.val, x.property⟩ := by
  rw [triangulatedFaceIso_def, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    PLCell.PLTriangulation.isoToPLCell_apply]
  exact congrArg (ConcreteCategory.hom (Y.faceIso i s))
    (Subtype.ext (S.toPLCellFaceIso_apply_coe s x))

/-- A **triangulation of an MF-set** `Y`: for each index `i`, a PL triangulation of the cell
`Y.cell i`, and for each stratum `s` of it an equivalence of the vertices of the triangulation of
the face at `s` with those of the triangulation of the cell `Y.faceIdx i s` that realizes the
face identification `Y.faceIso i s`: the barycentric coordinates of the image of a point are
those of the point, pushed forward along the equivalence. The face identifications are thus
simplicial isomorphisms of the triangulated cells. -/
structure Triangulation (Y : MFSet.{u}) where
  /-- The PL triangulation of each cell. -/
  plTriangulation : (i : Y.ι) → (Y.cell i).PLTriangulation
  /-- The equivalence of vertices that realizes each face identification. -/
  vertexEquiv : (i : Y.ι) → (s : (Y.cell i).Idx) →
    ((plTriangulation i).toPLCell.face s).triangulation.ι ≃
      (plTriangulation (Y.faceIdx i s)).toPLCell.triangulation.ι
  /-- The equivalence `vertexEquiv i s` realizes the face identification at `s`. -/
  realizes_faceIso : ∀ i s, ((plTriangulation i).toPLCell.face s).triangulation.Realizes
    (plTriangulation (Y.faceIdx i s)).toPLCell.triangulation (vertexEquiv i s)
    (triangulatedFaceIso s (plTriangulation i) (plTriangulation (Y.faceIdx i s)))

namespace Triangulation

variable (τ : Y.Triangulation)

/-- The cell `Y.cell i` with the PL triangulation that `τ` chooses for it. -/
abbrev cell (i : Y.ι) : PLCell.{u} :=
  (τ.plTriangulation i).toPLCell

/-- The isomorphism from the cell `Y.cell i` to the triangulated cell `τ.cell i`, whose map is
the identity. -/
abbrev cellIso (i : Y.ι) : Y.cell i ⟶ τ.cell i :=
  (τ.plTriangulation i).isoToPLCell

section CellMap

variable {X : Type*} [TopologicalSpace X]

/-- A continuous map on the cell `Y.cell i`, read on the triangulated cell `τ.cell i` through
the inverse of `τ.cellIso i`. -/
def cellMap (i : Y.ι) (x : C(Y.cell i, X)) : C(τ.cell i, X) :=
  x.comp (ContinuousMap.ofClass (ConcreteCategory.hom (inv (τ.cellIso i))))

/-- A continuous map on `Y.cell i`, read on the triangulated cell `τ.cell i`, takes the values of
the map. -/
@[simp↓]
theorem cellMap_apply (i : Y.ι) (x : C(Y.cell i, X)) (p : τ.cell i) : τ.cellMap i x p = x p := by
  rw [cellMap, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass]
  exact congrArg x (PLCell.PLTriangulation.inv_isoToPLCell_apply (τ.plTriangulation i) p)

end CellMap

/-- The face identification `Y.faceIso i s`, read between the triangulated cells of `τ`. The
field `realizes_faceIso` of `τ` says that `τ.vertexEquiv i s` realizes it
(`OrderedTriangulation.Realizes`), as `PLCell.Iso.cylinder` asks. -/
abbrev faceIso (i : Y.ι) (s : (Y.cell i).Idx) : (τ.cell i).face s ⟶ τ.cell (Y.faceIdx i s) :=
  triangulatedFaceIso s (τ.plTriangulation i) (τ.plTriangulation (Y.faceIdx i s))

/-- The face identifications between the triangulated cells of `τ` map points as those of `Y`
do. -/
theorem faceIso_apply_coe (i : Y.ι) (s : (Y.cell i).Idx) (x : (τ.cell i).face s) :
    (τ.faceIso i s x : Y.cell (Y.faceIdx i s)) = Y.faceIso i s ⟨x.val, x.property⟩ :=
  triangulatedFaceIso_apply s _ _ x

/-- The inverse of the face identification `τ.faceIso i s` maps a point of the triangulated cell
of `Y.faceIdx i s` as the inverse of the face identification of `Y` does. -/
theorem inv_faceIso_apply_coe (i : Y.ι) (s : (Y.cell i).Idx) (x : τ.cell (Y.faceIdx i s)) :
    (inv (τ.faceIso i s) x).val = (inv (Y.faceIso i s) x).val := by
  have h := τ.faceIso_apply_coe i s (inv (τ.faceIso i s) x)
  rw [IsIso.inv_hom_id_apply] at h
  exact congrArg Subtype.val ((IsIso.hom_inv_id_apply (Y.faceIso i s) _).symm.trans
    (congrArg (inv (Y.faceIso i s)) h.symm))

/-- The face identification `τ.faceIso i s` maps a point of the face of `τ.cell i` at `s` to the
image under `Y.faceIso i s` of the same point, read in the face of `Y.cell i` at `s` through
`PLCell.PLTriangulation.toPLCellFaceIso`. -/
theorem faceIso_apply_coe_eq_faceIso_toPLCellFaceIso (i : Y.ι) (s : (Y.cell i).Idx)
    (x : (τ.cell i).face s) :
    (τ.faceIso i s x : Y.cell (Y.faceIdx i s)) =
      Y.faceIso i s ((τ.plTriangulation i).toPLCellFaceIso s x) :=
  (τ.faceIso_apply_coe i s x).trans
    (congrArg _ (Subtype.ext (PLCell.PLTriangulation.toPLCellFaceIso_apply_coe _ _ _).symm))

/-- A triangulation of an MF-set is determined by its PL triangulations of the cells: the
equivalences of vertices are then fixed, since only one map of vertices realizes a face
identification (`SymplecticGeometry.PLCell.Iso.vertexMap_unique`). -/
@[ext]
theorem ext {τ τ' : Y.Triangulation} (h : τ.plTriangulation = τ'.plTriangulation) : τ = τ' := by
  cases τ with | mk T e he
  cases τ' with | mk T' e' he'
  obtain rfl : T = T' := h
  obtain rfl : e = e' := funext fun i => funext fun s => Equiv.ext fun v => DFunLike.congr_fun
    (PLCell.Iso.vertexMap_unique (φ := (e i s).toEmbedding) (ψ := (e' i s).toEmbedding)
      (triangulatedFaceIso s (T i) (T (Y.faceIdx i s))) (he i s) (he' i s)) v
  rfl

/-! ### The face axioms for the face identifications of a triangulation -/

/-- The face identification of `τ` at `s` is the isomorphism from the face of `τ.cell i` to that
of `Y.cell i`, then `Y.faceIso i s`, then `τ.cellIso`. -/
theorem faceIso_def (i : Y.ι) (s : (Y.cell i).Idx) :
    τ.faceIso i s =
      (τ.plTriangulation i).toPLCellFaceIso s ≫ Y.faceIso i s ≫ τ.cellIso (Y.faceIdx i s) :=
  (rfl)

/-- The cast `eqToHom` between the triangulated cells at equal indices maps a point as the cast
between the cells of `Y` does. -/
theorem eqToHom_cell_apply {j j' : Y.ι} (h : j = j') (x : τ.cell j) :
    (eqToHom (congrArg τ.cell h) x : Y.cell j') = eqToHom (congrArg Y.cell h) x := by
  subst h
  simp

/-- The face identification of the triangulated cells at the greatest stratum is
`PLCell.faceTopIso`, followed by the cast along `Y.faceIdx i ⊤ = i`: the axiom
`MFSet.faceIso_top` for the face identifications of `τ`. -/
theorem faceIso_top (i : Y.ι) :
    τ.faceIso i ⊤ = (τ.cell i).faceTopIso ≫ eqToHom (congrArg τ.cell (Y.faceIdx_top i).symm) := by
  rw [faceIso_def, Y.faceIso_top, Category.assoc,
    ← eqToHom_naturality τ.cellIso (Y.faceIdx_top i).symm,
    ← Category.assoc, ← Category.assoc]
  congr 1
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  simp [PLCell.coe_faceTopIso]

/-- The face identification of the triangulated cells at `s` maps the strata as the face
identification of `Y` at `s` does, through the isomorphism from the face of `τ.cell i` to that of
`Y.cell i`, which keeps the strata (`PLTriangulation.toPLCellFaceIso_idxIso_apply_coe`). -/
theorem faceIso_idxIso_apply (i : Y.ι) (s : (Y.cell i).Idx) (t : ((τ.cell i).face s).Idx) :
    PLCell.Iso.idxIso (τ.faceIso i s) t = PLCell.Iso.idxIso (Y.faceIso i s)
      (PLCell.Iso.idxIso ((τ.plTriangulation i).toPLCellFaceIso s) t) := by
  rw [faceIso_def, PLCell.comp_idxIso, PLCell.comp_idxIso, OrderIso.trans_apply,
    OrderIso.trans_apply, PLCell.PLTriangulation.isoToPLCell_idxIso_apply]

/-- The face index, at the image under `τ.faceIso i s` of a stratum `t` of the face at `s`, of
the face index at `s` is the face index at `t`: the axiom `MFSet.faceIdx_faceIdx` read through
the face identifications of `τ`. -/
theorem faceIdx_faceIdx (i : Y.ι) (s : (Y.cell i).Idx) (t : ((τ.cell i).face s).Idx) :
    Y.faceIdx (Y.faceIdx i s) (PLCell.Iso.idxIso (τ.faceIso i s) t) = Y.faceIdx i t.val := by
  rw [faceIso_idxIso_apply, Y.faceIdx_faceIdx,
    PLCell.PLTriangulation.toPLCellFaceIso_idxIso_apply_coe]

/-- The strict transitivity of the face identifications of the triangulated cells: the
identification at the image of `t` of the face at `s`, after the face at `t` of the
identification at `s`, is the identification at `t.val` after `PLCell.faceFaceIso`, followed by
the cast along the equality of indices `τ.faceIdx_faceIdx i s t`: the axiom
`MFSet.faceIso_faceIso` for the face identifications of `τ`. -/
theorem faceIso_faceIso (i : Y.ι) (s : (Y.cell i).Idx) (t : ((τ.cell i).face s).Idx) :
    PLCell.Iso.face (τ.faceIso i s) t ≫
        τ.faceIso (Y.faceIdx i s) (PLCell.Iso.idxIso (τ.faceIso i s) t) ≫
        eqToHom (congrArg τ.cell (τ.faceIdx_faceIdx i s t)) =
      (τ.cell i).faceFaceIso s t ≫ τ.faceIso i t.val := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  -- Read `t` and `x` in the face of `Y.cell i`, and apply the axiom of `Y` there.
  let t' : ((Y.cell i).face s).Idx := ⟨t.val, t.property⟩
  let x' : ((Y.cell i).face s).face t' := ⟨⟨x.val.val, x.val.property⟩, x.property⟩
  have hu : PLCell.Iso.idxIso (Y.faceIso i s) t' = PLCell.Iso.idxIso (τ.faceIso i s) t := by
    rw [faceIso_idxIso_apply]
    exact congrArg _ (Subtype.ext
      (PLCell.PLTriangulation.toPLCellFaceIso_idxIso_apply_coe _ _ t).symm)
  rw [τ.eqToHom_cell_apply (τ.faceIdx_faceIdx i s t), faceIso_apply_coe, faceIso_apply_coe]
  refine Y.faceIso_faceIso_apply_of_eq x' hu rfl (τ.faceIdx_faceIdx i s t) _ ?_ _ ?_
  · rw [PLCell.Iso.face_apply_coe, faceIso_apply_coe]
  · exact (τ.cell i).faceFaceIso_apply_coe s t x

/-! ### The face axioms for the cylinders of the face identifications

The cylinders of the face identifications of `τ`, realized by the equivalences of vertices
`τ.vertexEquiv`, satisfy the same two axioms, through the cylinders of `PLCell.faceTopIso` and of
`PLCell.faceFaceIso`. -/

/-- The cylinder of the face identification of `τ` at the greatest stratum is the cylinder of
`PLCell.faceTopIso`, followed by the cast along `Y.faceIdx i ⊤ = i`. -/
theorem cylinder_faceIso_top (i : Y.ι) :
    PLCell.Iso.cylinder (τ.faceIso i ⊤) (τ.vertexEquiv i ⊤) (τ.realizes_faceIso i ⊤) =
      PLCell.Iso.cylinder (τ.cell i).faceTopIso (τ.cell i).faceTopVertexEquiv
          (τ.cell i).realizes_faceTopVertexEquiv ≫
        eqToHom (congrArg PLCell.cylinder (congrArg τ.cell (Y.faceIdx_top i).symm)) := by
  rw [← PLCell.Iso.cylinder_eqToHom, ← PLCell.Iso.cylinder_comp]
  exact PLCell.Iso.cylinder_congr (τ.faceIso_top i) _ _ _ _

/-- The cylinder of the face identification of `τ` at the greatest stratum, read through the
identification `PLCell.cylinderFaceIntervalIso` of the face of the cylinder at `interval ⊤` with
the cylinder of the face at `⊤`, is `PLCell.faceTopIso` of the cylinder, followed by the cast
along `Y.faceIdx i ⊤ = i`: the axiom `MFSet.faceIso_top` for the cylinders of the cells of `τ` at
their faces `interval ⊤`. -/
theorem cylinderFaceIntervalIso_top_comp_cylinder_faceIso (i : Y.ι) :
    (τ.cell i).cylinderFaceIntervalIso ⊤ ≫
        PLCell.Iso.cylinder (τ.faceIso i ⊤) (τ.vertexEquiv i ⊤) (τ.realizes_faceIso i ⊤) =
      (τ.cell i).cylinder.faceTopIso ≫
        eqToHom (congrArg PLCell.cylinder (congrArg τ.cell (Y.faceIdx_top i).symm)) := by
  rw [cylinder_faceIso_top, ← Category.assoc,
    PLCell.cylinderFaceIntervalIso_top_comp_cylinder_faceTopIso]
  -- The two sides differ only in the type of the domain, the face of the cylinder at `⊤` or at
  -- `interval ⊤`, which are equal by definition (`PLCell.CylinderIdx.top_eq_interval`).
  rfl

/-- The strict transitivity of the cylinders of the face identifications of `τ`: the cylinder of
the face at `t` of the identification at `s`, followed by the cylinder of the identification at
the image of `t` and the cast along `τ.faceIdx_faceIdx i s t`, is the cylinder of
`PLCell.faceFaceIso` followed by the cylinder of the identification at `t.val`. -/
theorem cylinder_face_comp_cylinder_faceIso (i : Y.ι) (s : (Y.cell i).Idx)
    (t : ((τ.cell i).face s).Idx) :
    PLCell.Iso.cylinder (PLCell.Iso.face (τ.faceIso i s) t)
          (PLCell.Iso.faceVertexEquiv (τ.faceIso i s) (τ.vertexEquiv i s)
            (τ.realizes_faceIso i s) t)
          (PLCell.Iso.realizes_face (τ.faceIso i s) (τ.vertexEquiv i s)
            (τ.realizes_faceIso i s) t) ≫
        PLCell.Iso.cylinder (τ.faceIso (Y.faceIdx i s) (PLCell.Iso.idxIso (τ.faceIso i s) t))
          (τ.vertexEquiv (Y.faceIdx i s) (PLCell.Iso.idxIso (τ.faceIso i s) t))
          (τ.realizes_faceIso (Y.faceIdx i s) (PLCell.Iso.idxIso (τ.faceIso i s) t)) ≫
        eqToHom (congrArg PLCell.cylinder (congrArg τ.cell (τ.faceIdx_faceIdx i s t))) =
      (τ.cell i).cylinderFaceFaceIso s t ≫
        PLCell.Iso.cylinder (τ.faceIso i t.val) (τ.vertexEquiv i t.val)
          (τ.realizes_faceIso i t.val) := by
  rw [← PLCell.Iso.cylinder_eqToHom, ← PLCell.Iso.cylinder_comp, ← PLCell.Iso.cylinder_comp,
    PLCell.cylinderFaceFaceIso_def, ← PLCell.Iso.cylinder_comp]
  exact PLCell.Iso.cylinder_congr (τ.faceIso_faceIso i s t) _ _ _ _

open PLCell PLCell.CylinderIdx TauCeti.SetLike in
/-- The face at `s × Δ¹` of the cylinder on the triangulated cell `τ.cell i`, identified with the
cylinder on `τ.cell (Y.faceIdx i s)` by `PLCell.cylinderFaceIntervalIso` and the cylinder of
`τ.faceIso i s`, sends the stratum `ρ × {1}` to the end `1` at the image under `τ.faceIso i s` of
`ρ` read in the face at `s`. -/
theorem cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne (i : Y.ι)
    {s : (τ.cell i).Idx} (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s)
    (ht : t.val = atOne ρ) :
    (cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).idxIso t =
      atOne (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
        (facePreimage ρ.val (atOne_le_interval_iff.mp hc))) := by
  rw [comp_idxIso, OrderIso.trans_apply]
  obtain ⟨c, hc'⟩ := t
  subst ht
  exact (congrArg _ (cylinderFaceIntervalIso_idxIso_apply_atOne hc)).trans
    (Iso.cylinder_idxIso_atOne _ _ _ _)

open PLCell PLCell.CylinderIdx in
/-- The point of the face of `Y.cell i` at `s` below a point of the face `s × Δ¹` of the cylinder
on the triangulated cell `τ.cell i`: its first coordinate, read in the face of `Y.cell i` through
`PLCell.cylinderFaceIntervalIso` and `PLCell.PLTriangulation.toPLCellFaceIso`. -/
def cylinderFaceIntervalFst (i : Y.ι) (s : (Y.cell i).Idx)
    (p : (τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)) : (Y.cell i).face s :=
  (τ.plTriangulation i).toPLCellFaceIso s (cylinderFaceIntervalIso (τ.cell i) s p).1

open PLCell PLCell.CylinderIdx in
theorem cylinderFaceIntervalFst_def (i : Y.ι) (s : (Y.cell i).Idx)
    (p : (τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)) :
    τ.cylinderFaceIntervalFst i s p =
      (τ.plTriangulation i).toPLCellFaceIso s (cylinderFaceIntervalIso (τ.cell i) s p).1 :=
  (rfl)

open PLCell PLCell.CylinderIdx in
/-- The point below a point `p` of the face `s × Δ¹` of the cylinder on `τ.cell i` is the first
coordinate of `p`. -/
@[simp]
theorem cylinderFaceIntervalFst_coe (i : Y.ι) (s : (Y.cell i).Idx)
    (p : (τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)) :
    (τ.cylinderFaceIntervalFst i s p).val = p.val.1 := by
  rw [cylinderFaceIntervalFst_def, PLCell.PLTriangulation.toPLCellFaceIso_apply_coe,
    cylinderFaceIntervalIso_apply_fst_coe]

open PLCell PLCell.CylinderIdx in
/-- The projection from the face `s × Δ¹` of the cylinder on `τ.cell i` to the face of `Y.cell i`
at `s` is piecewise linear. -/
theorem isPLMap_cylinderFaceIntervalFst (i : Y.ι) (s : (Y.cell i).Idx) :
    ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).triangulation.IsPLMap
      ((Y.cell i).face s).triangulation (τ.cylinderFaceIntervalFst i s) :=
  (Iso.isPLMap _).comp ((isPLMap_cylinder_fst _).comp (Iso.isPLMap _))

/-- A triangulation of an MF-set is **ordered** when each equivalence of vertices that realizes a
face identification is strictly monotone on every simplex of the triangulation of the face. -/
def IsOrdered : Prop :=
  ∀ (i : Y.ι) (s : (Y.cell i).Idx) ⦃σ : Finset ((τ.cell i).face s).triangulation.ι⦄,
    σ ∈ ((τ.cell i).face s).triangulation.K → StrictMonoOn (τ.vertexEquiv i s) σ

theorem isOrdered_def :
    τ.IsOrdered ↔ ∀ (i : Y.ι) (s : (Y.cell i).Idx) ⦃σ : Finset ((τ.cell i).face s).triangulation.ι⦄,
      σ ∈ ((τ.cell i).face s).triangulation.K → StrictMonoOn (τ.vertexEquiv i s) σ :=
  Iff.rfl

/-! ### The subdivision of a triangulation -/

/-- The PL triangulation of `Y.cell i` by the barycentric subdivision of the triangulation that
`τ` chooses: the cell it triangulates is `(τ.cell i).subdivision`
(`SymplecticGeometry.MFSet.Triangulation.subdivisionPLTriangulation_toPLCell`). -/
@[expose]
def subdivisionPLTriangulation (i : Y.ι) : (Y.cell i).PLTriangulation :=
  (τ.plTriangulation i).trans
    (PLCell.PLTriangulation.ofRetriangulation (τ.cell i).subdivisionRetriangulation)

/-- The cell triangulated by `τ.subdivisionPLTriangulation i` is the subdivision of `τ.cell i`. -/
theorem subdivisionPLTriangulation_toPLCell (i : Y.ι) :
    (τ.subdivisionPLTriangulation i).toPLCell = (τ.cell i).subdivision :=
  (rfl)

/-- The face identifications of the subdivision of `τ`, read between the subdivided cells, map a
point of the face of a subdivided cell as `subdivisionFaceIso`, followed by the subdivision of the
face identification of `τ`. -/
theorem triangulatedFaceIso_subdivisionPLTriangulation_apply (i : Y.ι) (s : (Y.cell i).Idx)
    (x : (τ.cell i).subdivision.face s) :
    (triangulatedFaceIso s (τ.subdivisionPLTriangulation i)
        (τ.subdivisionPLTriangulation (Y.faceIdx i s)) x :
        (τ.cell (Y.faceIdx i s)).subdivision) =
      PLCell.Iso.subdivision (τ.faceIso i s) ((τ.cell i).subdivisionFaceIso s x) :=
  (triangulatedFaceIso_apply s _ _ x).trans <|
    (congrArg (ConcreteCategory.hom (Y.faceIso i s))
      (Subtype.ext (PLCell.subdivisionFaceIso_apply_coe x).symm)).trans <|
        (faceIso_apply_coe τ i s _).symm.trans
          (PLCell.Iso.subdivision_apply_of_subdivision _ _).symm

/-- The **subdivision of a triangulation** `τ` of an MF-set: each cell is triangulated by the
barycentric subdivision of the triangulation that `τ` chooses (`PLCell.subdivision`). The face
identification at `s` is realized by the equivalence of the vertices of the face of the subdivided
cell with those of the subdivision of the face (`PLCell.subdivisionFaceVertexEquiv`), followed by
the equivalence of the vertices of the subdivisions that `τ.vertexEquiv i s` gives
(`PLCell.Iso.subdivisionVertexEquiv`). -/
@[expose]
def subdivision : Y.Triangulation where
  plTriangulation := τ.subdivisionPLTriangulation
  vertexEquiv i s := ((τ.cell i).subdivisionFaceVertexEquiv s).trans
    (PLCell.Iso.subdivisionVertexEquiv (τ.faceIso i s) (τ.vertexEquiv i s)
      (τ.realizes_faceIso i s))
  realizes_faceIso i s :=
    (funext (τ.triangulatedFaceIso_subdivisionPLTriangulation_apply i s)).symm ▸
      (PLCell.Iso.realizes_subdivision _ _ _).comp PLCell.realizes_subdivisionFaceIso

@[simp]
theorem subdivision_plTriangulation (i : Y.ι) :
    τ.subdivision.plTriangulation i = τ.subdivisionPLTriangulation i :=
  (rfl)

/-- The cell triangulated by the subdivision of `τ` at `i` is the subdivision of `τ.cell i`. -/
theorem subdivision_cell (i : Y.ι) : τ.subdivision.cell i = (τ.cell i).subdivision :=
  (rfl)

/-- The isomorphism from `Y.cell i` to the cell triangulated by the subdivision of `τ` is the
isomorphism to `τ.cell i`, followed by the isomorphism from `τ.cell i` to its subdivision. -/
theorem subdivision_cellIso (i : Y.ι) :
    τ.subdivision.cellIso i = τ.cellIso i ≫ (τ.cell i).subdivisionIso :=
  (PLCell.PLTriangulation.isoToPLCell_trans _ _).trans (by rw [PLCell.subdivisionIso_def])

/-- The equivalence of vertices that realizes a face identification of the subdivision of `τ` is
`subdivisionFaceVertexEquiv`, followed by the subdivision of that of `τ`. -/
theorem subdivision_vertexEquiv (i : Y.ι) (s : (Y.cell i).Idx) :
    τ.subdivision.vertexEquiv i s = ((τ.cell i).subdivisionFaceVertexEquiv s).trans
      (PLCell.Iso.subdivisionVertexEquiv (τ.faceIso i s) (τ.vertexEquiv i s)
        (τ.realizes_faceIso i s)) :=
  (rfl)

/-- The face identifications of the subdivision of `τ` are the isomorphisms from the face of a
subdivided cell to the subdivision of the face, followed by the subdivisions of the face
identifications of `τ`. -/
theorem subdivision_faceIso (i : Y.ι) (s : (Y.cell i).Idx) :
    τ.subdivision.faceIso i s =
      (τ.cell i).subdivisionFaceIso s ≫ PLCell.Iso.subdivision (τ.faceIso i s) :=
  ConcreteCategory.hom_ext _ _ fun x =>
    (τ.triangulatedFaceIso_subdivisionPLTriangulation_apply i s x).trans
      (ConcreteCategory.comp_apply _ _ x).symm

/-- **The subdivision of a triangulation is ordered.** Along a simplex of a subdivided cell the
vertices are ordered by decreasing rank, and both `subdivisionFaceVertexEquiv` and the
equivalences of vertices of subdivisions keep ranks and simplices. -/
theorem isOrdered_subdivision : τ.subdivision.IsOrdered := by
  intro i s σ hσ
  have hτ : σ.map ((τ.cell i).subdivisionFaceVertexEquiv s).toEmbedding ∈
      ((τ.cell i).face s).subdivision.triangulation.K :=
    ((τ.cell i).face s).subdivision.subcomplex_le _
      (((τ.cell i).map_subdivisionFaceVertexEquiv_mem_subcomplex_iff ⊤ σ).mpr
        (((τ.cell i).subdivision.face s).subcomplex_top.ge hσ))
  exact (PLCell.Iso.strictMonoOn_subdivisionVertexEquiv _ _ _ hτ).comp
    ((τ.cell i).strictMonoOn_subdivisionFaceVertexEquiv hσ)
    fun _ hv => Finset.mem_map_of_mem _ hv

end Triangulation

/-! ### Gluing the triangulations of the proper faces of a cell -/

/-- **A chain-stratified PL triangulation of the boundary of a cell of an MF-set from those of
its proper faces.** Let `P j` be a PL triangulation of the cell `Y.cell j` for each index `j`,
and fix an index `i`. Suppose that for each proper stratum `s` of `Y.cell i` the triangulation
`P (Y.faceIdx i s)` is chain-stratified, and that each of its face identifications at a proper
stratum `u` is realized by an equivalence of vertices, as in the field
`MFSet.Triangulation.realizes_faceIso`. Carry `P (Y.faceIdx i s)` to the face of
`Y.cell i` at `s` along the inverse of `Y.faceIso i s`. Then some chain-stratified PL
triangulation `B` of the boundary of `Y.cell i` restricts to these triangulations of the faces:
for each proper stratum `s`, an equivalence of vertices carries the complex of the triangulation
of the face at `s` onto the subcomplex of `s` in `B`, and keeps points.

This is `PLCell.BoundaryPLTriangulation.exists_isChainStratified_restrictsTo`. Its compatibility
hypothesis, at strata `t < ⊤` of the face at `s`, follows from the realization of the face
identification of `Y.cell (Y.faceIdx i s)` at `(Y.faceIso i s).idxIso t` and from the axioms
`MFSet.faceIdx_faceIdx` and `MFSet.faceIso_faceIso`, since transport commutes with restriction to
faces (`PLCell.PLTriangulation.map_face`). -/
theorem exists_isChainStratified_boundaryPLTriangulation_restrictsTo
    (P : (j : Y.ι) → (Y.cell j).PLTriangulation) (i : Y.ι)
    (hP : ∀ s < ⊤, (P (Y.faceIdx i s)).IsChainStratified)
    (hv : ∀ s < ⊤, ∀ u < ⊤,
      OrderedTriangulation.IsVertexRealized ((P (Y.faceIdx i s)).toPLCell.face u).triangulation
        (P (Y.faceIdx (Y.faceIdx i s) u)).toPLCell.triangulation
        (triangulatedFaceIso u (P (Y.faceIdx i s)) (P (Y.faceIdx (Y.faceIdx i s) u)))) :
    ∃ B : (Y.cell i).BoundaryPLTriangulation, B.IsChainStratified ∧
      (PLCell.BoundaryPLTriangulation.equivLowerSetIio B).RestrictsTo
        fun s => (P (Y.faceIdx i s)).map (inv (Y.faceIso i s)) := by
  refine PLCell.BoundaryPLTriangulation.exists_isChainStratified_restrictsTo
    (fun s hs => (PLCell.PLTriangulation.isChainStratified_map_iff _ _).mpr (hP s hs))
    fun s hs t ht => ?_
  set φ := Y.faceIso i s
  set Q := P (Y.faceIdx i s)
  obtain ⟨u, rfl⟩ := (PLCell.Iso.idxIso (inv φ)).surjective t
  set t' := PLCell.Iso.idxIso (inv φ) u
  set u' := PLCell.Iso.idxIso φ t'
  have huu : u = u' := by
    simp only [u', t', PLCell.inv_idxIso, OrderIso.apply_symm_apply]
  have hu' : u' < ⊤ := by
    rw [← (PLCell.Iso.idxIso φ).map_top]
    exact (PLCell.Iso.idxIso φ).lt_iff_lt.mpr ht
  -- On points, `(Y.cell i).faceFaceIso s t'` is the inverse of the face of `inv φ` at `u`, the
  -- cast from the face of `Q.toPLCell` at `u` to that at `u'`, the face identification at `u'`
  -- of `hv`, the cast along `MFSet.faceIdx_faceIdx`, and the inverse of `Y.faceIso i t'`: this
  -- is the axiom `MFSet.faceIso_faceIso` on points (`MFSet.faceIso_faceIso_apply_of_eq`).
  have hfun : ⇑((Y.cell i).faceFaceIso s t') =
      ⇑(inv (Y.faceIso i t'.val)) ∘ ⇑(eqToHom (congrArg Y.cell (Y.faceIdx_faceIdx i s t'))) ∘
        ⇑(triangulatedFaceIso u' Q (P (Y.faceIdx (Y.faceIdx i s) u'))) ∘
          ⇑(eqToHom (congrArg Q.toPLCell.face huu)) ∘ ⇑(inv (PLCell.Iso.face (inv φ) u)) := by
    funext x
    refine (IsIso.hom_inv_id_apply (Y.faceIso i t'.val) _).symm.trans (congrArg _ ?_)
    simp only [Function.comp_apply, triangulatedFaceIso_apply]
    refine (Y.faceIso_faceIso_apply_of_eq x rfl rfl (Y.faceIdx_faceIdx i s t') _ ?_ _
      ((Y.cell i).faceFaceIso_apply_coe s t' x)).symm
    exact (PLCell.eqToHom_face_apply_coe (X := Q.toPLCell) huu _).trans
      (by rw [PLCell.Iso.inv_face_apply_coe, IsIso.inv_inv])
  -- The target `(Q.face u).triangulation` of the `isVertexRealized_face_map` step at `u` is, by
  -- the definition of `PLTriangulation.face`, the source of the cast from the face of
  -- `Q.toPLCell` at `u` to that at `u'`.
  rw [PLCell.PLTriangulation.compatibleOnFace_iff, hfun]
  exact ((P _).isVertexRealized_map (inv (Y.faceIso i t'.val))).comp <|
    (PLCell.Iso.isVertexRealized_eqToHom Y.cell (fun j => (P j).triangulation)
      (Y.faceIdx_faceIdx i s t')).comp <|
      (hv s hs u' hu').comp <|
        (PLCell.Iso.isVertexRealized_eqToHom Q.toPLCell.face
          (fun v => (Q.toPLCell.face v).triangulation) huu).comp <|
          (Q.isVertexRealized_face_map (inv φ) u).symm fun y => IsIso.inv_hom_id_apply _ y

/-- **Triangulating a collared cell of an MF-set compatibly with its proper faces.** Let `P j` be
a PL triangulation of the cell `Y.cell j` for each index `j`, and let `i` be an index whose cell
is collared. Under the hypotheses of
`MFSet.exists_isChainStratified_boundaryPLTriangulation_restrictsTo` (the `P (Y.faceIdx i s)`
chain-stratified for `s < ⊤`, and their own face identifications at proper strata realized by
equivalences of vertices), some chain-stratified PL triangulation `Q` of `Y.cell i` makes each face
identification `Y.faceIso i s` at a proper stratum `s` simplicial, from the face of `Q` at `s` to
`P (Y.faceIdx i s)`: an equivalence of vertices realizes the isomorphism
`MFSet.triangulatedFaceIso s Q (P (Y.faceIdx i s))`. Only the triangulation of the source is new,
so the triangulations of the other cells are kept.

The triangulations `P (Y.faceIdx i s)`, carried to the faces along the inverses of the
`Y.faceIso i s`, glue to a chain-stratified triangulation of the boundary
(`MFSet.exists_isChainStratified_boundaryPLTriangulation_restrictsTo`), which extends over the
collared cell (`PLCell.IsCollared.exists_isChainStratified_isVertexRealized_face`). The
equivalence of vertices at `s` given there realizes the identity from the face of `Q` to the
transported triangulation, and `Y.faceIso i s` is realized from the transported triangulation to
`P (Y.faceIdx i s)` by the same vertices (`PLCell.PLTriangulation.isVertexRealized_map`). -/
theorem exists_isChainStratified_realizes_faceIso_of_isCollared
    (P : (j : Y.ι) → (Y.cell j).PLTriangulation) (i : Y.ι) (hX : (Y.cell i).IsCollared)
    (hP : ∀ s < ⊤, (P (Y.faceIdx i s)).IsChainStratified)
    (hv : ∀ s < ⊤, ∀ u < ⊤,
      OrderedTriangulation.IsVertexRealized ((P (Y.faceIdx i s)).toPLCell.face u).triangulation
        (P (Y.faceIdx (Y.faceIdx i s) u)).toPLCell.triangulation
        (triangulatedFaceIso u (P (Y.faceIdx i s)) (P (Y.faceIdx (Y.faceIdx i s) u)))) :
    ∃ Q : (Y.cell i).PLTriangulation, Q.IsChainStratified ∧ ∀ s < ⊤,
      OrderedTriangulation.IsVertexRealized (Q.toPLCell.face s).triangulation
        (P (Y.faceIdx i s)).toPLCell.triangulation
        (triangulatedFaceIso s Q (P (Y.faceIdx i s))) := by
  obtain ⟨B, hB, hBT⟩ := exists_isChainStratified_boundaryPLTriangulation_restrictsTo P i hP hv
  obtain ⟨Q, hQ, hQT⟩ := hX.exists_isChainStratified_isVertexRealized_face _ B hB hBT
  refine ⟨Q, hQ, fun s hs => ?_⟩
  -- On points, `triangulatedFaceIso` is the map of `hQT` followed by `Y.faceIso i s`.
  have hfun : ⇑(triangulatedFaceIso s Q (P (Y.faceIdx i s))) =
      ⇑(Y.faceIso i s) ∘ ⇑(Q.toPLCellFaceIso s ≫
        ((P (Y.faceIdx i s)).map (inv (Y.faceIso i s))).isoToPLCell) := by
    funext x
    simp [triangulatedFaceIso_def]
  rw [hfun]
  exact (((P _).isVertexRealized_map (inv (Y.faceIso i s))).symm
    fun y => IsIso.hom_inv_id_apply _ y).comp (hQT s hs)

/-! ### Triangulations of an MF-set with collared cells -/

section Existence

variable {X : MFSet.{u}}

/-- The face identification `Y.faceIso i s`, read between the cells triangulated by `S` and `T`
(`MFSet.triangulatedFaceIso`), is realized by an equivalence of vertices. -/
private def IsRealizedFace {i : Y.ι} (s : (Y.cell i).Idx) (S : (Y.cell i).PLTriangulation)
    (T : (Y.cell (Y.faceIdx i s)).PLTriangulation) : Prop :=
  (S.toPLCell.face s).triangulation.IsVertexRealized T.toPLCell.triangulation
    (triangulatedFaceIso s S T)

/-- The face identification at the greatest stratum is realized for every choice of PL
triangulations: it is the identity on points, and the vertices of the face at `⊤` are those of
the cell (`PLCell.faceTopVertexEquiv`). -/
private theorem isRealizedFace_top (P : (j : Y.ι) → (Y.cell j).PLTriangulation) (i : Y.ι) :
    IsRealizedFace ⊤ (P i) (P (Y.faceIdx i ⊤)) := by
  have hfun : ⇑(triangulatedFaceIso ⊤ (P i) (P (Y.faceIdx i ⊤))) =
      ⇑(eqToHom (congrArg Y.cell (Y.faceIdx_top i).symm)) ∘ ⇑(P i).toPLCell.faceTopIso := by
    funext x
    rw [Function.comp_apply, PLCell.coe_faceTopIso, triangulatedFaceIso_apply, Y.faceIso_top]
    exact (ConcreteCategory.comp_apply (Y.cell i).faceTopIso _ _).trans
      (by rw [PLCell.coe_faceTopIso])
  rw [IsRealizedFace, hfun]
  exact (PLCell.Iso.isVertexRealized_eqToHom Y.cell (fun j => (P j).triangulation)
    (Y.faceIdx_top i).symm).comp (.of_realizes _ (P i).toPLCell.realizes_faceTopVertexEquiv)

/-- If the PL triangulations `P` at the image of a morphism `f : X ⟶ Y` are carried along
`f.iso` from those of a triangulation `σ` of `X`, the face identifications of `Y` at these
indices are realized by equivalences of vertices: up to `f.iso` and the cast along
`f.map_faceIdx`, they are the face identifications of `X`, which `σ` realizes. -/
private theorem isRealizedFace_map (f : X ⟶ Y) (σ : X.Triangulation)
    (P : (j : Y.ι) → (Y.cell j).PLTriangulation)
    (hP : ∀ n, P (f.map n) = (σ.plTriangulation n).map (f.iso n)) (n : X.ι)
    (s : (Y.cell (f.map n)).Idx) :
    IsRealizedFace s (P (f.map n)) (P (Y.faceIdx (f.map n) s)) := by
  obtain ⟨s', rfl⟩ := (f.iso n).idxIso.surjective s
  -- The face identification of `X` at `s'`, carried along `f.iso`, is realized between the
  -- transported triangulations.
  have H : ((P (f.map n)).toPLCell.face ((f.iso n).idxIso s')).triangulation.IsVertexRealized
      (P (f.map (X.faceIdx n s'))).triangulation
      (⇑(f.iso (X.faceIdx n s')) ∘ ⇑(σ.faceIso n s') ∘ ⇑(inv ((f.iso n).face s'))) := by
    rw [hP n, hP (X.faceIdx n s')]
    -- `isVertexRealized_face_map` is stated for the triangulation of `PLTriangulation.face`, and
    -- `σ.realizes_faceIso` for that of the face of `PLTriangulation.toPLCell`: these are equal by
    -- the exposed definition of `PLTriangulation.face`, which `exact` unfolds.
    exact ((σ.plTriangulation (X.faceIdx n s')).isVertexRealized_map _).comp
      ((OrderedTriangulation.IsVertexRealized.of_realizes _ (σ.realizes_faceIso n s')).comp
        (((σ.plTriangulation n).isVertexRealized_face_map (f.iso n) s').symm
          fun y => IsIso.inv_hom_id_apply ((f.iso n).face s') y))
  have hfun : ⇑(triangulatedFaceIso ((f.iso n).idxIso s') (P (f.map n))
        (P (Y.faceIdx (f.map n) ((f.iso n).idxIso s')))) =
      ⇑(eqToHom (congrArg Y.cell (f.map_faceIdx n s'))) ∘
        (⇑(f.iso (X.faceIdx n s')) ∘ ⇑(σ.faceIso n s') ∘ ⇑(inv ((f.iso n).face s'))) := by
    funext x
    set y : (Y.cell (f.map n)).face ((f.iso n).idxIso s') := ⟨x.val, x.property⟩
    have hx := ConcreteCategory.congr_hom (f.inv_face_comp_faceIso n s' =≫
      (f.iso (X.faceIdx n s') ≫ eqToHom (congrArg Y.cell (f.map_faceIdx n s')))) y
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, ConcreteCategory.comp_apply] at hx
    refine (triangulatedFaceIso_apply _ _ _ x).trans (hx.symm.trans ?_)
    exact congrArg (fun a => eqToHom (congrArg Y.cell (f.map_faceIdx n s'))
      (f.iso (X.faceIdx n s') a)) (σ.faceIso_apply_coe n s' _).symm
  rw [IsRealizedFace, hfun]
  exact (PLCell.Iso.isVertexRealized_eqToHom Y.cell (fun j => (P j).triangulation)
    (f.map_faceIdx n s')).comp H

variable (f : X ⟶ Y) (hf : Function.Injective f.map) (σ : X.Triangulation)
  (hY : Y.HasCollaredCells)

open Classical in
/-- The PL triangulations at the start of the induction: at the image of `f`, those of `σ`
carried along `f.iso`, and the triangulation of the cell elsewhere. -/
private noncomputable def initPLTriangulation (j : Y.ι) : (Y.cell j).PLTriangulation :=
  if h : j ∈ Set.range f.map then
    ((σ.plTriangulation ((Equiv.ofInjective f.map hf).symm ⟨j, h⟩)).map (f.iso _)).map
      (eqToHom (congrArg Y.cell (Equiv.apply_ofInjective_symm hf ⟨j, h⟩)))
  else default

/-- The hypotheses of `MFSet.exists_isChainStratified_realizes_faceIso_of_isCollared` at `j`. -/
private def StepHyp (P : (j : Y.ι) → (Y.cell j).PLTriangulation) (j : Y.ι) : Prop :=
  (∀ s < ⊤, (P (Y.faceIdx j s)).IsChainStratified) ∧
    ∀ s < ⊤, ∀ u < ⊤, IsRealizedFace u (P (Y.faceIdx j s)) (P (Y.faceIdx (Y.faceIdx j s) u))

open Classical in
/-- The step of the induction at dimension `k`: an index of dimension `k` outside the image of
`f`, whose proper faces are suitably triangulated, gets the triangulation that
`MFSet.exists_isChainStratified_realizes_faceIso_of_isCollared` gives; the others keep theirs. -/
private noncomputable def stepPLTriangulation (k : ℕ)
    (P : (j : Y.ι) → (Y.cell j).PLTriangulation) (j : Y.ι) : (Y.cell j).PLTriangulation :=
  if h : (Y.cell j).dim ⊤ = k ∧ j ∉ Set.range f.map ∧ StepHyp P j then
    (exists_isChainStratified_realizes_faceIso_of_isCollared P j (hY.isCollared_cell j)
      h.2.2.1 h.2.2.2).choose
  else P j

/-- The PL triangulations after the steps at the dimensions below `k`. The indices that these
steps have dealt with are those of `rangeUnionDimLt f k`. -/
private noncomputable def stage : ℕ → (j : Y.ι) → (Y.cell j).PLTriangulation
  | 0 => initPLTriangulation f hf σ
  | k + 1 => stepPLTriangulation f hY k (stage k)

/-- The PL triangulation `P j` is chain-stratified, and each face identification at `j` is
realized by an equivalence of vertices. -/
private def Good (P : (j : Y.ι) → (Y.cell j).PLTriangulation) (j : Y.ι) : Prop :=
  (P j).IsChainStratified ∧ ∀ s, IsRealizedFace s (P j) (P (Y.faceIdx j s))

variable {f}

private theorem stage_succ_of_mem {k : ℕ} {j : Y.ι} (hj : j ∈ rangeUnionDimLt f k) :
    stage f hf σ hY (k + 1) j = stage f hf σ hY k j := by
  rw [stage, stepPLTriangulation, dite_eq_right]
  rintro ⟨hd, hr, -⟩
  exact ((mem_rangeUnionDimLt_iff f).mp hj).elim hr fun h => h.ne hd

private theorem stage_eq_of_mem {k m : ℕ} (hkm : k ≤ m) {j : Y.ι}
    (hj : j ∈ rangeUnionDimLt f k) : stage f hf σ hY m j = stage f hf σ hY k j := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih => exact (stage_succ_of_mem hf σ hY (rangeUnionDimLt_mono f hkm hj)).trans ih

private theorem stage_map (k : ℕ) (n : X.ι) :
    stage f hf σ hY k (f.map n) = (σ.plTriangulation n).map (f.iso n) := by
  have key : ∀ m (e : f.map m = f.map n), m = n →
      ((σ.plTriangulation m).map (f.iso m)).map (eqToHom (congrArg Y.cell e)) =
        (σ.plTriangulation n).map (f.iso n) := by
    rintro m e rfl
    rw [eqToHom_refl, PLCell.PLTriangulation.map_id]
  rw [stage_eq_of_mem hf σ hY (Nat.zero_le k) (range_subset_rangeUnionDimLt f 0 ⟨n, rfl⟩), stage,
    initPLTriangulation, dite_eq_left ⟨n, rfl⟩]
  exact key _ (Equiv.apply_ofInjective_symm hf _) (Equiv.ofInjective_symm_apply hf n)

/-- After the steps below `k`, the indices of `rangeUnionDimLt f k` are suitably triangulated. -/
private theorem good_stage (hσ : ∀ n, (σ.plTriangulation n).IsChainStratified) :
    ∀ k, ∀ j ∈ rangeUnionDimLt f k, Good (stage f hf σ hY k) j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [rangeUnionDimLt_zero] at hj
    obtain ⟨n, rfl⟩ := hj
    refine ⟨?_, isRealizedFace_map f σ _ (stage_map hf σ hY 0) n⟩
    rw [stage_map hf σ hY]
    exact (PLCell.PLTriangulation.isChainStratified_map_iff _ _).mpr (hσ n)
  | succ k ih =>
    intro j hj
    by_cases ho : j ∈ rangeUnionDimLt f k
    · obtain ⟨h1, h2⟩ := ih j ho
      refine ⟨by rw [stage_succ_of_mem hf σ hY ho]; exact h1, fun s => ?_⟩
      rw [stage_succ_of_mem hf σ hY ho,
        stage_succ_of_mem hf σ hY (faceIdx_mem_rangeUnionDimLt f k j ho s)]
      exact h2 s
    · have hd : (Y.cell j).dim ⊤ = k := by
        rw [rangeUnionDimLt_succ] at hj
        exact hj.resolve_left ho
      have hr : j ∉ Set.range f.map := fun h => ho (range_subset_rangeUnionDimLt f k h)
      have hlow : ∀ s < ⊤, Y.faceIdx j s ∈ rangeUnionDimLt f k := fun s hs =>
        faceIdx_mem_rangeUnionDimLt_of_ne_top f k j hd s hs.ne
      have hH : StepHyp (stage f hf σ hY k) j :=
        ⟨fun s hs => (ih _ (hlow s hs)).1, fun s hs u _ => (ih _ (hlow s hs)).2 u⟩
      have hQ := (exists_isChainStratified_realizes_faceIso_of_isCollared (stage f hf σ hY k) j
        (hY.isCollared_cell j) hH.1 hH.2).choose_spec
      have hj' : stage f hf σ hY (k + 1) j =
          (exists_isChainStratified_realizes_faceIso_of_isCollared (stage f hf σ hY k) j
            (hY.isCollared_cell j) hH.1 hH.2).choose := by
        rw [stage, stepPLTriangulation, dite_eq_left ⟨hd, hr, hH⟩]
      refine ⟨hj' ▸ hQ.1, fun s => ?_⟩
      by_cases hs : s = ⊤
      · subst hs
        exact isRealizedFace_top _ j
      · rw [hj', stage_succ_of_mem hf σ hY (hlow s (lt_top_iff_ne_top.mpr hs))]
        exact hQ.2 s (lt_top_iff_ne_top.mpr hs)

variable (f) in
/-- **A chain-stratified triangulation of an MF-set with collared cells that extends one on the
image of a morphism.** Let `f : X ⟶ Y` be injective on indices, where the cells of `Y` are
collared, and let `σ` be a triangulation of `X` whose PL triangulations are chain-stratified.
Then `Y` has a triangulation `τ` whose PL triangulations are chain-stratified, and which at
`f.map n` is the PL triangulation of `σ` at `n`, carried along `f.iso n`.

The proof is an induction on dimension, as in that of [Pardon2016, Lemma 8.7.7]: at an index
outside the image of `f`, the triangulations already chosen on the proper faces extend over the
collared cell (`MFSet.exists_isChainStratified_realizes_faceIso_of_isCollared`). -/
theorem HasCollaredCells.exists_triangulation (hY : Y.HasCollaredCells)
    (hf : Function.Injective f.map) (σ : X.Triangulation)
    (hσ : ∀ n, (σ.plTriangulation n).IsChainStratified) :
    ∃ τ : Y.Triangulation, (∀ i, (τ.plTriangulation i).IsChainStratified) ∧
      ∀ n, τ.plTriangulation (f.map n) = (σ.plTriangulation n).map (f.iso n) := by
  let P : (j : Y.ι) → (Y.cell j).PLTriangulation :=
    fun j => stage f hf σ hY ((Y.cell j).dim ⊤ + 1) j
  have hP : ∀ j s, P (Y.faceIdx j s) = stage f hf σ hY ((Y.cell j).dim ⊤ + 1) (Y.faceIdx j s) :=
    fun j s => (stage_eq_of_mem hf σ hY (Nat.succ_le_succ (dim_top_faceIdx_le j s))
      (mem_rangeUnionDimLt_dim_add_one f _)).symm
  have hgood : ∀ j, Good P j := fun j => by
    obtain ⟨h1, h2⟩ := good_stage hf σ hY hσ _ j (mem_rangeUnionDimLt_dim_add_one f j)
    refine ⟨h1, fun s => ?_⟩
    rw [hP j s]
    exact h2 s
  choose e he using fun i s => OrderedTriangulation.isVertexRealized_def.mp ((hgood i).2 s)
  exact ⟨⟨P, e, he⟩,
    fun i => (hgood i).1, fun n => stage_map hf σ hY _ n⟩

end Existence

/-- The **standard triangulation of the standard simplicial MF-set**: each standard simplex
with its own triangulation, the face identifications `PLCell.simplexFaceIso n V` being realized
by `PLCell.simplexFaceVertexIso V` (`PLCell.realizes_simplexFaceIso`). -/
@[expose]
noncomputable def simplicialTriangulation : simplicial.{u}.Triangulation where
  plTriangulation _ := PLCell.PLTriangulation.refl _
  vertexEquiv _ V := (PLCell.simplexFaceVertexIso V).toEquiv
  realizes_faceIso _ V := (funext (triangulatedFaceIso_apply V _ _)).symm ▸
    PLCell.realizes_simplexFaceIso V

/-- The standard triangulation of the standard simplicial MF-set triangulates each standard
simplex by its own triangulation. -/
@[simp]
theorem simplicialTriangulation_plTriangulation (n : simplicial.{u}.ι) :
    simplicialTriangulation.plTriangulation n = PLCell.PLTriangulation.refl _ :=
  (rfl)

/-- The cells triangulated by the standard triangulation of the standard simplicial MF-set are
the standard simplices. -/
@[simp]
theorem simplicialTriangulation_cell (n : simplicial.{u}.ι) :
    simplicialTriangulation.cell n = PLCell.simplex.{u} n.down :=
  (rfl)

/-- The isomorphisms from the standard simplices to the cells triangulated by the standard
triangulation are identities. -/
@[simp]
theorem simplicialTriangulation_cellIso (n : simplicial.{u}.ι) :
    simplicialTriangulation.cellIso n = 𝟙 (PLCell.simplex.{u} n.down) :=
  ConcreteCategory.hom_ext _ _ fun x =>
    (PLCell.PLTriangulation.isoToPLCell_apply _ x).trans (CategoryTheory.id_apply x).symm

/-- The face identifications of the standard simplicial MF-set, read between the cells
triangulated by the standard triangulation, are `PLCell.simplexFaceIso`. -/
@[simp]
theorem simplicialTriangulation_faceIso (n : simplicial.{u}.ι)
    (V : (PLCell.simplex.{u} n.down).Idx) :
    simplicialTriangulation.faceIso n V = PLCell.simplexFaceIso n.down V :=
  ConcreteCategory.hom_ext _ _ fun x => simplicialTriangulation.faceIso_apply_coe n V x

/-- The standard triangulation of the standard simplicial MF-set is ordered: the equivalences of
vertices that realize its face identifications are the order isomorphisms
`PLCell.simplexFaceVertexIso V`. -/
theorem isOrdered_simplicialTriangulation : simplicialTriangulation.{u}.IsOrdered :=
  fun _ V _ _ => (PLCell.simplexFaceVertexIso V).strictMono.strictMonoOn _

/-- A triangulation `τ` of `Y` is subdivided on the image of `f : MFSet.simplicial ⟶ Y` if, for
each `n`, the inverse of `PLCell.subdivisionIso (PLCell.simplex n)`, followed by `f.iso n` and the
isomorphism of `τ` at `f.map n`, is realized by an equivalence from the vertices of the barycentric
subdivision of the standard `n`-simplex to those of the cell of `τ` at `f.map n`. Then the cell of
`τ` at `f.map n` is triangulated as the barycentric subdivision of the standard `n`-simplex,
carried by `f.iso n`. -/
def Triangulation.IsSubdividedOn (τ : Y.Triangulation) (f : simplicial.{u} ⟶ Y) : Prop :=
  ∀ n : ℕ, OrderedTriangulation.IsVertexRealized (PLCell.simplex.{u} n).subdivision.triangulation
    (τ.cell (f.map ⟨n⟩)).triangulation
    (inv (PLCell.simplex.{u} n).subdivisionIso ≫ f.iso ⟨n⟩ ≫ τ.cellIso (f.map ⟨n⟩))

/-- The condition `SymplecticGeometry.MFSet.Triangulation.IsSubdividedOn`, written out. -/
theorem Triangulation.isSubdividedOn_iff (τ : Y.Triangulation) (f : simplicial.{u} ⟶ Y) :
    τ.IsSubdividedOn f ↔ ∀ n : ℕ,
      OrderedTriangulation.IsVertexRealized (PLCell.simplex.{u} n).subdivision.triangulation
        (τ.cell (f.map ⟨n⟩)).triangulation
        (inv (PLCell.simplex.{u} n).subdivisionIso ≫ f.iso ⟨n⟩ ≫ τ.cellIso (f.map ⟨n⟩)) :=
  Iff.rfl

/-- **A saturated MF-set has a chain-stratified triangulation that is subdivided on the image of
the simplicial MF-set.** For `Y` saturated and `f : MFSet.simplicial ⟶ Y`, there is a
triangulation `τ` of `Y` whose PL triangulations are all chain-stratified and which is subdivided
on the image of `f` (`SymplecticGeometry.MFSet.Triangulation.IsSubdividedOn`): the cell of each
`f.map n` is triangulated as the barycentric subdivision of the standard `n`-simplex, through
`f.iso n`. These are the triangulations from which the proof of [Pardon2016, Lemma 8.7.7]
followed here builds its cylinders; of saturation, only that the cells are collared is used. -/
theorem IsSaturated.exists_triangulation (hY : Y.IsSaturated) (f : simplicial.{u} ⟶ Y) :
    ∃ τ : Y.Triangulation, (∀ i, (τ.plTriangulation i).IsChainStratified) ∧
      τ.IsSubdividedOn f := by
  obtain ⟨τ, hτ, hmap⟩ := hY.hasCollaredCells.exists_triangulation f
    (map_injective_of_simplicial f) simplicialTriangulation.subdivision
    fun n => PLCell.isChainStratified_subdivision _
  refine ⟨τ, hτ, (Triangulation.isSubdividedOn_iff τ f).mpr fun n => ?_⟩
  -- `τ.cell` and `τ.cellIso` are read through `τ.plTriangulation`, which `hmap` rewrites.
  unfold Triangulation.cell Triangulation.cellIso
  rw [hmap]
  -- `inv subdivisionIso` and `isoToPLCell` are the identity on points, so the map is
  -- `f.iso ⟨n⟩`, which the transport along it realizes.
  have h : ⇑(inv (PLCell.simplex n).subdivisionIso ≫ f.iso ⟨n⟩ ≫
      ((simplicialTriangulation.subdivision.plTriangulation ⟨n⟩).map (f.iso ⟨n⟩)).isoToPLCell) =
      ⇑(f.iso ⟨n⟩) := funext fun x => by
    simp [PLCell.PLTriangulation.isoToPLCell_apply]
  rw [h]
  exact (simplicialTriangulation.subdivision.plTriangulation ⟨n⟩).isVertexRealized_map _

/-- **An MF-set with collared cells has an ordered triangulation.** It is the subdivision
(`SymplecticGeometry.MFSet.Triangulation.isOrdered_subdivision`) of a triangulation given by
`SymplecticGeometry.MFSet.HasCollaredCells.exists_triangulation` from the triangulation of an
MF-set without indices. -/
theorem HasCollaredCells.exists_triangulation_isOrdered (hY : Y.HasCollaredCells) :
    ∃ τ : Y.Triangulation, τ.IsOrdered := by
  obtain ⟨τ, -, -⟩ := hY.exists_triangulation (homOfIsEmpty (boundary (PLCell.simplex.{u} 0)) Y)
    (fun i => isEmptyElim i) ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩ isEmptyElim
  exact ⟨τ.subdivision, τ.isOrdered_subdivision⟩

end MFSet

end SymplecticGeometry

end
