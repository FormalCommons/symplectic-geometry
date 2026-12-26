/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.GlueStep
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Iso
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
isomorphism from `Y.cell i` to it whose map is the identity. The face identification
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
(`SymplecticGeometry.PLCell.IsCollared.exists_isChainStratified_realizes_face`),
and each face identification `Y.faceIso i s` at a proper stratum, from the face of `Q` to
`P (Y.faceIdx i s)`, is then realized by an equivalence of vertices
(`SymplecticGeometry.MFSet.exists_isChainStratified_realizes_faceIso_of_isCollared`).

Repeating this step by induction on dimension triangulates every MF-set `Y` with collared cells
(`SymplecticGeometry.MFSet.HasCollaredCells.exists_triangulation`). Given a morphism `f : X ⟶ Y`
injective on indices and a triangulation `σ` of `X` with chain-stratified PL triangulations, the
induction starts from those of `σ`, carried along `f.iso`, on the image of `f`: their face
identifications are realized, since those of `X` are. Every other index gets the triangulation of
the step once the indices of smaller dimension have theirs. The face identification at the
greatest stratum is realized for any choice, as the face of a cell at `⊤` has the vertices of the
cell. For a saturated `Y` and `f : MFSet.simplicial ⟶ Y`, which is injective on indices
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

## Main results

* `SymplecticGeometry.MFSet.Triangulation.faceIso_apply_coe`: the face identifications of the
  triangulated cells map points as those of `Y` do.
* `SymplecticGeometry.MFSet.Triangulation.ext`: a triangulation is determined by its PL
  triangulations of the cells.
* `SymplecticGeometry.MFSet.Triangulation.subdivision_cellIso`,
  `SymplecticGeometry.MFSet.Triangulation.subdivision_faceIso`: the isomorphisms to the cells of
  the subdivision are those of the triangulation followed by `subdivisionIso`, and its face
  identifications are the subdivisions of those of the triangulation, after `subdivisionFaceIso`.
* `SymplecticGeometry.MFSet.Triangulation.isOrdered_subdivision`: the subdivision of a
  triangulation is ordered.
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
`Y.cell (Y.faceIdx i s)`: the inverse of the face of the isomorphism `S.isoToPLCell` at `s`,
then `Y.faceIso i s`, then `T.isoToPLCell`. Its map of points is that of `Y.faceIso i s`
(`MFSet.triangulatedFaceIso_apply`). -/
def triangulatedFaceIso {i : Y.ι} (s : (Y.cell i).Idx) (S : (Y.cell i).PLTriangulation)
    (T : (Y.cell (Y.faceIdx i s)).PLTriangulation) : S.toPLCell.face s ⟶ T.toPLCell :=
  eqToHom (congrArg S.toPLCell.face
      (by rw [PLCell.PLTriangulation.isoToPLCell_idxIso, OrderIso.refl_apply])) ≫
    inv (PLCell.Iso.face S.isoToPLCell s) ≫ Y.faceIso i s ≫ T.isoToPLCell

theorem triangulatedFaceIso_def {i : Y.ι} (s : (Y.cell i).Idx) (S : (Y.cell i).PLTriangulation)
    (T : (Y.cell (Y.faceIdx i s)).PLTriangulation) :
    triangulatedFaceIso s S T =
      eqToHom (congrArg S.toPLCell.face
          (by rw [PLCell.PLTriangulation.isoToPLCell_idxIso, OrderIso.refl_apply])) ≫
        inv (PLCell.Iso.face S.isoToPLCell s) ≫ Y.faceIso i s ≫ T.isoToPLCell :=
  (rfl)

/-- The face identifications between triangulated cells map a point of a face as the face
identification of `Y` does. -/
theorem triangulatedFaceIso_apply {i : Y.ι} (s : (Y.cell i).Idx) (S : (Y.cell i).PLTriangulation)
    (T : (Y.cell (Y.faceIdx i s)).PLTriangulation) (x : S.toPLCell.face s) :
    (triangulatedFaceIso s S T x : Y.cell (Y.faceIdx i s)) =
      Y.faceIso i s ⟨x.val, x.property⟩ := by
  rw [triangulatedFaceIso_def, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, PLCell.PLTriangulation.isoToPLCell_apply]
  refine congrArg (ConcreteCategory.hom (Y.faceIso i s)) (Subtype.ext ?_)
  rw [PLCell.Iso.inv_face_apply_coe,
    PLCell.eqToHom_face_apply_coe (by rw [PLCell.PLTriangulation.isoToPLCell_idxIso]; rfl),
    PLCell.PLTriangulation.inv_isoToPLCell_apply]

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
  realizes_faceIso i s := OrderedTriangulation.realizes_iff.mpr fun
      (x : (τ.cell i).subdivision.face s) => by
    -- The goal, stated on the cells triangulated by `subdivisionPLTriangulation`, restated on
    -- the subdivided cells `PLCell.subdivision`, which they are by definition, so that the lemmas
    -- about subdivisions rewrite it.
    change ((τ.cell (Y.faceIdx i s)).subdivision.triangulation.e.symm
        (triangulatedFaceIso s (τ.subdivisionPLTriangulation i)
          (τ.subdivisionPLTriangulation (Y.faceIdx i s)) x)).val =
      Finsupp.mapDomain (((τ.cell i).subdivisionFaceVertexEquiv s).trans
          (PLCell.Iso.subdivisionVertexEquiv (τ.faceIso i s) (τ.vertexEquiv i s)
            (τ.realizes_faceIso i s)))
        (((τ.cell i).subdivision.face s).triangulation.e.symm x).val
    rw [triangulatedFaceIso_subdivisionPLTriangulation_apply,
      PLCell.Iso.e_symm_subdivision_apply_val, PLCell.e_symm_subdivisionFaceIso_apply_val,
      ← Finsupp.mapDomain_comp, Equiv.coe_trans]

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
      ∃ e : ((P (Y.faceIdx i s)).toPLCell.face u).triangulation.ι ≃
          (P (Y.faceIdx (Y.faceIdx i s) u)).toPLCell.triangulation.ι,
        ((P (Y.faceIdx i s)).toPLCell.face u).triangulation.Realizes
          (P (Y.faceIdx (Y.faceIdx i s) u)).toPLCell.triangulation e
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
  simp only [PLCell.PLTriangulation.compatibleOnFace_iff,
    OrderedTriangulation.realizes_iff]
  rw [PLCell.PLTriangulation.map_face]
  set t' := PLCell.Iso.idxIso (inv φ) u
  set u' := PLCell.Iso.idxIso φ t'
  have huu : u = u' := by
    simp only [u', t', PLCell.inv_idxIso, OrderIso.apply_symm_apply]
  have hu' : u' < ⊤ := by
    rw [← (PLCell.Iso.idxIso φ).map_top]
    exact (PLCell.Iso.idxIso φ).lt_iff_lt.mpr ht
  obtain ⟨eu, heu⟩ := hv s hs u' hu'
  -- By `map_face`, the face at `t'` of the transport of `Q` is the transport of `Q.face u`, on the
  -- same vertices. The face identifications of `Y` are realized at `u'`, which equals `u`.
  -- The vertices of the faces of `Q` at two equal strata.
  have hface : ∀ u₁ u₂, u₁ = u₂ →
      ∃ d : (Q.face u₁).triangulation.ι ≃ (Q.face u₂).triangulation.ι,
        ∀ (z₁ : Q.toPLCell.face u₁) (z₂ : Q.toPLCell.face u₂), z₁.val = z₂.val →
          ((Q.face u₂).triangulation.e.symm z₂).val =
            Finsupp.mapDomain d ((Q.face u₁).triangulation.e.symm z₁).val := by
    rintro u₁ _ rfl
    refine ⟨Equiv.refl _, fun z₁ z₂ h => ?_⟩
    obtain rfl : z₁ = z₂ := Subtype.ext h
    simp
  obtain ⟨d, hd⟩ := hface _ _ huu
  -- The vertices of the triangulations of two cells of `Y` with equal indices.
  have key : ∀ k k' (h : k = k'), ∃ c : (P k).triangulation.ι ≃ (P k').triangulation.ι,
      (P k).triangulation.Realizes (P k').triangulation c (eqToHom (congrArg Y.cell h)) := by
    rintro k _ rfl
    refine ⟨Equiv.refl _, ?_⟩
    rw [Equiv.coe_refl, eqToHom_refl, hom_id]
    exact OrderedTriangulation.realizes_id _
  obtain ⟨c, hc⟩ := key _ _ (Y.faceIdx_faceIdx i s t')
  -- `Q.face u` has, by definition (`PLTriangulation.face`), the triangulation of the face of the
  -- cell `Q.toPLCell` at `u`, on which `hv` is stated; the composite below and the last two steps
  -- use this.
  refine ⟨d.trans (eu.trans c), fun x => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, PLCell.Iso.face (inv φ) u z = x :=
    ⟨inv (PLCell.Iso.face (inv φ) u) x, IsIso.inv_hom_id_apply _ x⟩
  rw [PLCell.PLTriangulation.e_symm_map_apply_val]
  set w := PLCell.Iso.face (inv φ) u z
  have hpt := ConcreteCategory.congr_hom (Y.faceIso_faceIso i s t') w
  simp only [ConcreteCategory.comp_apply] at hpt
  have h1 := PLCell.PLTriangulation.e_symm_map_apply_val (P (Y.faceIdx i t'.val))
    (inv (Y.faceIso i t'.val)) (Y.faceIso i t'.val ((Y.cell i).faceFaceIso s t' w))
  rw [IsIso.hom_inv_id_apply, ← hpt, OrderedTriangulation.realizes_iff.mp hc] at h1
  set z' : Q.toPLCell.face u' := PLCell.Iso.face φ t' w
  have h2 := (congrArg (fun a => ((P _).triangulation.e.symm a).val)
    (triangulatedFaceIso_apply u' _ _ z')).symm.trans
      (OrderedTriangulation.realizes_iff.mp heu z')
  have h3 := hd z z' (by simp [z', w, PLCell.Iso.face_apply_coe])
  refine h1.trans ((congrArg (Finsupp.mapDomain c) h2).trans ?_)
  refine (congrArg (fun a => Finsupp.mapDomain c (Finsupp.mapDomain eu a)) h3).trans ?_
  exact (Finsupp.mapDomain_comp.trans (congrArg _ Finsupp.mapDomain_comp)).symm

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
collared cell (`PLCell.IsCollared.exists_isChainStratified_realizes_face`). The equivalence of
vertices at `s` given there realizes the identity from the face of `Q` to the transported
triangulation, and transport keeps barycentric coordinates
(`PLCell.PLTriangulation.e_symm_map_apply_val`). -/
theorem exists_isChainStratified_realizes_faceIso_of_isCollared
    (P : (j : Y.ι) → (Y.cell j).PLTriangulation) (i : Y.ι) (hX : (Y.cell i).IsCollared)
    (hP : ∀ s < ⊤, (P (Y.faceIdx i s)).IsChainStratified)
    (hv : ∀ s < ⊤, ∀ u < ⊤,
      ∃ e : ((P (Y.faceIdx i s)).toPLCell.face u).triangulation.ι ≃
          (P (Y.faceIdx (Y.faceIdx i s) u)).toPLCell.triangulation.ι,
        ((P (Y.faceIdx i s)).toPLCell.face u).triangulation.Realizes
          (P (Y.faceIdx (Y.faceIdx i s) u)).toPLCell.triangulation e
          (triangulatedFaceIso u (P (Y.faceIdx i s)) (P (Y.faceIdx (Y.faceIdx i s) u)))) :
    ∃ Q : (Y.cell i).PLTriangulation, Q.IsChainStratified ∧ ∀ s < ⊤,
      ∃ e : (Q.toPLCell.face s).triangulation.ι ≃
          (P (Y.faceIdx i s)).toPLCell.triangulation.ι,
        (Q.toPLCell.face s).triangulation.Realizes
          (P (Y.faceIdx i s)).toPLCell.triangulation e
          (triangulatedFaceIso s Q (P (Y.faceIdx i s))) := by
  obtain ⟨B, hB, hBT⟩ := exists_isChainStratified_boundaryPLTriangulation_restrictsTo P i hP hv
  obtain ⟨Q, hQ, hQT⟩ := hX.exists_isChainStratified_realizes_face _ B hB hBT
  refine ⟨Q, hQ, fun s hs => ?_⟩
  obtain ⟨e, he⟩ := hQT s hs
  refine ⟨e, OrderedTriangulation.realizes_iff.mpr fun x => ?_⟩
  refine ((P (Y.faceIdx i s)).e_symm_map_apply_val (inv (Y.faceIso i s)) _).symm.trans
    (Eq.trans ?_ (OrderedTriangulation.realizes_iff.mp he x))
  congr 2
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    PLCell.PLTriangulation.isoToPLCell_apply]
  refine (congrArg (ConcreteCategory.hom (inv (Y.faceIso i s)))
    (triangulatedFaceIso_apply s Q _ x)).trans ?_
  refine (IsIso.hom_inv_id_apply _ _).trans (Subtype.ext ?_)
  rw [PLCell.Iso.inv_face_apply_coe,
    PLCell.eqToHom_face_apply_coe (by rw [PLCell.PLTriangulation.isoToPLCell_idxIso]; rfl),
    PLCell.PLTriangulation.inv_isoToPLCell_apply]

/-! ### Triangulations of an MF-set with collared cells -/

section Existence

variable {X : MFSet.{u}}

/-- The face identification `Y.faceIso i s`, read between the cells triangulated by `S` and `T`
(`MFSet.triangulatedFaceIso`), is realized by an equivalence of vertices. -/
private def IsRealizedFace {i : Y.ι} (s : (Y.cell i).Idx) (S : (Y.cell i).PLTriangulation)
    (T : (Y.cell (Y.faceIdx i s)).PLTriangulation) : Prop :=
  ∃ e : (S.toPLCell.face s).triangulation.ι ≃ T.toPLCell.triangulation.ι,
    (S.toPLCell.face s).triangulation.Realizes T.toPLCell.triangulation e
      (triangulatedFaceIso s S T)

/-- To realize the face identification at `s` between `P i` and `P (Y.faceIdx i s)`, it is
enough to realize it between `P i` and `P k`, for an index `k` equal to `Y.faceIdx i s`. -/
private theorem isRealizedFace_of_eq (P : (j : Y.ι) → (Y.cell j).PLTriangulation) (i : Y.ι)
    (s : (Y.cell i).Idx) {k : Y.ι} (h : k = Y.faceIdx i s)
    (H : ∃ e : ((P i).toPLCell.face s).triangulation.ι ≃ (P k).toPLCell.triangulation.ι,
      ((P i).toPLCell.face s).triangulation.Realizes (P k).toPLCell.triangulation e
        (triangulatedFaceIso s (P i) (P (Y.faceIdx i s)) ≫
          inv (P (Y.faceIdx i s)).isoToPLCell ≫ eqToHom (congrArg Y.cell h.symm) ≫
            (P k).isoToPLCell)) :
    IsRealizedFace s (P i) (P (Y.faceIdx i s)) := by
  obtain ⟨e, he⟩ := H
  subst h
  refine ⟨e, ?_⟩
  simpa using he

/-- The face identification at the greatest stratum is realized for every choice of PL
triangulations: it is the identity on points, and the vertices of the face at `⊤` are those of
the cell. -/
private theorem isRealizedFace_top (P : (j : Y.ι) → (Y.cell j).PLTriangulation) (i : Y.ι) :
    IsRealizedFace ⊤ (P i) (P (Y.faceIdx i ⊤)) := by
  refine isRealizedFace_of_eq P i ⊤ (Y.faceIdx_top i).symm ?_
  have hsurj : Function.Surjective ((P i).toPLCell.faceVertexEmb ⊤) :=
    PLCell.Iso.vertexMap_surjective (P i).toPLCell.faceTopIso
      (OrderedTriangulation.realizes_iff.mpr fun x ↦ by
        rw [PLCell.coe_faceTopIso, PLCell.face_e_symm_val])
  refine ⟨Equiv.ofBijective _ ⟨((P i).toPLCell.faceVertexEmb ⊤).injective, hsurj⟩,
    OrderedTriangulation.realizes_iff.mpr fun x => ?_⟩
  refine Eq.trans ?_ (PLCell.face_e_symm_val x).symm
  rw [triangulatedFaceIso_def]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, ConcreteCategory.comp_apply, Y.faceIso_top]
  rw [PLCell.PLTriangulation.isoToPLCell_apply, ← ConcreteCategory.comp_apply, eqToHom_trans,
    eqToHom_refl, ConcreteCategory.id_apply, PLCell.coe_faceTopIso, PLCell.Iso.inv_face_apply_coe,
    PLCell.eqToHom_face_apply_coe (by rw [PLCell.PLTriangulation.isoToPLCell_idxIso]; rfl),
    PLCell.PLTriangulation.inv_isoToPLCell_apply]

/-- The face identification of `Y` at the image of a stratum `s'` of `X.cell n` under a morphism
`f : X ⟶ Y`, between the PL triangulations carried along `f.iso` from those of a triangulation
`σ` of `X`, and composed with the cast to the cell of `f.map (X.faceIdx n s')`, is realized by an
equivalence of vertices: it is the face identification of `X`, which `σ` realizes. -/
private theorem realizes_triangulatedFaceIso_map (f : X ⟶ Y)
    (σ : X.Triangulation) (n : X.ι) (s' : (X.cell n).Idx)
    (T : (Y.cell (Y.faceIdx (f.map n) ((f.iso n).idxIso s'))).PLTriangulation) :
    ∃ e : (((σ.plTriangulation n).map (f.iso n)).toPLCell.face
          ((f.iso n).idxIso s')).triangulation.ι ≃
        ((σ.plTriangulation (X.faceIdx n s')).map (f.iso _)).toPLCell.triangulation.ι,
      (((σ.plTriangulation n).map (f.iso n)).toPLCell.face
          ((f.iso n).idxIso s')).triangulation.Realizes
        ((σ.plTriangulation (X.faceIdx n s')).map (f.iso _)).toPLCell.triangulation e
        (triangulatedFaceIso ((f.iso n).idxIso s') ((σ.plTriangulation n).map (f.iso n)) T ≫
          inv T.isoToPLCell ≫ eqToHom (congrArg Y.cell (f.map_faceIdx n s').symm) ≫
          ((σ.plTriangulation (X.faceIdx n s')).map (f.iso _)).isoToPLCell) := by
  -- The vertices of the face of the carried triangulation at the image of `s'` are those of the
  -- face of `σ.plTriangulation n` at `s'`.
  have hsub : ((σ.plTriangulation n).map (f.iso n)).toPLCell.subcomplex ((f.iso n).idxIso s') =
      (σ.plTriangulation n).toPLCell.subcomplex s' := by
    rw [PLCell.PLTriangulation.toPLCell_subcomplex, PLCell.PLTriangulation.map_subcomplex,
      OrderIso.symm_apply_apply]
  let d : (((σ.plTriangulation n).map (f.iso n)).toPLCell.face
        ((f.iso n).idxIso s')).triangulation.ι ≃
      ((σ.plTriangulation n).toPLCell.face s').triangulation.ι :=
    Equiv.subtypeEquivRight fun v => by rw [hsub]; exact Iff.rfl
  refine ⟨d.trans (σ.vertexEquiv n s'), OrderedTriangulation.realizes_iff.mpr fun x => ?_⟩
  rw [triangulatedFaceIso_def]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, ConcreteCategory.comp_apply]
  -- The point `x` of the face, read in the face of `Y.cell (f.map n)`.
  set y : (Y.cell (f.map n)).face ((f.iso n).idxIso s') :=
    inv (PLCell.Iso.face ((σ.plTriangulation n).map (f.iso n)).isoToPLCell ((f.iso n).idxIso s'))
      (eqToHom (congrArg ((σ.plTriangulation n).map (f.iso n)).toPLCell.face
        (by rw [PLCell.PLTriangulation.isoToPLCell_idxIso, OrderIso.refl_apply])) x) with hy
  have hyx : y.val = x.val := by
    rw [hy, PLCell.Iso.inv_face_apply_coe,
      PLCell.eqToHom_face_apply_coe (by rw [PLCell.PLTriangulation.isoToPLCell_idxIso]; rfl),
      PLCell.PLTriangulation.inv_isoToPLCell_apply]
  set z : (X.cell n).face s' := inv ((f.iso n).face s') y
  have h1 := ConcreteCategory.congr_hom (f.inv_face_comp_faceIso n s' =≫ f.iso (X.faceIdx n s')) y
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ConcreteCategory.comp_apply] at h1
  rw [← h1, PLCell.PLTriangulation.isoToPLCell_apply, PLCell.PLTriangulation.e_symm_map_apply_val]
  set z' : (σ.cell n).face s' := ⟨z.val, z.property⟩
  have h2 := OrderedTriangulation.realizes_iff.mp (σ.realizes_faceIso n s') z'
  rw [show (σ.faceIso n s' z' : X.cell (X.faceIdx n s')) = X.faceIso n s' z from
    σ.faceIso_apply_coe n s' z'] at h2
  have H : (((σ.plTriangulation n).toPLCell.face s').triangulation.e.symm z').val =
      Finsupp.mapDomain d ((((σ.plTriangulation n).map (f.iso n)).toPLCell.face
        ((f.iso n).idxIso s')).triangulation.e.symm x).val := by
    refine Finsupp.mapDomain_injective
      ((σ.plTriangulation n).toPLCell.faceVertexEmb s').injective ?_
    have hd : ⇑((σ.plTriangulation n).toPLCell.faceVertexEmb s') ∘ ⇑d =
        ⇑(((σ.plTriangulation n).map (f.iso n)).toPLCell.faceVertexEmb ((f.iso n).idxIso s')) :=
      funext fun v => by
        rw [Function.comp_apply, PLCell.faceVertexEmb_apply, PLCell.faceVertexEmb_apply]
        exact Equiv.subtypeEquivRight_apply_coe _ v
    rw [PLCell.face_e_symm_val, ← Finsupp.mapDomain_comp, hd]
    refine Eq.trans ?_
      (PLCell.face_e_symm_val (X := ((σ.plTriangulation n).map (f.iso n)).toPLCell) x).symm
    have hz' : (z'.val : X.cell n) = inv (f.iso n) x.val := by
      rw [← hyx]; exact PLCell.Iso.inv_face_apply_coe _ _ y
    rw [hz']
    have h3 := PLCell.PLTriangulation.e_symm_map_apply_val (σ.plTriangulation n) (f.iso n)
      (inv (f.iso n) x.val)
    rw [IsIso.inv_hom_id_apply] at h3
    exact h3.symm
  exact h2.trans ((congrArg _ H).trans Finsupp.mapDomain_comp.symm)

/-- If the PL triangulations `P` at the image of a morphism `f : X ⟶ Y` are carried along
`f.iso` from those of a triangulation `σ` of `X`, the face identifications of `Y` at these
indices are realized by equivalences of vertices. -/
private theorem isRealizedFace_map (f : X ⟶ Y) (σ : X.Triangulation)
    (P : (j : Y.ι) → (Y.cell j).PLTriangulation)
    (hP : ∀ n, P (f.map n) = (σ.plTriangulation n).map (f.iso n)) (n : X.ι)
    (s : (Y.cell (f.map n)).Idx) :
    IsRealizedFace s (P (f.map n)) (P (Y.faceIdx (f.map n) s)) := by
  obtain ⟨s', rfl⟩ := (f.iso n).idxIso.surjective s
  refine isRealizedFace_of_eq P _ _ (f.map_faceIdx n s') ?_
  rw [hP n, hP (X.faceIdx n s')]
  exact realizes_triangulatedFaceIso_map f σ n s' _

variable (f : X ⟶ Y) (σ : X.Triangulation) (hY : Y.HasCollaredCells)

open Classical in
/-- The PL triangulations at the start of the induction: at the image of `f`, those of `σ`
carried along `f.iso`, and the triangulation of the cell elsewhere. -/
private noncomputable def initPLTriangulation (j : Y.ι) : (Y.cell j).PLTriangulation :=
  if h : ∃ n, f.map n = j then
    ((σ.plTriangulation h.choose).map (f.iso h.choose)).map
      (eqToHom (congrArg Y.cell h.choose_spec))
  else default

private theorem initPLTriangulation_map (hf : Function.Injective f.map) (n : X.ι) :
    initPLTriangulation f σ (f.map n) = (σ.plTriangulation n).map (f.iso n) := by
  have key : ∀ n' (e : f.map n' = f.map n), ((σ.plTriangulation n').map (f.iso n')).map
      (eqToHom (congrArg Y.cell e)) = (σ.plTriangulation n).map (f.iso n) := by
    intro n' e
    obtain rfl := hf e
    rw [eqToHom_refl, PLCell.PLTriangulation.map_id]
  rw [initPLTriangulation, dite_eq_left ⟨n, rfl⟩]
  exact key _ (Exists.choose_spec (⟨n, rfl⟩ : ∃ n', f.map n' = f.map n))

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

/-- The PL triangulations after the steps at the dimensions below `k`. -/
private noncomputable def stage : ℕ → (j : Y.ι) → (Y.cell j).PLTriangulation
  | 0 => initPLTriangulation f σ
  | k + 1 => stepPLTriangulation f hY k (stage k)

/-- The indices that the steps below `k` have dealt with: those of dimension below `k`, and
those in the image of `f`. -/
private def Old (k : ℕ) (j : Y.ι) : Prop := (Y.cell j).dim ⊤ < k ∨ j ∈ Set.range f.map

/-- The PL triangulation `P j` is chain-stratified, and each face identification at `j` is
realized by an equivalence of vertices. -/
private def Good (P : (j : Y.ι) → (Y.cell j).PLTriangulation) (j : Y.ι) : Prop :=
  (P j).IsChainStratified ∧ ∀ s, IsRealizedFace s (P j) (P (Y.faceIdx j s))

variable {f}

private theorem Old.faceIdx {k : ℕ} {j : Y.ι} (hj : Old f k j) (s : (Y.cell j).Idx) :
    Old f k (Y.faceIdx j s) :=
  hj.imp (fun h => (dim_top_faceIdx_le j s).trans_lt h)
    (fun h => faceIdx_mem_range_map f j h s)

private theorem Old.mono {k m : ℕ} (hkm : k ≤ m) {j : Y.ι} (hj : Old f k j) : Old f m j :=
  hj.imp (fun h => h.trans_le hkm) id

private theorem stage_succ_of_old {k : ℕ} {j : Y.ι} (hj : Old f k j) :
    stage f σ hY (k + 1) j = stage f σ hY k j := by
  rw [stage, stepPLTriangulation, dite_eq_right]
  rintro ⟨hd, hr, -⟩
  exact hj.elim (fun h => h.ne hd) hr

private theorem stage_eq_of_old {k m : ℕ} (hkm : k ≤ m) {j : Y.ι} (hj : Old f k j) :
    stage f σ hY m j = stage f σ hY k j := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih => exact (stage_succ_of_old σ hY (hj.mono hkm)).trans ih

private theorem stage_map (hf : Function.Injective f.map) (k : ℕ) (n : X.ι) :
    stage f σ hY k (f.map n) = (σ.plTriangulation n).map (f.iso n) :=
  (stage_eq_of_old σ hY (Nat.zero_le k) (Or.inr ⟨n, rfl⟩)).trans
    (initPLTriangulation_map f σ hf n)

/-- After the steps below `k`, the indices dealt with are suitably triangulated. -/
private theorem good_stage (hf : Function.Injective f.map)
    (hσ : ∀ n, (σ.plTriangulation n).IsChainStratified) :
    ∀ k j, Old f k j → Good (stage f σ hY k) j := by
  intro k
  induction k with
  | zero =>
    rintro j (h | ⟨n, rfl⟩)
    · exact absurd h (Nat.not_lt_zero _)
    · refine ⟨?_, isRealizedFace_map f σ _ (stage_map σ hY hf 0) n⟩
      rw [stage_map σ hY hf]
      exact (PLCell.PLTriangulation.isChainStratified_map_iff _ _).mpr (hσ n)
  | succ k ih =>
    intro j hj
    by_cases ho : Old f k j
    · obtain ⟨h1, h2⟩ := ih j ho
      refine ⟨by rw [stage_succ_of_old σ hY ho]; exact h1, fun s => ?_⟩
      rw [stage_succ_of_old σ hY ho, stage_succ_of_old σ hY (ho.faceIdx s)]
      exact h2 s
    · have hd : (Y.cell j).dim ⊤ = k := by
        rcases hj with h | h
        · exact (Nat.lt_succ_iff.mp h).antisymm (not_lt.mp fun h' => ho (Or.inl h'))
        · exact absurd (Or.inr h) ho
      have hr : j ∉ Set.range f.map := fun h => ho (Or.inr h)
      have hlow : ∀ s < ⊤, Old f k (Y.faceIdx j s) := fun s hs => Or.inl <| by
        rw [dim_top_faceIdx, ← hd]
        exact (Y.cell j).dim_strictMono hs
      have hH : StepHyp (stage f σ hY k) j :=
        ⟨fun s hs => (ih _ (hlow s hs)).1, fun s hs u _ => (ih _ (hlow s hs)).2 u⟩
      have hQ := (exists_isChainStratified_realizes_faceIso_of_isCollared (stage f σ hY k) j
        (hY.isCollared_cell j) hH.1 hH.2).choose_spec
      have hj' : stage f σ hY (k + 1) j = (exists_isChainStratified_realizes_faceIso_of_isCollared
          (stage f σ hY k) j (hY.isCollared_cell j) hH.1 hH.2).choose := by
        rw [stage, stepPLTriangulation, dite_eq_left ⟨hd, hr, hH⟩]
      refine ⟨hj' ▸ hQ.1, fun s => ?_⟩
      by_cases hs : s = ⊤
      · subst hs
        exact isRealizedFace_top _ j
      · rw [hj', stage_succ_of_old σ hY (hlow s (lt_top_iff_ne_top.mpr hs))]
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
    fun j => stage f σ hY ((Y.cell j).dim ⊤ + 1) j
  have hP : ∀ j s, P (Y.faceIdx j s) = stage f σ hY ((Y.cell j).dim ⊤ + 1) (Y.faceIdx j s) :=
    fun j s => (stage_eq_of_old σ hY (Nat.succ_le_succ (dim_top_faceIdx_le j s))
      (Or.inl (Nat.lt_succ_self _))).symm
  have hgood : ∀ j, Good P j := fun j => by
    obtain ⟨h1, h2⟩ := good_stage σ hY hf hσ _ j (Or.inl (Nat.lt_succ_self _))
    refine ⟨h1, fun s => ?_⟩
    rw [hP j s]
    exact h2 s
  exact ⟨⟨P, fun i s => ((hgood i).2 s).choose, fun i s => ((hgood i).2 s).choose_spec⟩,
    fun i => (hgood i).1, fun n => stage_map σ hY hf _ n⟩

end Existence

/-- The **standard triangulation of the standard simplicial MF-set**: each standard simplex
with its own triangulation, the face identifications `PLCell.simplexFaceIso n V` being realized
by `PLCell.simplexFaceVertexIso V` (`PLCell.realizes_simplexFaceIso`). -/
noncomputable def simplicialTriangulation : simplicial.{u}.Triangulation where
  plTriangulation _ := PLCell.PLTriangulation.refl _
  vertexEquiv _ V := Equiv.ofBijective _ ⟨Function.Embedding.injective _,
    PLCell.Iso.vertexMap_surjective _ (PLCell.realizes_simplexFaceIso V)⟩
  realizes_faceIso _ V := OrderedTriangulation.realizes_iff.mpr fun x =>
    (congrArg (fun y => ((PLCell.simplex.{u} (V.val.card - 1)).triangulation.e.symm y).val)
      (triangulatedFaceIso_apply V _ _ x)).trans
      (OrderedTriangulation.realizes_iff.mp (PLCell.realizes_simplexFaceIso V) x)

/-- The standard triangulation of the standard simplicial MF-set triangulates each standard
simplex by its own triangulation. -/
@[simp]
theorem simplicialTriangulation_plTriangulation (n : simplicial.{u}.ι) :
    simplicialTriangulation.plTriangulation n = PLCell.PLTriangulation.refl _ :=
  (rfl)


/-- **A saturated MF-set has a chain-stratified triangulation that is subdivided on the image of
the simplicial MF-set.** For `Y` saturated and `f : MFSet.simplicial ⟶ Y`, there is a
triangulation `τ` of `Y` whose PL triangulations are all chain-stratified, and such that for
each `n` the inverse of `PLCell.subdivisionIso (PLCell.simplex n)`, followed by `f.iso n` and the
isomorphism of `τ` at `f.map n`, is realized by an equivalence from the vertices of the
barycentric subdivision of the standard `n`-simplex. This is the triangulation of the proof of
[Pardon2016, Lemma 8.7.7], with chain-stratified PL triangulations of the cells; only the
collared cells of a saturated MF-set are used. -/
theorem IsSaturated.exists_triangulation (hY : Y.IsSaturated) (f : simplicial.{u} ⟶ Y) :
    ∃ τ : Y.Triangulation, (∀ i, (τ.plTriangulation i).IsChainStratified) ∧
      ∀ n : ℕ, ∃ e : (PLCell.simplex.{u} n).subdivision.triangulation.ι ≃
          (τ.cell (f.map ⟨n⟩)).triangulation.ι,
        (PLCell.simplex.{u} n).subdivision.triangulation.Realizes
          (τ.cell (f.map ⟨n⟩)).triangulation e
          (inv (PLCell.simplex.{u} n).subdivisionIso ≫ f.iso ⟨n⟩ ≫
            τ.cellIso (f.map ⟨n⟩)) := by
  obtain ⟨τ, hτ, hmap⟩ := hY.hasCollaredCells.exists_triangulation f
    (map_injective_of_simplicial f) simplicialTriangulation.subdivision
    fun n => PLCell.isChainStratified_subdivision _
  refine ⟨τ, hτ, fun n => ?_⟩
  -- `τ.cell` and `τ.cellIso` are read through `τ.plTriangulation`, which `hmap` rewrites.
  unfold Triangulation.cell Triangulation.cellIso
  rw [hmap]
  refine ⟨Equiv.refl _, OrderedTriangulation.realizes_iff.mpr fun x => ?_⟩
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    PLCell.PLTriangulation.isoToPLCell_apply, PLCell.PLTriangulation.e_symm_map_apply_val]
  refine Eq.trans ?_ Finsupp.mapDomain_id.symm
  exact congrArg (fun y => ((PLCell.simplex n).subdivision.triangulation.e.symm y).val)
    (PLCell.inv_subdivisionIso_apply (PLCell.simplex n) x)

end MFSet

end SymplecticGeometry

end
