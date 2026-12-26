/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.GlueStep
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Iso
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Collar.Extend
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.MapFace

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

## Main definitions

* `SymplecticGeometry.MFSet.Triangulation`: a compatible choice of PL triangulations of the cells
  of an MF-set.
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

end MFSet

end SymplecticGeometry

end
