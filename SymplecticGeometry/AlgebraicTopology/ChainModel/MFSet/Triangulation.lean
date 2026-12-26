/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Basic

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

/-- The face identification `Y.faceIso i s` read between the cells triangulated by a family `T`
of PL triangulations of the cells of `Y`: the inverse of the face of the isomorphism
`(T i).isoToPLCell` at `s`, then `Y.faceIso i s`, then the isomorphism `isoToPLCell` of the target.
Its map of points is that of `Y.faceIso i s`. -/
def triangulatedFaceIso (T : (i : Y.ι) → (Y.cell i).PLTriangulation) (i : Y.ι)
    (s : (Y.cell i).Idx) : (T i).toPLCell.face s ⟶ (T (Y.faceIdx i s)).toPLCell :=
  eqToHom (congrArg (T i).toPLCell.face
      (by rw [PLCell.PLTriangulation.isoToPLCell_idxIso, OrderIso.refl_apply])) ≫
    inv (PLCell.Iso.face (T i).isoToPLCell s) ≫ Y.faceIso i s ≫ (T (Y.faceIdx i s)).isoToPLCell

theorem triangulatedFaceIso_def (T : (i : Y.ι) → (Y.cell i).PLTriangulation) (i : Y.ι)
    (s : (Y.cell i).Idx) :
    triangulatedFaceIso T i s =
      eqToHom (congrArg (T i).toPLCell.face
          (by rw [PLCell.PLTriangulation.isoToPLCell_idxIso, OrderIso.refl_apply])) ≫
        inv (PLCell.Iso.face (T i).isoToPLCell s) ≫ Y.faceIso i s ≫
          (T (Y.faceIdx i s)).isoToPLCell :=
  (rfl)

/-- The face identifications between the triangulated cells map a point of a face as the face
identification of `Y` does. -/
theorem triangulatedFaceIso_apply (T : (i : Y.ι) → (Y.cell i).PLTriangulation) (i : Y.ι)
    (s : (Y.cell i).Idx) (x : (T i).toPLCell.face s) :
    (triangulatedFaceIso T i s x : Y.cell (Y.faceIdx i s)) =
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
  e_symm_faceIso_apply_val : ∀ i s x,
    ((plTriangulation (Y.faceIdx i s)).toPLCell.triangulation.e.symm
        (triangulatedFaceIso plTriangulation i s x)).val =
      Finsupp.mapDomain (vertexEquiv i s)
        (((plTriangulation i).toPLCell.face s).triangulation.e.symm x).val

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
field `e_symm_faceIso_apply_val` of `τ` says that `τ.vertexEquiv i s` realizes it, in the form
that `PLCell.Iso.cylinder` and `PLCell.Iso.subdivision` take. -/
abbrev faceIso (i : Y.ι) (s : (Y.cell i).Idx) : (τ.cell i).face s ⟶ τ.cell (Y.faceIdx i s) :=
  triangulatedFaceIso τ.plTriangulation i s

/-- The face identifications between the triangulated cells of `τ` map points as those of `Y`
do. -/
theorem faceIso_apply_coe (i : Y.ι) (s : (Y.cell i).Idx) (x : (τ.cell i).face s) :
    (τ.faceIso i s x : Y.cell (Y.faceIdx i s)) = Y.faceIso i s ⟨x.val, x.property⟩ :=
  triangulatedFaceIso_apply _ i s x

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
      (triangulatedFaceIso T i s) (he i s) (he' i s)) v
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
    (triangulatedFaceIso τ.subdivisionPLTriangulation i s x :
        (τ.cell (Y.faceIdx i s)).subdivision) =
      PLCell.Iso.subdivision (τ.faceIso i s) ((τ.cell i).subdivisionFaceIso s x) :=
  (triangulatedFaceIso_apply _ i s x).trans <|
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
      (τ.e_symm_faceIso_apply_val i s))
  e_symm_faceIso_apply_val i s (x : (τ.cell i).subdivision.face s) := by
    -- The goal, stated on the cells triangulated by `subdivisionPLTriangulation`, restated on
    -- the subdivided cells `PLCell.subdivision`, which they are by definition, so that the lemmas
    -- about subdivisions rewrite it.
    change ((τ.cell (Y.faceIdx i s)).subdivision.triangulation.e.symm
        (triangulatedFaceIso τ.subdivisionPLTriangulation i s x)).val =
      Finsupp.mapDomain (((τ.cell i).subdivisionFaceVertexEquiv s).trans
          (PLCell.Iso.subdivisionVertexEquiv (τ.faceIso i s) (τ.vertexEquiv i s)
            (τ.e_symm_faceIso_apply_val i s)))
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
        (τ.e_symm_faceIso_apply_val i s)) :=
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

end MFSet

end SymplecticGeometry

end
