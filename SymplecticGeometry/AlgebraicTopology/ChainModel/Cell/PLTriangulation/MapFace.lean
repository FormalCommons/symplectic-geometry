/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Face
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Iso

/-!
# Transport of PL triangulations of cells commutes with restriction to faces

Let `f : X ⟶ Y` be an isomorphism of cells and `T` a PL triangulation of `X`. Transporting `T`
along `f` (`SymplecticGeometry.PLCell.PLTriangulation.map`) and restricting the result to the face
of `Y` at `f.idxIso s` (`SymplecticGeometry.PLCell.PLTriangulation.face`) gives the same PL
triangulation of `Y.face (f.idxIso s)` as restricting `T` to the face at `s` and transporting it
along the face `PLCell.Iso.face f s : X.face s ⟶ Y.face (f.idxIso s)` of `f`. This is
`SymplecticGeometry.PLCell.PLTriangulation.map_face`.

The statement is an equality of PL triangulations, with no cast. The subcomplex of the transport
at `f.idxIso s` is that of `T` at `f.idxIso.symm (f.idxIso s)`, so the two triangulations have the
vertices of the subcomplexes of `T` at `f.idxIso.symm (f.idxIso s)` and at `s`, which are equal but
not by definition. A PL triangulation is determined by its triangulation
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.ext`), and an ordered
triangulation carries its vertex type as a field, so the equality of the two triangulations is
stated without a cast too: it follows from the equality of the two subcomplexes of `T`, since
restricting commutes with pushing forward along a homeomorphism
(`SymplecticGeometry.OrderedTriangulation.map_restrict`).

In coordinates: some equivalence of the vertices of the two restrictions realizes the face of `f`
at `s` (`SymplecticGeometry.PLCell.PLTriangulation.exists_realizes_face_map`), since transport
keeps barycentric coordinates. The file also records that the inverse of the face of
`T.isoToPLCell`, the isomorphism from `X` to the cell that `T` triangulates, is the identity on
points (`SymplecticGeometry.PLCell.PLTriangulation.inv_face_isoToPLCell_apply_coe`).

## Main results

* `SymplecticGeometry.PLCell.PLTriangulation.map_face`: the restriction to the face at
  `f.idxIso s` of the transport of `T` along `f` is the transport of the restriction of `T` to the
  face at `s` along the face of `f` at `s`.
* `SymplecticGeometry.PLCell.PLTriangulation.exists_realizes_face_map`: an equivalence of
  vertices realizes the face of `f` at `s` between the restrictions of `T` and of its transport.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace PLCell

namespace PLTriangulation

universe u

variable {X Y : PLCell.{u}} (T : X.PLTriangulation)

/-- **Transport commutes with restriction to faces.** For an isomorphism of cells `f : X ⟶ Y`, the
restriction to the face at `f.idxIso s` of the transport of `T` along `f` is the transport of the
restriction of `T` to the face at `s` along the face `PLCell.Iso.face f s` of `f`. -/
@[simp]
theorem map_face (f : X ⟶ Y) (s : X.Idx) :
    (T.map f).face (Iso.idxIso f s) = (T.face s).map (Iso.face f s) := by
  have hP : (T.map f).subcomplex (Iso.idxIso f s) = T.subcomplex s := by
    rw [map_subcomplex, OrderIso.symm_apply_apply]
  ext1
  rw [map_triangulation, face_triangulation, face_triangulation, Iso.face_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.restrict_toHomeomorph]
  refine Eq.trans ?_
    (OrderedTriangulation.map_restrict _ _ _ _ (hP ▸ (T.map f).preimage_Iic _) _ fun _ ↦ rfl).symm
  -- The two restrictions differ only in the subcomplex, `hP`, and in proofs.
  congr 1

/-- **Transport keeps barycentric coordinates on faces.** For an isomorphism of cells
`f : X ⟶ Y`, some equivalence of the vertices of the restriction of `T` to the face at `s` with
those of the restriction of `T.map f` to the face at `f.idxIso s` realizes the face
`PLCell.Iso.face f s` of `f`. By `map_face` the latter restriction is the transport of the former
along `PLCell.Iso.face f s`, which has the same vertices and the same coordinates. -/
theorem exists_realizes_face_map (f : X ⟶ Y) (s : X.Idx) :
    ∃ d : (T.face s).triangulation.ι ≃ ((T.map f).face (Iso.idxIso f s)).triangulation.ι,
      (T.face s).triangulation.Realizes ((T.map f).face (Iso.idxIso f s)).triangulation d
        (Iso.face f s) := by
  rw [map_face]
  exact ⟨Equiv.refl _, OrderedTriangulation.realizes_iff.mpr fun x =>
    ((T.face s).e_symm_map_apply_val (Iso.face f s) x).trans Finsupp.mapDomain_id.symm⟩

/-- The inverse of the face at `s` of the isomorphism `T.isoToPLCell` from `X` to the cell that
`T` triangulates, read on the face of that cell at `s` (which is its face at
`T.isoToPLCell.idxIso s`), maps a point to itself. -/
theorem inv_face_isoToPLCell_apply_coe (s : X.Idx)
    (h : s = Iso.idxIso T.isoToPLCell s := by
      rw [SymplecticGeometry.PLCell.PLTriangulation.isoToPLCell_idxIso, OrderIso.refl_apply])
    (x : T.toPLCell.face s) :
    (inv (Iso.face T.isoToPLCell s) (eqToHom (congrArg T.toPLCell.face h) x)).val = x.val := by
  rw [Iso.inv_face_apply_coe, eqToHom_face_apply_coe (by rw [isoToPLCell_idxIso]; rfl),
    inv_isoToPLCell_apply]

end PLTriangulation

end PLCell

end SymplecticGeometry

end
