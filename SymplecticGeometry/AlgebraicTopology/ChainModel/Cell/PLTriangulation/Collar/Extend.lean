/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Collar.Glue

/-!
# Extending a PL triangulation of the boundary over a collared cell

Let `X` be a cell with a collar `c` of its boundary and `T` a PL triangulation of the boundary.
The triangulation of `X` glued from the collar's prism and the rest of the cell
(`SymplecticGeometry.PLCell.BoundaryCollar.glueData`, in `Collar/Glue.lean`) has level `0` of the
prism as a subcomplex whose polyhedron is the boundary, and an order isomorphism of its vertices
with those of `T.triangulation` carries its faces onto those of `T` and induces the identity of
the boundary. So `SymplecticGeometry.PLCell.PLTriangulation.ofBoundaryEquiv` (in
`Cell/PLTriangulation/Boundary.lean`) makes it a PL triangulation of `X` whose restriction to
the boundary is `T`, up to that isomorphism.

Since every collared cell has a collar of its boundary, and data for the gluing always exist
(`SymplecticGeometry.PLCell.BoundaryCollar.exists_isPLMap_id_glueData_triangulation`), every PL
triangulation of the boundary of a collared cell extends to a PL triangulation of the cell
(`SymplecticGeometry.PLCell.IsCollared.exists_triangulation_extending`). The two have different
vertex types, so "extends" says that an order isomorphism of the vertices of the boundary
subcomplex with those of `T` carries the faces and the stratum subcomplexes of the restriction to
the boundary onto those of `T`, and induces the identity of the boundary. The boundary subcomplex
of the extension is moreover full in its complex, since level `0` of the glued triangulation is
(`SymplecticGeometry.PLCell.BoundaryCollar.isFull_glueDataLevelZero`). The proof needs
no separate case for an empty boundary: then level `0` of the glued triangulation is empty.

This is the extension of triangulations in Pardon's proof of [Pardon2016, Lemma 8.7.7]: the
collar is triangulated as a product, with the given triangulation of the boundary at one end, and
glued to a triangulation of the rest of the cell.

## Main results

* `SymplecticGeometry.PLCell.IsCollared.exists_triangulation_extending`: a PL triangulation of the
  boundary of a collared cell extends over the cell, with a full boundary subcomplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

namespace SymplecticGeometry

open Set AbstractSimplicialComplex OrderedTriangulation

namespace PLCell

universe u

/-- **Extension of a PL triangulation of the boundary over a collared cell.** For a collared cell
`X` and a PL triangulation `T` of its boundary there is a PL triangulation `T'` of `X` that
restricts to `T` on the boundary: an order isomorphism `F` from the vertices of the subcomplex
of `T'` over the strata below the greatest one to those of `T` carries the faces of the
restriction of `T'` to the boundary onto those of `T`, the piecewise-linear homeomorphism it
induces is the identity of the boundary, and it carries the subcomplex of each stratum in the
restriction onto that in `T`. Moreover that boundary subcomplex is full in the complex of `T'`:
a simplex of `T'` all of whose vertices lie on the boundary is a simplex of it. -/
theorem IsCollared.exists_triangulation_extending {X : PLCell.{u}} (hX : X.IsCollared)
    (T : X.BoundaryPLTriangulation) :
    ∃ (T' : X.PLTriangulation)
      (F : (T'.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices ≃o T.triangulation.ι)
      (hK : PreAbstractSimplicialComplex.map
          ((T'.restrictBoundary (T'.lowerSetSubcomplex_le _)
            T'.boundary_eq_image_lowerSetSubcomplex).triangulation.K.toPreAbstractSimplicialComplex)
          F.toEquiv.toEmbedding = T.triangulation.K.toPreAbstractSimplicialComplex),
      ⇑(PLHomeomorph.ofVertexEquiv (s := (T'.restrictBoundary (T'.lowerSetSubcomplex_le _)
        T'.boundary_eq_image_lowerSetSubcomplex).triangulation)
        (t := T.triangulation) F.toEquiv hK) = id ∧
      (∀ s, ((T'.restrictBoundary (T'.lowerSetSubcomplex_le _)
        T'.boundary_eq_image_lowerSetSubcomplex).subcomplex s).map
          F.toEquiv.toEmbedding = T.subcomplex s) ∧
      (T'.lowerSetSubcomplex (LowerSet.Iio ⊤)).IsFull
        T'.triangulation.K.toPreAbstractSimplicialComplex := by
  classical
  obtain ⟨c⟩ := hX.nonempty_boundaryCollar
  obtain ⟨r, G, hG, haffG, N, R, hGN, hGc, hRf, hRQ, hRN, -⟩ :=
    c.exists_isPLMap_id_glueData_triangulation T
  -- The glued triangulation, with level `0` as a full subcomplex whose polyhedron is the
  -- boundary.
  obtain ⟨T', P, hP, hA, F, hK, hF, hS, hfull⟩ : ∃ (T' : X.PLTriangulation)
      (P : PreAbstractSimplicialComplex T'.triangulation.ι)
      (hP : P ≤ T'.triangulation.K.toPreAbstractSimplicialComplex)
      (hA : X.boundary = T'.triangulation.e '' realizationPolyhedron T'.triangulation.K P)
      (F : P.vertices ≃o T.triangulation.ι)
      (hK : (T'.restrictBoundary hP hA).triangulation.K.toPreAbstractSimplicialComplex.map
          F.toEquiv.toEmbedding = T.triangulation.K.toPreAbstractSimplicialComplex),
      ⇑(PLHomeomorph.ofVertexEquiv (s := (T'.restrictBoundary hP hA).triangulation)
        (t := T.triangulation) F.toEquiv hK) = id ∧
      (∀ s, ((T'.restrictBoundary hP hA).subcomplex s).map F.toEquiv.toEmbedding =
        T.subcomplex s) ∧
      P.IsFull T'.triangulation.K.toPreAbstractSimplicialComplex :=
    ⟨PLTriangulation.ofBoundaryEquiv
      (c.isPLMap_id_glueData_triangulation_symm r hGN hGc hRf hRQ hRN)
      (c.glueDataLevelZero_le r hGN hGc hRf hRQ hRN)
      (c.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero r hGN hGc hRf hRQ hRN)
      (c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN).toEquiv
      (c.map_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN)
      (c.coe_ofVertexEquiv_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN), _,
      c.glueDataLevelZero_le r hGN hGc hRf hRQ hRN,
      c.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero r hGN hGc hRf hRQ hRN,
      c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN,
      c.map_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN,
      c.coe_ofVertexEquiv_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN, fun s => by
        rw [Equiv.coe_toEmbedding]
        exact PLTriangulation.map_restrictBoundary_ofBoundaryEquiv_subcomplex _ _ _ _ _ _ s,
      c.isFull_glueDataLevelZero r hGN hGc hRf hRQ hRN⟩
  obtain rfl :=
    T'.eq_lowerSetSubcomplex _ hP (X.boundary_eq_preimage_lowerSet_Iio.symm.trans hA)
  exact ⟨T', F, hK, hF, hS, hfull⟩

end PLCell

end SymplecticGeometry

end
