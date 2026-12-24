/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Basic
import SymplecticGeometry.Topology.PL.Triangulation.Simplicial

/-!
# The cell triangulated by a PL triangulation

A PL triangulation `T` of a cell `X` (`SymplecticGeometry.PLCell.PLTriangulation`) triangulates
a cell `T.toPLCell` (`SymplecticGeometry.PLCell.PLTriangulation.toPLCell`) with the underlying
space, strata and dimensions of `X`, the triangulation of `T` and its subcomplexes, and the
identity of the underlying space is an isomorphism of cells from `X` to it
(`SymplecticGeometry.PLCell.PLTriangulation.isoToPLCell`).

What has to be shown are the pseudomanifold conditions on the subcomplexes of `T`. The identity
from the triangulation of `X` to that of `T` is a piecewise-linear homeomorphism, so it is induced
by a bijection `g` of the vertices of retriangulations `r` of `X` and `r'` of `T`
(`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.exists_retriangulation_ofVertexEquiv_eq`).
The stratum subcomplexes of `r` and the subcomplexes of `r'` over those of `T` both triangulate
the closed strata of `X`, and a bijection of vertices that induces the identity carries one such
family onto the other (`SymplecticGeometry.OrderedTriangulation.map_eq_of_stratum_le_iff`). So
`g` carries the stratum subcomplexes of `r` onto the subcomplexes of `r'` over those of `T`
(`SymplecticGeometry.PLCell.PLTriangulation.exists_retriangulation_map_stratumSubcomplex_eq`).
The conditions hold for the former since `r` triangulates a cell
(`SymplecticGeometry.OrderedTriangulation.Retriangulation.toPLCell`); they pass along `g`, and
from the subcomplexes of `r'` over those of `T` to the subcomplexes of `T`
(`SymplecticGeometry.OrderedTriangulation.Retriangulation.isPseudomanifold_subcomplexOver_iff`,
`OrderedTriangulation.Retriangulation.forall_mem_pseudomanifoldBoundary_subcomplexOver_iff`).

For the triangulation of `X` itself this gives `X` back
(`SymplecticGeometry.PLCell.PLTriangulation.toPLCell_refl`), and for a retriangulation `r` the
cell `r.toPLCell` (`SymplecticGeometry.PLCell.PLTriangulation.toPLCell_ofRetriangulation`), with
the same isomorphism from `X`
(`SymplecticGeometry.PLCell.PLTriangulation.isoToPLCell_ofRetriangulation`).

## Main definitions

* `SymplecticGeometry.PLCell.PLTriangulation.toPLCell`: the cell triangulated by a PL
  triangulation.
* `SymplecticGeometry.PLCell.PLTriangulation.isoToPLCell`: the isomorphism of cells, whose map is
  the identity, from a cell to the cell triangulated by a PL triangulation of it.

## Main results

* `SymplecticGeometry.PLCell.PLTriangulation.isPseudomanifold_subcomplex`,
  `SymplecticGeometry.PLCell.PLTriangulation.mem_pseudomanifoldBoundary_subcomplex_iff`: the
  subcomplexes of a PL triangulation of a cell satisfy the pseudomanifold conditions of a cell.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLCell_ofRetriangulation`: a retriangulation, as a
  PL triangulation, triangulates the same cell as it does as a retriangulation.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open CategoryTheory Set
open Geometry.SimplicialComplex (Vertex)

namespace SymplecticGeometry

open OrderedTriangulation (Retriangulation PLHomeomorph)

namespace PLCell

namespace PLTriangulation

universe u

variable {X : PLCell.{u}} (T : X.PLTriangulation)

/-- The subcomplexes of a PL triangulation `T` of a cell `X` become those of a retriangulation of
`X` after retriangulating `T`: there are retriangulations `r` of the triangulation of `X` and `r'`
of that of `T`, and a bijection `g` of their vertices, such that `g` carries the stratum
subcomplex of `r` at each `s` onto the subcomplex of `r'` over the subcomplex of `s` in `T`. -/
theorem exists_retriangulation_map_stratumSubcomplex_eq :
    ∃ (r : X.triangulation.Retriangulation) (r' : T.triangulation.Retriangulation)
      (g : Vertex r.complex ≃ Vertex r'.complex),
      ∀ s, (stratumSubcomplex r s).map g = r'.subcomplexOver (T.subcomplex s) := by
  obtain ⟨r, r', g, hg, hgT⟩ :=
    PLHomeomorph.exists_retriangulation_ofVertexEquiv_eq T.toPLHomeomorph
  refine ⟨r, r', g, OrderedTriangulation.map_eq_of_stratum_le_iff (stratum := X.stratum) g hg
    (fun x => ?_) r.toPLCell.subcomplex_le r.toPLCell.stratum_le_iff
    (fun s => r'.subcomplexOver_le _) (fun x s => ?_)⟩
  · have := PLHomeomorph.e_symm_ofVertexEquiv_apply_val g hg x
    rwa [hgT, coe_toPLHomeomorph, id] at this
  · rw [Retriangulation.mem_realizationPolyhedron_subcomplexOver_iff_e_symm_mem,
      Homeomorph.apply_symm_apply, T.stratum_le_iff]

/-- **The subcomplexes of a PL triangulation are pseudomanifolds.** For a PL triangulation `T` of
a cell `X`, the subcomplex of `s` in `T` is a pseudomanifold of dimension `X.dim s`. -/
theorem isPseudomanifold_subcomplex (s : X.Idx) :
    (T.subcomplex s).IsPseudomanifold (X.dim s) := by
  obtain ⟨r, r', g, hg⟩ := T.exists_retriangulation_map_stratumSubcomplex_eq
  rw [← r'.isPseudomanifold_subcomplexOver_iff (T.subcomplex_le s), ← hg,
    PreAbstractSimplicialComplex.isPseudomanifold_map_iff g.injective]
  exact isPseudomanifold_stratumSubcomplex r s

/-- For a PL triangulation `T` of a cell `X`, a face lies in the boundary subcomplex of the
subcomplex of `s` in `T`, as a pseudomanifold of dimension `X.dim s`, exactly when it is a face of
the subcomplex in `T` of some stratum `t < s`. -/
theorem mem_pseudomanifoldBoundary_subcomplex_iff (s : X.Idx) (σ : Finset T.triangulation.ι) :
    σ ∈ (T.subcomplex s).pseudomanifoldBoundary (X.dim s) ↔ ∃ t < s, σ ∈ T.subcomplex t := by
  classical
  obtain ⟨r, r', g, hg⟩ := T.exists_retriangulation_map_stratumSubcomplex_eq
  refine (r'.forall_mem_pseudomanifoldBoundary_subcomplexOver_iff T.subcomplex
    (T.subcomplex_le s) (fun _ hu => T.subcomplex_mono hu.le)
    (T.isPseudomanifold_subcomplex s).isPure).1 (fun σ' => ?_) σ
  simp only [← hg, PreAbstractSimplicialComplex.pseudomanifoldBoundary_map g.injective]
  rw [← g.symm_symm]
  simp only [PreAbstractSimplicialComplex.mem_map_equiv_symm_iff]
  exact mem_pseudomanifoldBoundary_stratumSubcomplex_iff r s

/-! ### The cell triangulated by a PL triangulation -/

/-- The **cell triangulated by a PL triangulation** `T` of a cell `X`: the underlying space,
strata, order of the strata and dimensions of `X`, with the triangulation of `T` and the subcomplex
of `s` in `T` as the subcomplex of `s`. The definition is exposed and reducible, so that the
underlying space and the index poset are those of `X`, and the vertices those of `T`, by
definition and also for instance search and `simp`. -/
@[expose, reducible]
def toPLCell : PLCell.{u} where
  carrier := X
  triangulation := T.triangulation
  Idx := X.Idx
  stratum := X.stratum
  subcomplex := T.subcomplex
  subcomplex_le := T.subcomplex_le
  stratum_le_iff := T.stratum_le_iff
  closure_preimage_singleton := X.closure_preimage_singleton
  dim := X.dim
  isPseudomanifold := T.isPseudomanifold_subcomplex
  mem_pseudomanifoldBoundary_iff := T.mem_pseudomanifoldBoundary_subcomplex_iff

/-- The cell triangulated by a PL triangulation `T` is triangulated by `T`. -/
@[simp]
theorem toPLCell_triangulation : T.toPLCell.triangulation = T.triangulation :=
  (rfl)

/-- A point of the cell triangulated by a PL triangulation of `X` has its stratum in `X`. -/
@[simp]
theorem toPLCell_stratum (x : T.toPLCell) : T.toPLCell.stratum x = X.stratum x :=
  (rfl)

/-- The subcomplex of `s` of the cell triangulated by a PL triangulation `T` is the subcomplex of
`s` in `T`. -/
@[simp]
theorem toPLCell_subcomplex (s : T.toPLCell.Idx) : T.toPLCell.subcomplex s = T.subcomplex s :=
  (rfl)

/-- The strata of the cell triangulated by a PL triangulation of `X` have their dimensions in
`X`. -/
@[simp]
theorem toPLCell_dim (s : T.toPLCell.Idx) : T.toPLCell.dim s = X.dim s :=
  (rfl)

/-- The **isomorphism of cells** from `X` to the cell triangulated by a PL triangulation `T`: the
identity of the underlying space, as the piecewise-linear homeomorphism `T.toPLHomeomorph`, and
the identity of the strata. -/
def isoToPLCell : X ⟶ T.toPLCell where
  toPLHomeomorph := T.toPLHomeomorph
  idxIso := OrderIso.refl X.Idx
  stratum_apply' x := by simp

/-- The piecewise-linear homeomorphism underlying the isomorphism from `X` to the cell
triangulated by a PL triangulation `T` is the identity of the underlying space, from the
triangulation of `X` to that of `T`. -/
@[simp]
theorem isoToPLCell_toPLHomeomorph : T.isoToPLCell.toPLHomeomorph = T.toPLHomeomorph :=
  (rfl)

/-- The isomorphism from `X` to the cell triangulated by a PL triangulation maps a point to
itself. -/
@[simp]
theorem isoToPLCell_apply (x : X) : T.isoToPLCell x = x := by
  rw [← Iso.coe_toPLHomeomorph, isoToPLCell_toPLHomeomorph, coe_toPLHomeomorph, id]

/-- The inverse of the isomorphism from `X` to the cell triangulated by a PL triangulation maps a
point to itself. -/
@[simp]
theorem inv_isoToPLCell_apply (x : X) : inv T.isoToPLCell x = x := by
  simpa using IsIso.hom_inv_id_apply T.isoToPLCell x

/-- The isomorphism from `X` to the cell triangulated by a PL triangulation maps the stratum of
index `s` to that of index `s`. -/
@[simp]
theorem isoToPLCell_idxIso : T.isoToPLCell.idxIso = OrderIso.refl X.Idx :=
  (rfl)

/-! ### The triangulation of the cell and retriangulations -/

variable (X) in
/-- The cell triangulated by the triangulation of `X`, as a PL triangulation of `X`, is `X`. -/
@[simp]
theorem toPLCell_refl : (refl X).toPLCell = X :=
  (rfl)

variable (r : X.triangulation.Retriangulation)

/-- The cell triangulated by a retriangulation `r`, as a PL triangulation, is the cell
triangulated by `r` (`OrderedTriangulation.Retriangulation.toPLCell`): both have the underlying
space, strata and dimensions of `X`, the triangulation that `r` gives and the stratum subcomplexes
of `r`. -/
@[simp]
theorem toPLCell_ofRetriangulation : (ofRetriangulation r).toPLCell = r.toPLCell :=
  (rfl)

/-- The isomorphism from `X` to the cell triangulated by a retriangulation `r`, as a PL
triangulation, is the isomorphism from `X` to the cell triangulated by `r`
(`OrderedTriangulation.Retriangulation.isoToPLCell`); the two cells are equal by
`toPLCell_ofRetriangulation`. -/
theorem isoToPLCell_ofRetriangulation :
    (ofRetriangulation r).isoToPLCell = r.isoToPLCell :=
  Iso.ext fun x => (isoToPLCell_apply _ x).trans (r.isoToPLCell_apply x).symm

end PLTriangulation

end PLCell

end SymplecticGeometry

end
