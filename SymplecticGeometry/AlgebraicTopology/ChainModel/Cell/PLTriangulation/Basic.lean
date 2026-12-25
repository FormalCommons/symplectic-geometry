/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Retriangulation
public import SymplecticGeometry.Topology.PL.Triangulation.Stratified

/-!
# PL triangulations of a cell

A **PL triangulation** (`SymplecticGeometry.PLCell.PLTriangulation X`) of a cell `X` is a
stratified PL triangulation
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`, in
`SymplecticGeometry/Topology/PL/Triangulation/Stratified.lean`) for the triangulation and the
strata of `X`: an ordered triangulation of the space of `X` for which the identity is
piecewise linear from that of `X`, with a subcomplex for each stratum whose polyhedron is its
closed stratum. It is an `abbrev`, so that the API of stratified PL triangulations applies to it
by dot notation. The PL triangulations of the boundary of a cell
(`SymplecticGeometry.PLCell.BoundaryPLTriangulation`) are the same structure for the boundary.

Unlike a retriangulation (`SymplecticGeometry.OrderedTriangulation.Retriangulation`), which is a
linear subdivision in the barycentric coordinates of `X`, a PL triangulation need only be related
to that of `X` by a piecewise-linear identity. These are the triangulations of a cell, with its
closed strata as subcomplexes, that Pardon's proof of [Pardon2016, Lemma 8.7.7] extends from the
boundary of a cell to the cell.

Every cell has its own triangulation as a PL triangulation
(`SymplecticGeometry.PLCell.PLTriangulation.refl`), and every retriangulation of the triangulation
of `X`, with its stratum subcomplexes, is one
(`SymplecticGeometry.PLCell.PLTriangulation.ofRetriangulation`), since the stratum subcomplexes of
a retriangulation triangulate the closed strata. The cell that such a PL triangulation triangulates
is `SymplecticGeometry.PLCell.PLTriangulation.toPLCell`.

The file also reads the strata of any stratified PL triangulation on a retriangulation of its
triangulation, through the subcomplexes over its own
(`OrderedTriangulation.StratifiedPLTriangulation.stratum_le_iff_mem_subcomplexOver`);
`ofRetriangulation` is the case of `refl`.

## Main definitions

* `SymplecticGeometry.PLCell.PLTriangulation`: PL triangulations of a cell.
* `SymplecticGeometry.PLCell.PLTriangulation.refl`: the triangulation of a cell, as a PL
  triangulation of it.
* `SymplecticGeometry.PLCell.PLTriangulation.ofRetriangulation`: a retriangulation of the
  triangulation of a cell, as a PL triangulation of it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open Geometry.SimplicialComplex (Vertex)

namespace SymplecticGeometry

namespace OrderedTriangulation.StratifiedPLTriangulation

variable {M : Type*} [TopologicalSpace M] {I : Type*} [Preorder I] {t₀ : OrderedTriangulation M}
  {stratum : M → I} (T : t₀.StratifiedPLTriangulation stratum)

/-- **The strata of a stratified PL triangulation, read on a retriangulation.** For a stratified
PL triangulation `T` and a retriangulation `r` of its triangulation, a point `x` lies in the
closed stratum of `s` exactly when the inverse of the homeomorphism of `r` sends it into the
polyhedron of the subcomplex of `r` over the subcomplex of `s` in `T`. -/
theorem stratum_le_iff_mem_subcomplexOver (r : T.triangulation.Retriangulation) (x : M) (s : I) :
    stratum x ≤ s ↔ r.toOrderedTriangulation.e.symm x ∈
      AbstractSimplicialComplex.realizationPolyhedron r.toOrderedTriangulation.K
        (r.subcomplexOver (T.subcomplex s)) := by
  rw [r.mem_realizationPolyhedron_subcomplexOver_iff_e_symm_mem, Homeomorph.apply_symm_apply,
    T.stratum_le_iff]

end OrderedTriangulation.StratifiedPLTriangulation

namespace PLCell

universe u

/-! ### PL triangulations of a cell -/

/-- A **PL triangulation** of a cell `X`: an ordered triangulation of the underlying space of `X`
for which the identity is piecewise linear from the triangulation of `X`, with, for each stratum
`s`, a subcomplex of its triangulating complex whose polyhedron is the closed stratum of `s`; that
is, a stratified PL triangulation for the triangulation and the strata of `X`. -/
abbrev PLTriangulation (X : PLCell.{u}) :=
  X.triangulation.StratifiedPLTriangulation X.stratum

namespace PLTriangulation

variable {X : PLCell.{u}}

/-! ### The triangulation of the cell -/

variable (X) in
/-- The triangulation of a cell, with the subcomplexes of its strata, as a PL triangulation of the
cell. The body is exposed so that its triangulation and subcomplexes are those of `X` by
definition, and it is `implicit_reducible`, so that `simp` sees the vertex type of
`(refl X).triangulation` as that of `X.triangulation` and closes goals such as
`(refl X).subcomplex s = X.subcomplex s`. -/
@[expose, implicit_reducible]
def refl : X.PLTriangulation where
  triangulation := X.triangulation
  isPLMap_id := OrderedTriangulation.isPLMap_id _
  subcomplex := X.subcomplex
  subcomplex_le := X.subcomplex_le
  stratum_le_iff := X.stratum_le_iff

instance : Inhabited X.PLTriangulation :=
  ⟨refl X⟩

variable (X)

@[simp]
theorem refl_triangulation : (refl X).triangulation = X.triangulation :=
  (rfl)

@[simp]
theorem refl_subcomplex (s : X.Idx) : (refl X).subcomplex s = X.subcomplex s :=
  (rfl)

@[simp]
theorem refl_toPLHomeomorph :
    (refl X).toPLHomeomorph = OrderedTriangulation.PLHomeomorph.refl X.triangulation :=
  DFunLike.coe_injective <|
    (refl X).coe_toPLHomeomorph.trans (OrderedTriangulation.PLHomeomorph.coe_refl _).symm

theorem default_eq_refl : (default : X.PLTriangulation) = refl X :=
  (rfl)

/-! ### Retriangulations -/

variable {X}
/-- A retriangulation `r` of the triangulation of a cell `X`, as a PL triangulation of `X`: the
ordered triangulation that `r` gives, with the stratum subcomplexes of `r`. The body is exposed so
that its triangulation and subcomplexes are `r.toOrderedTriangulation` and `stratumSubcomplex r` by
definition. Since `Retriangulation.toOrderedTriangulation` is `implicit_reducible`, `simp` sees the
vertex type of that triangulation as `Vertex r.complex`, the type that `stratumSubcomplex r` lives
on, and closes goals such as `(ofRetriangulation r).subcomplex s = stratumSubcomplex r s`.

The definition is `implicit_reducible` and not reducible, so that `simp` does not reduce
`(ofRetriangulation r).triangulation` to `r.toOrderedTriangulation` and the simp lemmas about an
arbitrary `T : X.PLTriangulation`, such as `coe_toPLHomeomorph` and `mem_boundarySubcomplex_iff`,
still apply to `ofRetriangulation r`. Then `ofRetriangulation_toPLHomeomorph` is not a simp lemma:
`simp` would rewrite with it before `coe_toPLHomeomorph`, and could not simplify
`r.toPLHomeomorph.symm x` further, since the coercion's type still names
`(ofRetriangulation r).triangulation`. -/
@[expose, implicit_reducible]
def ofRetriangulation (r : X.triangulation.Retriangulation) : X.PLTriangulation where
  triangulation := r.toOrderedTriangulation
  isPLMap_id := r.isPLMap_id_symm
  subcomplex := stratumSubcomplex r
  subcomplex_le := stratumSubcomplex_le r
  stratum_le_iff x s := by
    rw [stratumSubcomplex_eq_subcomplexOver, ← refl_subcomplex]
    -- `r` is a retriangulation of `(refl X).triangulation`, which is `X.triangulation` by `rfl`.
    exact (refl X).stratum_le_iff_mem_subcomplexOver r x s

variable (r : X.triangulation.Retriangulation)

@[simp]
theorem ofRetriangulation_triangulation :
    (ofRetriangulation r).triangulation = r.toOrderedTriangulation :=
  (rfl)

@[simp]
theorem ofRetriangulation_subcomplex (s : X.Idx) :
    (ofRetriangulation r).subcomplex s = stratumSubcomplex r s :=
  (rfl)

theorem ofRetriangulation_toPLHomeomorph :
    (ofRetriangulation r).toPLHomeomorph = r.toPLHomeomorph.symm :=
  DFunLike.coe_injective <|
    (ofRetriangulation r).coe_toPLHomeomorph.trans r.coe_toPLHomeomorph_symm.symm

end PLTriangulation

end PLCell

end SymplecticGeometry

end
