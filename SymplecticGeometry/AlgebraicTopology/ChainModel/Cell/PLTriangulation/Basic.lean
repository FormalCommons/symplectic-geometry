/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Retriangulation

/-!
# PL triangulations of a cell

A **PL triangulation** (`SymplecticGeometry.PLCell.PLTriangulation X`) of a cell `X` is a new
ordered triangulation of the underlying space of `X` itself, for which the identity of that space
is a piecewise-linear homeomorphism from the triangulation of `X`, together with, for each stratum
`s`, a subcomplex whose polyhedron is the closed stratum of `s`. The space is the carrier of `X`
by the type of the field `triangulation`, so that no definitional unfolding is needed to compare
the two triangulations.

The identity is recorded as the field `isPLMap_id`, that it is piecewise linear from the
triangulation of `X` to the new one; the inverse direction follows
(`OrderedTriangulation.IsPLMap.symm`), and the identity as a piecewise-linear homeomorphism is
`SymplecticGeometry.PLCell.PLTriangulation.toPLHomeomorph`.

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

A PL triangulation is determined by its triangulation
(`SymplecticGeometry.PLCell.PLTriangulation.ext`): the subcomplex of a stratum consists of the
faces whose points all lie in the closed stratum
(`SymplecticGeometry.PLCell.PLTriangulation.mem_subcomplex_iff`).

## Main definitions

* `SymplecticGeometry.PLCell.PLTriangulation`: PL triangulations of a cell.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLHomeomorph`: the identity of the cell, as a
  piecewise-linear homeomorphism from the triangulation of the cell to a PL triangulation.
* `SymplecticGeometry.PLCell.PLTriangulation.refl`: the triangulation of a cell, as a PL
  triangulation of it.
* `SymplecticGeometry.PLCell.PLTriangulation.ofRetriangulation`: a retriangulation of the
  triangulation of a cell, as a PL triangulation of it.

## Main results

* `SymplecticGeometry.PLCell.PLTriangulation.preimage_Iic`: a closed stratum is the image of the
  polyhedron of its subcomplex.
* `SymplecticGeometry.PLCell.PLTriangulation.subcomplex_mono`,
  `SymplecticGeometry.PLCell.PLTriangulation.subcomplex_top`: the subcomplexes grow with the
  stratum, and that of the greatest stratum is the whole triangulating complex.
* `SymplecticGeometry.PLCell.PLTriangulation.mem_subcomplex_iff`: the faces of the subcomplex of
  a stratum are those of the triangulating complex whose points lie in the closed stratum.
* `SymplecticGeometry.PLCell.PLTriangulation.ext`: a PL triangulation is determined by its
  triangulation.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open Set
open Geometry.SimplicialComplex (Vertex)

namespace SymplecticGeometry

namespace PLCell

universe u

/-- A **PL triangulation** of a cell `X`: an ordered triangulation of the underlying space of `X`
for which the identity is piecewise linear from the triangulation of `X`, with, for each stratum
`s`, a subcomplex of its triangulating complex whose polyhedron is the closed stratum of `s`. -/
structure PLTriangulation (X : PLCell.{u}) where
  /-- The new triangulation of the underlying space of the cell. -/
  triangulation : OrderedTriangulation X
  /-- The identity is piecewise linear from the triangulation of the cell to the new one. -/
  isPLMap_id : X.triangulation.IsPLMap triangulation id
  /-- The subcomplex that triangulates each closed stratum. -/
  subcomplex : X.Idx → PreAbstractSimplicialComplex triangulation.ι
  /-- The subcomplexes are subcomplexes of the triangulating complex. -/
  subcomplex_le : ∀ s, subcomplex s ≤ triangulation.K.toPreAbstractSimplicialComplex
  /-- A point lies in the closed stratum of `s` exactly when the inverse of the triangulation
  homeomorphism sends it into the polyhedron of `subcomplex s`. -/
  stratum_le_iff : ∀ x s, X.stratum x ≤ s ↔
    triangulation.e.symm x ∈
      AbstractSimplicialComplex.realizationPolyhedron triangulation.K (subcomplex s)

namespace PLTriangulation

variable {X : PLCell.{u}} (T : X.PLTriangulation)

/-- The identity of a cell, as a piecewise-linear homeomorphism from the triangulation of the cell
to a PL triangulation of it. -/
def toPLHomeomorph : OrderedTriangulation.PLHomeomorph X.triangulation T.triangulation where
  toHomeomorph := Homeomorph.refl X
  isPLMap := T.isPLMap_id

@[simp]
theorem coe_toPLHomeomorph : ⇑T.toPLHomeomorph = id :=
  (rfl)

@[simp]
theorem coe_toPLHomeomorph_symm : ⇑T.toPLHomeomorph.symm = id :=
  funext fun x => by simpa using T.toPLHomeomorph.symm_apply_apply x

/-- The identity is piecewise linear from a PL triangulation of a cell to the triangulation of
the cell. -/
theorem isPLMap_id_symm : T.triangulation.IsPLMap X.triangulation id := by
  simpa using T.toPLHomeomorph.symm.isPLMap_coe

/-- A closed stratum of a cell is the image, under the triangulation homeomorphism of a PL
triangulation, of the polyhedron of its subcomplex. -/
theorem preimage_Iic (s : X.Idx) :
    X.stratum ⁻¹' Iic s =
      T.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron T.triangulation.K
        (T.subcomplex s) :=
  T.triangulation.preimage_Iic_of_stratum_le_iff T.stratum_le_iff s

/-- A point lies in the closed stratum of `s` exactly when the support of its barycentric
coordinates in a PL triangulation is a face of the subcomplex of `s`. -/
theorem stratum_le_iff_support_mem (x : X) (s : X.Idx) :
    X.stratum x ≤ s ↔ (T.triangulation.e.symm x).val.support ∈ T.subcomplex s :=
  T.triangulation.stratum_le_iff_support_mem_of_stratum_le_iff T.stratum_le_iff x s

/-- Every face `σ` of the triangulating complex of a PL triangulation is the support of the
barycentric coordinates of some point `x`, and the stratum of such a point lies below `s` exactly
when `σ` is a face of the subcomplex of `s`. -/
theorem exists_support_eq {σ : Finset T.triangulation.ι}
    (hσ : σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex) :
    ∃ x : X, (T.triangulation.e.symm x).val.support = σ ∧
      ∀ s, X.stratum x ≤ s ↔ σ ∈ T.subcomplex s :=
  T.triangulation.exists_support_eq_of_stratum_le_iff T.stratum_le_iff hσ

/-- A set `σ` is a face of the subcomplex of `s` in a PL triangulation exactly when it is a face
of the triangulating complex and every point `x` whose barycentric coordinates have support `σ`
lies in the closed stratum of `s`. -/
theorem mem_subcomplex_iff {σ : Finset T.triangulation.ι} {s : X.Idx} :
    σ ∈ T.subcomplex s ↔ σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex ∧
      ∀ x : X, (T.triangulation.e.symm x).val.support = σ → X.stratum x ≤ s :=
  T.triangulation.mem_iff_of_stratum_le_iff T.subcomplex_le T.stratum_le_iff

/-- A PL triangulation of a cell is determined by its triangulation: the subcomplexes are then
fixed by `mem_subcomplex_iff`. -/
@[ext]
theorem ext {T T' : X.PLTriangulation} (h : T.triangulation = T'.triangulation) : T = T' := by
  cases T with | mk t _ L hL hLs
  cases T' with | mk t' _ L' hL' hL's
  obtain rfl : t = t' := h
  obtain rfl : L = L' := funext fun s => le_antisymm
    (fun σ hσ => (t.mem_iff_of_stratum_le_iff hL' hL's).mpr
      ((t.mem_iff_of_stratum_le_iff hL hLs).mp hσ))
    (fun σ hσ => (t.mem_iff_of_stratum_le_iff hL hLs).mpr
      ((t.mem_iff_of_stratum_le_iff hL' hL's).mp hσ))
  rfl

/-- The subcomplexes of a PL triangulation are monotone in the stratum. -/
theorem subcomplex_mono {s t : X.Idx} (hst : s ≤ t) : T.subcomplex s ≤ T.subcomplex t :=
  T.triangulation.le_of_stratum_le_iff T.subcomplex_le T.stratum_le_iff hst

/-- The subcomplex of the greatest stratum of a PL triangulation is the whole triangulating
complex. -/
theorem subcomplex_top :
    T.subcomplex ⊤ = T.triangulation.K.toPreAbstractSimplicialComplex :=
  T.triangulation.apply_top_of_stratum_le_iff T.subcomplex_le T.stratum_le_iff

/-! ### The triangulation of the cell -/

variable (X) in
/-- The triangulation of a cell, with the subcomplexes of its strata, as a PL triangulation of the
cell. The body is exposed so that its triangulation and subcomplexes are those of `X` by
definition, and it is `instance_reducible`, so that `simp` sees the vertex type of
`(refl X).triangulation` as that of `X.triangulation` and closes goals such as
`(refl X).subcomplex s = X.subcomplex s`. -/
@[expose, instance_reducible]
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
    (coe_toPLHomeomorph _).trans (OrderedTriangulation.PLHomeomorph.coe_refl _).symm

theorem default_eq_refl : (default : X.PLTriangulation) = refl X :=
  (rfl)

/-! ### Retriangulations -/

variable {X}
/-- A retriangulation `r` of the triangulation of a cell `X`, as a PL triangulation of `X`: the
ordered triangulation that `r` gives, with the stratum subcomplexes of `r`. The body is exposed so
that its triangulation and subcomplexes are `r.toOrderedTriangulation` and `stratumSubcomplex r` by
definition. The vertex type of the triangulation is given as `Vertex r.complex`, the type that
`stratumSubcomplex r` lives on, and the definition is `instance_reducible`, so that `simp` can
close goals such as `(ofRetriangulation r).subcomplex s = stratumSubcomplex r s`. -/
@[expose, instance_reducible]
def ofRetriangulation (r : X.triangulation.Retriangulation) : X.PLTriangulation where
  triangulation := { r.toOrderedTriangulation with ι := Vertex r.complex }
  isPLMap_id := r.isPLMap_id_symm
  subcomplex := stratumSubcomplex r
  subcomplex_le := stratumSubcomplex_le r
  stratum_le_iff x s := by
    have h : X.stratum x ≤ s ↔ r.toOrderedTriangulation.e.symm x ∈
        AbstractSimplicialComplex.realizationPolyhedron r.toOrderedTriangulation.K
          (stratumSubcomplex r s) := by
      rw [X.stratum_le_iff x s, stratumSubcomplex_eq_subcomplexOver,
        r.mem_realizationPolyhedron_subcomplexOver_iff_e_symm_mem,
        Homeomorph.apply_symm_apply]
    -- The goal states `h` for the triangulation of `ofRetriangulation r`, whose fields `K` and
    -- `e` are those of `r.toOrderedTriangulation` by definition.
    exact h

variable (r : X.triangulation.Retriangulation)

@[simp]
theorem ofRetriangulation_triangulation :
    (ofRetriangulation r).triangulation = r.toOrderedTriangulation :=
  (rfl)

@[simp]
theorem ofRetriangulation_subcomplex (s : X.Idx) :
    (ofRetriangulation r).subcomplex s = stratumSubcomplex r s :=
  (rfl)

@[simp]
theorem ofRetriangulation_toPLHomeomorph :
    (ofRetriangulation r).toPLHomeomorph = r.toPLHomeomorph.symm :=
  DFunLike.coe_injective <|
    (coe_toPLHomeomorph _).trans r.coe_toPLHomeomorph_symm.symm

end PLTriangulation

end PLCell

end SymplecticGeometry

end
