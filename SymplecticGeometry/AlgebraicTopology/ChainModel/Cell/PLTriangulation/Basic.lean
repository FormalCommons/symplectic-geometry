/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Retriangulation

/-!
# PL triangulations of a cell

Let `M` be a space with an ordered triangulation `t₀` and a map `stratum : M → I` to a preorder.
A **stratified PL triangulation**
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation t₀ stratum`) is a new ordered
triangulation of `M` itself, for which the identity of `M` is a piecewise-linear homeomorphism
from `t₀`, together with, for each `s : I`, a subcomplex whose polyhedron is the closed stratum
`stratum ⁻¹' Iic s`. The space is `M` by the type of the field `triangulation`, so that no
definitional unfolding is needed to compare the two triangulations.

The identity is recorded as the field `isPLMap_id`, that it is piecewise linear from `t₀` to the
new triangulation; the inverse direction follows (`OrderedTriangulation.IsPLMap.symm`), and the
identity as a piecewise-linear homeomorphism is
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.toPLHomeomorph`. A stratified
PL triangulation is determined by its triangulation
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.ext`): the subcomplex of a
stratum consists of the faces whose points all lie in the closed stratum
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mem_subcomplex_iff`).

A **PL triangulation** (`SymplecticGeometry.PLCell.PLTriangulation X`) of a cell `X` is a
stratified PL triangulation for the triangulation and the strata of `X`; it is an `abbrev`, so
that the API above applies to it by dot notation. The PL triangulations of the boundary of a cell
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

## Main definitions

* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`: stratified PL
  triangulations.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.toPLHomeomorph`: the
  identity, as a piecewise-linear homeomorphism from the reference triangulation to a stratified
  PL triangulation.
* `SymplecticGeometry.PLCell.PLTriangulation`: PL triangulations of a cell.
* `SymplecticGeometry.PLCell.PLTriangulation.refl`: the triangulation of a cell, as a PL
  triangulation of it.
* `SymplecticGeometry.PLCell.PLTriangulation.ofRetriangulation`: a retriangulation of the
  triangulation of a cell, as a PL triangulation of it.

## Main results

* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.preimage_Iic`: a closed
  stratum is the image of the polyhedron of its subcomplex.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.subcomplex_mono`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.subcomplex_top`: the
  subcomplexes grow with the stratum, and that of a greatest stratum is the whole triangulating
  complex.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mem_subcomplex_iff`: the
  faces of the subcomplex of a stratum are those of the triangulating complex whose points lie in
  the closed stratum.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.ext`: a stratified PL
  triangulation is determined by its triangulation.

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

namespace OrderedTriangulation

/-! ### Stratified PL triangulations -/

universe u v

variable {M : Type u} [TopologicalSpace M] {I : Type v} [Preorder I]

/-- A **stratified PL triangulation** of a space `M` with an ordered triangulation `t₀` and a map
`stratum : M → I` to a preorder: an ordered triangulation of `M` for which the identity of `M` is
piecewise linear from `t₀`, with, for each `s : I`, a subcomplex of its triangulating complex
whose polyhedron is the closed stratum `stratum ⁻¹' Iic s`. -/
structure StratifiedPLTriangulation (t₀ : OrderedTriangulation M) (stratum : M → I) where
  /-- The new triangulation of `M`. -/
  triangulation : OrderedTriangulation M
  /-- The identity is piecewise linear from the reference triangulation to the new one. -/
  isPLMap_id : t₀.IsPLMap triangulation id
  /-- The subcomplex that triangulates each closed stratum. -/
  subcomplex : I → PreAbstractSimplicialComplex triangulation.ι
  /-- The subcomplexes are subcomplexes of the triangulating complex. -/
  subcomplex_le : ∀ s, subcomplex s ≤ triangulation.K.toPreAbstractSimplicialComplex
  /-- A point lies in the closed stratum of `s` exactly when the inverse of the triangulation
  homeomorphism sends it into the polyhedron of `subcomplex s`. -/
  stratum_le_iff : ∀ x s, stratum x ≤ s ↔
    triangulation.e.symm x ∈
      AbstractSimplicialComplex.realizationPolyhedron triangulation.K (subcomplex s)

namespace StratifiedPLTriangulation

variable {t₀ : OrderedTriangulation M} {stratum : M → I} (T : t₀.StratifiedPLTriangulation stratum)

/-- The identity of `M`, as a piecewise-linear homeomorphism from the reference triangulation to
the triangulation of a stratified PL triangulation. -/
def toPLHomeomorph : PLHomeomorph t₀ T.triangulation where
  toHomeomorph := Homeomorph.refl M
  isPLMap := T.isPLMap_id

@[simp]
theorem coe_toPLHomeomorph : ⇑T.toPLHomeomorph = id :=
  (rfl)

@[simp]
theorem coe_toPLHomeomorph_symm : ⇑T.toPLHomeomorph.symm = id :=
  funext fun x => by simpa using T.toPLHomeomorph.symm_apply_apply x

/-- The identity is piecewise linear from the triangulation of a stratified PL triangulation to
the reference triangulation. -/
theorem isPLMap_id_symm : T.triangulation.IsPLMap t₀ id := by
  simpa using T.toPLHomeomorph.symm.isPLMap_coe

/-- A closed stratum is the image, under the triangulation homeomorphism of a stratified PL
triangulation, of the polyhedron of its subcomplex. -/
theorem preimage_Iic (s : I) :
    stratum ⁻¹' Iic s =
      T.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron T.triangulation.K
        (T.subcomplex s) :=
  T.triangulation.preimage_Iic_of_stratum_le_iff T.stratum_le_iff s

/-- A point lies in the closed stratum of `s` exactly when the support of its barycentric
coordinates in a stratified PL triangulation is a face of the subcomplex of `s`. -/
theorem stratum_le_iff_support_mem (x : M) (s : I) :
    stratum x ≤ s ↔ (T.triangulation.e.symm x).val.support ∈ T.subcomplex s :=
  T.triangulation.stratum_le_iff_support_mem_of_stratum_le_iff T.stratum_le_iff x s

/-- Every face `σ` of the triangulating complex of a stratified PL triangulation is the support of
the barycentric coordinates of some point `x`, and the stratum of such a point lies below `s`
exactly when `σ` is a face of the subcomplex of `s`. -/
theorem exists_support_eq {σ : Finset T.triangulation.ι}
    (hσ : σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex) :
    ∃ x : M, (T.triangulation.e.symm x).val.support = σ ∧
      ∀ s, stratum x ≤ s ↔ σ ∈ T.subcomplex s :=
  T.triangulation.exists_support_eq_of_stratum_le_iff T.stratum_le_iff hσ

/-- A set `σ` is a face of the subcomplex of `s` in a stratified PL triangulation exactly when it
is a face of the triangulating complex and every point `x` whose barycentric coordinates have
support `σ` lies in the closed stratum of `s`. -/
theorem mem_subcomplex_iff {σ : Finset T.triangulation.ι} {s : I} :
    σ ∈ T.subcomplex s ↔ σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex ∧
      ∀ x : M, (T.triangulation.e.symm x).val.support = σ → stratum x ≤ s :=
  T.triangulation.mem_iff_of_stratum_le_iff T.subcomplex_le T.stratum_le_iff

/-- A stratified PL triangulation is determined by its triangulation: the subcomplexes are then
fixed by `mem_subcomplex_iff`. -/
@[ext]
theorem ext {T T' : t₀.StratifiedPLTriangulation stratum}
    (h : T.triangulation = T'.triangulation) : T = T' := by
  cases T with | mk t _ L hL hLs
  cases T' with | mk t' _ L' hL' hL's
  obtain rfl : t = t' := h
  obtain rfl : L = L' := t.eq_of_stratum_le_iff hL hLs hL' hL's
  rfl

/-- The subcomplexes of a stratified PL triangulation are monotone in the stratum. -/
theorem subcomplex_mono {s s' : I} (hss' : s ≤ s') : T.subcomplex s ≤ T.subcomplex s' :=
  T.triangulation.le_of_stratum_le_iff T.subcomplex_le T.stratum_le_iff hss'

/-- The subcomplex of the greatest stratum of a stratified PL triangulation is the whole
triangulating complex. -/
theorem subcomplex_top [OrderTop I] :
    T.subcomplex ⊤ = T.triangulation.K.toPreAbstractSimplicialComplex :=
  T.triangulation.apply_top_of_stratum_le_iff T.subcomplex_le T.stratum_le_iff

end StratifiedPLTriangulation

end OrderedTriangulation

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
    rw [X.stratum_le_iff x s, stratumSubcomplex_eq_subcomplexOver,
      r.mem_realizationPolyhedron_subcomplexOver_iff_e_symm_mem, Homeomorph.apply_symm_apply]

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
