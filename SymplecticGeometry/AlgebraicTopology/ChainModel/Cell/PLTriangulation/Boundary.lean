/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Basic

/-!
# PL triangulations of the boundary of a cell

A **PL triangulation of the boundary** (`SymplecticGeometry.PLCell.BoundaryPLTriangulation X`) of
a cell `X` is an ordered triangulation of the boundary `X.boundary` (the union of the proper
closed strata, `SymplecticGeometry.PLCell.boundary`) for which the identity of `X.boundary` is a
piecewise-linear homeomorphism from the boundary triangulation `X.boundaryTriangulation`,
together with, for each stratum `s`, a subcomplex whose polyhedron is the set of points of the
boundary that lie in the closed stratum of `s`. For a proper stratum `s` this is the closed
stratum itself; for the greatest stratum it is the whole boundary, and the subcomplex is the
whole triangulating complex (`SymplecticGeometry.PLCell.BoundaryPLTriangulation.subcomplex_top`).
The structure and its API follow those of PL triangulations of a cell
(`SymplecticGeometry.PLCell.PLTriangulation`), with the boundary in place of the cell.

The boundary of a cell is triangulated by a subcomplex of every PL triangulation `T` of the cell:
the supremum of the subcomplexes of the proper strata
(`SymplecticGeometry.PLCell.PLTriangulation.boundarySubcomplex`,
`SymplecticGeometry.PLCell.PLTriangulation.boundary_eq_image`), and it is the only subcomplex
with that polyhedron (`SymplecticGeometry.PLCell.PLTriangulation.eq_boundarySubcomplex`). The
restriction of `T` to such a subcomplex, through `SymplecticGeometry.OrderedTriangulation.restrict`,
is a PL triangulation of the boundary
(`SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary`); for the triangulation of `X`
itself it is the boundary triangulation
(`SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary_refl`).

An isomorphism of cells `f : X ⟶ Y` restricts to a piecewise-linear homeomorphism of the
boundaries (`SymplecticGeometry.PLCell.Iso.boundaryPLHomeomorph`) that maps closed strata to
closed strata through `f.idxIso`. Carrying a PL triangulation of the boundary of `X` along it
gives one of the boundary of `Y` (`SymplecticGeometry.PLCell.BoundaryPLTriangulation.map`),
compatibly with identities and composites.

These are the triangulations of the boundary of a cell, with its proper closed strata as
subcomplexes, that Pardon's proof of [Pardon2016, Lemma 8.7.7] extends over the cell.

## Main definitions

* `SymplecticGeometry.PLCell.BoundaryPLTriangulation`: PL triangulations of the boundary of a
  cell.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.toPLHomeomorph`: the identity of the
  boundary, as a piecewise-linear homeomorphism from the boundary triangulation to a PL
  triangulation of the boundary.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.refl`: the boundary triangulation, as a PL
  triangulation of the boundary.
* `SymplecticGeometry.PLCell.PLTriangulation.boundarySubcomplex`: the subcomplex of a PL
  triangulation of a cell that triangulates the boundary.
* `SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary`: the restriction of a PL
  triangulation of a cell to the boundary.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.map`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.mapEquiv`: the transport of PL
  triangulations of the boundary along an isomorphism of cells, and the equivalence it gives.

## Main results

* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.mem_subcomplex_iff`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.ext`: the subcomplexes are determined by the
  triangulation, and so is a PL triangulation of the boundary.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.subcomplex_mono`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.subcomplex_top`: the subcomplexes grow with
  the stratum, and that of the greatest stratum is the whole triangulating complex.
* `SymplecticGeometry.PLCell.PLTriangulation.boundary_eq_image`,
  `SymplecticGeometry.PLCell.PLTriangulation.eq_boundarySubcomplex`: the boundary is the
  polyhedron of the boundary subcomplex, and of no other subcomplex.
* `SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary_refl`: the restriction of the
  triangulation of the cell to the boundary is the boundary triangulation.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.map_id`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.map_comp`: transport along the identity is
  the identity, and transport along a composite is the composite of the transports.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.map_inv_map`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.map_map_inv`: transport along `inv f` undoes
  transport along `f`, and the reverse.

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

namespace SymplecticGeometry

namespace PLCell

universe u

/-- A **PL triangulation of the boundary** of a cell `X`: an ordered triangulation of the
boundary of `X` for which the identity is piecewise linear from the boundary triangulation of
`X`, with, for each stratum `s`, a subcomplex of its triangulating complex whose polyhedron is the
set of points of the boundary that lie in the closed stratum of `s`. -/
structure BoundaryPLTriangulation (X : PLCell.{u}) where
  /-- The new triangulation of the boundary of the cell. -/
  triangulation : OrderedTriangulation X.boundary
  /-- The identity is piecewise linear from the boundary triangulation to the new one. -/
  isPLMap_id : X.boundaryTriangulation.IsPLMap triangulation id
  /-- The subcomplex that triangulates the part of each closed stratum in the boundary. -/
  subcomplex : X.Idx → PreAbstractSimplicialComplex triangulation.ι
  /-- The subcomplexes are subcomplexes of the triangulating complex. -/
  subcomplex_le : ∀ s, subcomplex s ≤ triangulation.K.toPreAbstractSimplicialComplex
  /-- A point of the boundary lies in the closed stratum of `s` exactly when the inverse of the
  triangulation homeomorphism sends it into the polyhedron of `subcomplex s`. -/
  stratum_le_iff : ∀ (x : X.boundary) s, X.stratum x ≤ s ↔
    triangulation.e.symm x ∈
      AbstractSimplicialComplex.realizationPolyhedron triangulation.K (subcomplex s)

namespace BoundaryPLTriangulation

variable {X : PLCell.{u}} (T : X.BoundaryPLTriangulation)

/-- The identity of the boundary of a cell, as a piecewise-linear homeomorphism from the boundary
triangulation to a PL triangulation of the boundary. -/
def toPLHomeomorph :
    OrderedTriangulation.PLHomeomorph X.boundaryTriangulation T.triangulation where
  toHomeomorph := Homeomorph.refl X.boundary
  isPLMap := T.isPLMap_id

@[simp]
theorem coe_toPLHomeomorph : ⇑T.toPLHomeomorph = id :=
  (rfl)

@[simp]
theorem coe_toPLHomeomorph_symm : ⇑T.toPLHomeomorph.symm = id :=
  funext fun x => by simpa using T.toPLHomeomorph.symm_apply_apply x

/-- The identity is piecewise linear from a PL triangulation of the boundary of a cell to the
boundary triangulation. -/
theorem isPLMap_id_symm : T.triangulation.IsPLMap X.boundaryTriangulation id := by
  simpa using T.toPLHomeomorph.symm.isPLMap_coe

/-- The points of the boundary of a cell in the closed stratum of `s` are the image, under the
triangulation homeomorphism of a PL triangulation of the boundary, of the polyhedron of the
subcomplex of `s`. -/
theorem preimage_Iic (s : X.Idx) :
    (fun x : X.boundary => X.stratum x) ⁻¹' Iic s =
      T.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron T.triangulation.K
        (T.subcomplex s) :=
  T.triangulation.preimage_Iic_of_stratum_le_iff T.stratum_le_iff s

/-- A point of the boundary lies in the closed stratum of `s` exactly when the support of its
barycentric coordinates in a PL triangulation of the boundary is a face of the subcomplex of
`s`. -/
theorem stratum_le_iff_support_mem (x : X.boundary) (s : X.Idx) :
    X.stratum x ≤ s ↔ (T.triangulation.e.symm x).val.support ∈ T.subcomplex s :=
  T.triangulation.stratum_le_iff_support_mem_of_stratum_le_iff T.stratum_le_iff x s

/-- Every face `σ` of the triangulating complex of a PL triangulation of the boundary is the
support of the barycentric coordinates of some point `x`, and the stratum of such a point lies
below `s` exactly when `σ` is a face of the subcomplex of `s`. -/
theorem exists_support_eq {σ : Finset T.triangulation.ι}
    (hσ : σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex) :
    ∃ x : X.boundary, (T.triangulation.e.symm x).val.support = σ ∧
      ∀ s, X.stratum x ≤ s ↔ σ ∈ T.subcomplex s :=
  T.triangulation.exists_support_eq_of_stratum_le_iff T.stratum_le_iff hσ

/-- A set `σ` is a face of the subcomplex of `s` in a PL triangulation of the boundary exactly
when it is a face of the triangulating complex and every point `x` whose barycentric coordinates
have support `σ` lies in the closed stratum of `s`. -/
theorem mem_subcomplex_iff {σ : Finset T.triangulation.ι} {s : X.Idx} :
    σ ∈ T.subcomplex s ↔ σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex ∧
      ∀ x : X.boundary, (T.triangulation.e.symm x).val.support = σ → X.stratum x ≤ s :=
  T.triangulation.mem_iff_of_stratum_le_iff T.subcomplex_le T.stratum_le_iff

/-- A PL triangulation of the boundary of a cell is determined by its triangulation: the
subcomplexes are then fixed by `mem_subcomplex_iff`. -/
@[ext]
theorem ext {T T' : X.BoundaryPLTriangulation} (h : T.triangulation = T'.triangulation) :
    T = T' := by
  cases T with | mk t _ L hL hLs
  cases T' with | mk t' _ L' hL' hL's
  obtain rfl : t = t' := h
  obtain rfl : L = L' := funext fun s => le_antisymm
    (fun σ hσ => (t.mem_iff_of_stratum_le_iff hL' hL's).mpr
      ((t.mem_iff_of_stratum_le_iff hL hLs).mp hσ))
    (fun σ hσ => (t.mem_iff_of_stratum_le_iff hL hLs).mpr
      ((t.mem_iff_of_stratum_le_iff hL' hL's).mp hσ))
  rfl

/-- The subcomplexes of a PL triangulation of the boundary are monotone in the stratum. -/
theorem subcomplex_mono {s t : X.Idx} (hst : s ≤ t) : T.subcomplex s ≤ T.subcomplex t :=
  T.triangulation.le_of_stratum_le_iff T.subcomplex_le T.stratum_le_iff hst

/-- The subcomplex of the greatest stratum of a PL triangulation of the boundary is the whole
triangulating complex. -/
theorem subcomplex_top :
    T.subcomplex ⊤ = T.triangulation.K.toPreAbstractSimplicialComplex :=
  T.triangulation.apply_top_of_stratum_le_iff T.subcomplex_le T.stratum_le_iff

end BoundaryPLTriangulation

/-! ### The boundary subcomplex of a PL triangulation of a cell -/

namespace PLTriangulation

variable {X : PLCell.{u}} (T : X.PLTriangulation)

/-- The **boundary subcomplex** of a PL triangulation of a cell: the supremum of the subcomplexes
of the strata below the greatest one. Its polyhedron is the boundary of the cell
(`boundary_eq_image`). -/
def boundarySubcomplex : PreAbstractSimplicialComplex T.triangulation.ι :=
  ⨆ (s : X.Idx) (_ : s < ⊤), T.subcomplex s

/-- A face of the boundary subcomplex of a PL triangulation is a face of the subcomplex of some
stratum below the greatest one. -/
@[simp]
theorem mem_boundarySubcomplex_iff {σ : Finset T.triangulation.ι} :
    σ ∈ T.boundarySubcomplex ↔ ∃ s < ⊤, σ ∈ T.subcomplex s := by
  simp [boundarySubcomplex]

/-- The boundary subcomplex of a PL triangulation is a subcomplex of the triangulating complex. -/
theorem boundarySubcomplex_le :
    T.boundarySubcomplex ≤ T.triangulation.K.toPreAbstractSimplicialComplex := fun σ hσ => by
  obtain ⟨s, -, hσ⟩ := T.mem_boundarySubcomplex_iff.mp hσ
  exact T.subcomplex_le s hσ

/-- The boundary of a cell is the image, under the triangulation homeomorphism of a PL
triangulation, of the polyhedron of the boundary subcomplex. -/
theorem boundary_eq_image :
    X.boundary = T.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron
      T.triangulation.K T.boundarySubcomplex := by
  ext x
  rw [mem_boundary_iff, T.triangulation.mem_image_e_realizationPolyhedron,
    mem_boundarySubcomplex_iff]
  simp_rw [← T.stratum_le_iff_support_mem]
  exact ⟨fun h => ⟨_, lt_top_iff_ne_top.mpr h, le_rfl⟩,
    fun ⟨_, hs, h⟩ => (h.trans_lt hs).ne⟩

/-- The boundary subcomplex is the only subcomplex of the triangulating complex of a PL
triangulation whose polyhedron is the boundary of the cell. -/
theorem eq_boundarySubcomplex {P : PreAbstractSimplicialComplex T.triangulation.ι}
    (hP : P ≤ T.triangulation.K.toPreAbstractSimplicialComplex)
    (hA : X.boundary = T.triangulation.e ''
      AbstractSimplicialComplex.realizationPolyhedron T.triangulation.K P) :
    P = T.boundarySubcomplex :=
  (AbstractSimplicialComplex.realizationPolyhedron_inj hP T.boundarySubcomplex_le).mp <|
    T.triangulation.e.injective.image_injective (hA.symm.trans T.boundary_eq_image)

/-! ### Restriction to the boundary -/

variable {P : PreAbstractSimplicialComplex T.triangulation.ι}
  (hP : P ≤ T.triangulation.K.toPreAbstractSimplicialComplex)
  (hA : X.boundary = T.triangulation.e ''
    AbstractSimplicialComplex.realizationPolyhedron T.triangulation.K P)

/-- The **restriction** of a PL triangulation `T` of a cell to the boundary, given a subcomplex
`P` of its triangulating complex whose polyhedron is the boundary (by `eq_boundarySubcomplex`,
`P` is the boundary subcomplex): the restriction of the triangulation of `T` to `P`, with, for
each stratum `s`, the faces of `P` that lie in the subcomplex of `s`. The boundary subcomplex
itself is a valid `P` (`boundarySubcomplex_le`, `boundary_eq_image`). The body is exposed so
that its triangulation is the restriction of that of `T` by definition, with the vertices of `P`
as its vertices. -/
@[expose]
def restrictBoundary : X.BoundaryPLTriangulation where
  triangulation := T.triangulation.restrict P hP X.boundary hA
  isPLMap_id := (T.triangulation.isPLMap_restrict_right_iff hP hA).mpr
    (T.isPLMap_id.comp X.isPLMap_boundary_val)
  subcomplex s := (T.subcomplex s ⊓ P).restrict P.vertices
  subcomplex_le s σ hσ :=
    (T.triangulation.mem_restrict_K_iff hP hA σ).mpr
      ((PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mp hσ).2
  stratum_le_iff x s := by
    rw [AbstractSimplicialComplex.mem_realizationPolyhedron,
      PreAbstractSimplicialComplex.mem_restrict_iff_map,
      T.triangulation.map_support_restrict_e_symm hP hA x, PreAbstractSimplicialComplex.mem_inf,
      T.stratum_le_iff_support_mem]
    have hx : (T.triangulation.e.symm x).val.support ∈ P :=
      T.triangulation.mem_image_e_realizationPolyhedron.mp (hA ▸ x.property)
    exact (and_iff_left hx).symm

/-- The triangulation of the restriction of a PL triangulation to the boundary is the restriction
of its triangulation. -/
@[simp]
theorem restrictBoundary_triangulation :
    (T.restrictBoundary hP hA).triangulation = T.triangulation.restrict P hP X.boundary hA :=
  (rfl)

/-- A face of the subcomplex of the stratum `s` in the restriction of a PL triangulation to the
boundary is a set of vertices of `P` that, as a set of vertices of the triangulation, is a face of
the subcomplex of `s` and of `P`. -/
@[simp]
theorem mem_restrictBoundary_subcomplex_iff (s : X.Idx)
    (σ : Finset (T.restrictBoundary hP hA).triangulation.ι) :
    σ ∈ (T.restrictBoundary hP hA).subcomplex s ↔
      σ.map (Function.Embedding.subtype _) ∈ T.subcomplex s ∧
        σ.map (Function.Embedding.subtype _) ∈ P :=
  (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).trans
    PreAbstractSimplicialComplex.mem_inf

/-- The restriction of a PL triangulation to the boundary does not depend on the subcomplex `P`:
it is the restriction to the boundary subcomplex. -/
theorem restrictBoundary_eq :
    T.restrictBoundary hP hA = T.restrictBoundary T.boundarySubcomplex_le T.boundary_eq_image := by
  obtain rfl := T.eq_boundarySubcomplex hP hA
  rfl

end PLTriangulation

/-! ### The boundary triangulation -/

namespace BoundaryPLTriangulation

variable (X : PLCell.{u})

/-- The boundary triangulation of a cell, as a PL triangulation of the boundary: the restriction
of the triangulation of the cell to the pseudomanifold boundary of the subcomplex of the greatest
stratum. The body is exposed so that its triangulation is the boundary triangulation by
definition. -/
@[expose]
def refl : X.BoundaryPLTriangulation :=
  (PLTriangulation.refl X).restrictBoundary X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤))

instance : Inhabited X.BoundaryPLTriangulation :=
  ⟨refl X⟩

@[simp]
theorem refl_triangulation : (refl X).triangulation = X.boundaryTriangulation :=
  X.boundaryTriangulation_def.symm

/-- The subcomplex of the stratum `s` in the boundary triangulation consists of the faces of the
subcomplex of `s` in the triangulation of the cell that lie in the pseudomanifold boundary of the
subcomplex of the greatest stratum, as sets of vertices of that boundary. -/
theorem refl_subcomplex (s : X.Idx) :
    (refl X).subcomplex s =
      (X.subcomplex s ⊓ (X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤)).restrict
        ((X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤)).vertices :=
  (rfl)

/-- A face lies in the subcomplex of the stratum `s` in the boundary triangulation if and only if,
as a set of vertices of the triangulation of the cell, it is a face of the subcomplex of `s` and of
the pseudomanifold boundary of the subcomplex of the greatest stratum. -/
@[simp]
theorem mem_refl_subcomplex_iff (s : X.Idx) (σ : Finset (refl X).triangulation.ι) :
    σ ∈ (refl X).subcomplex s ↔ σ.map (Function.Embedding.subtype _) ∈ X.subcomplex s ∧
      σ.map (Function.Embedding.subtype _) ∈ (X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤) :=
  PLTriangulation.mem_restrictBoundary_subcomplex_iff _ _ _ s σ

@[simp]
theorem refl_toPLHomeomorph :
    (refl X).toPLHomeomorph = OrderedTriangulation.PLHomeomorph.refl X.boundaryTriangulation :=
  DFunLike.coe_injective <|
    (coe_toPLHomeomorph _).trans (OrderedTriangulation.PLHomeomorph.coe_refl _).symm

theorem default_eq_refl : (default : X.BoundaryPLTriangulation) = refl X :=
  (rfl)

end BoundaryPLTriangulation

namespace PLTriangulation

variable {X : PLCell.{u}}

/-- The restriction of the triangulation of a cell to the boundary is the boundary
triangulation. -/
@[simp]
theorem restrictBoundary_refl {P : PreAbstractSimplicialComplex (refl X).triangulation.ι}
    (hP : P ≤ (refl X).triangulation.K.toPreAbstractSimplicialComplex)
    (hA : X.boundary = (refl X).triangulation.e ''
      AbstractSimplicialComplex.realizationPolyhedron (refl X).triangulation.K P) :
    (refl X).restrictBoundary hP hA = BoundaryPLTriangulation.refl X :=
  (restrictBoundary_eq _ hP hA).trans (restrictBoundary_eq _ _ _).symm

end PLTriangulation

/-! ### Transport along isomorphisms of cells -/

namespace BoundaryPLTriangulation

open CategoryTheory

variable {X Y Z : PLCell.{u}}

/-- The **transport** of a PL triangulation `T` of the boundary of `X` along an isomorphism of
cells `f : X ⟶ Y`: the triangulation of `T` carried to the boundary of `Y` by the restriction of
`f` to the boundaries, with the subcomplex of `T` at the stratum `f.idxIso.symm t` as the
subcomplex of a stratum `t` of `Y`. The body is exposed so that the transported triangulation
has the vertices and the complex of `T` by definition. -/
@[expose]
def map (f : X ⟶ Y) (T : X.BoundaryPLTriangulation) : Y.BoundaryPLTriangulation where
  triangulation := T.triangulation.map (Iso.boundaryPLHomeomorph f).toHomeomorph
  isPLMap_id := by
    rw [OrderedTriangulation.isPLMap_map_right_iff, Function.comp_id,
      OrderedTriangulation.PLHomeomorph.coe_toHomeomorph_symm]
    exact T.isPLMap_id.comp (Iso.boundaryPLHomeomorph f).symm.isPLMap_coe
  subcomplex t := T.subcomplex (f.idxIso.symm t)
  subcomplex_le t := T.subcomplex_le _
  stratum_le_iff y t := by
    rw [OrderedTriangulation.map_e, Homeomorph.symm_trans_apply,
      OrderedTriangulation.PLHomeomorph.coe_toHomeomorph_symm]
    -- The complex of the transported triangulation is that of `T`, by the exposed definition of
    -- `OrderedTriangulation.map`.
    refine Iff.trans ?_ (T.stratum_le_iff _ _)
    rw [OrderIso.le_symm_apply, ← Iso.stratum_apply,
      ← Iso.coe_boundaryPLHomeomorph_apply, OrderedTriangulation.PLHomeomorph.apply_symm_apply]

/-- The triangulation of the transport of a PL triangulation of the boundary is its triangulation
carried along the restriction of the isomorphism to the boundaries. -/
@[simp]
theorem map_triangulation (f : X ⟶ Y) (T : X.BoundaryPLTriangulation) :
    (T.map f).triangulation = T.triangulation.map (Iso.boundaryPLHomeomorph f).toHomeomorph :=
  (rfl)

/-- The subcomplex of a stratum `t` in the transport of a PL triangulation of the boundary along
`f` is the subcomplex of the stratum `f.idxIso.symm t` in the original one. -/
theorem map_subcomplex (f : X ⟶ Y) (T : X.BoundaryPLTriangulation) (t : Y.Idx) :
    (T.map f).subcomplex t = T.subcomplex (f.idxIso.symm t) :=
  (rfl)

/-- A simplex lies in the subcomplex of a stratum `t` in the transport of a PL triangulation of
the boundary along `f` if and only if it lies in the subcomplex of the stratum `f.idxIso.symm t`
in the original one. -/
@[simp]
theorem mem_map_subcomplex_iff (f : X ⟶ Y) (T : X.BoundaryPLTriangulation) (t : Y.Idx)
    (σ : Finset (T.map f).triangulation.ι) :
    σ ∈ (T.map f).subcomplex t ↔ σ ∈ T.subcomplex (f.idxIso.symm t) :=
  Iff.rfl

/-- Transport along the identity of a cell is the identity. -/
@[simp]
theorem map_id (T : X.BoundaryPLTriangulation) : T.map (𝟙 X) = T :=
  ext <| by simp

/-- Transport along a composite of isomorphisms of cells is the transport along the first, then
along the second. -/
@[simp]
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (T : X.BoundaryPLTriangulation) :
    T.map (f ≫ g) = (T.map f).map g :=
  ext <| by simp [OrderedTriangulation.map_map]

/-- Transport along the inverse of an isomorphism of cells undoes transport along it. -/
@[simp]
theorem map_inv_map (f : X ⟶ Y) (T : X.BoundaryPLTriangulation) : (T.map f).map (inv f) = T := by
  rw [← map_comp, IsIso.hom_inv_id, map_id]

/-- Transport along an isomorphism of cells undoes transport along its inverse. -/
@[simp]
theorem map_map_inv (f : X ⟶ Y) (T : Y.BoundaryPLTriangulation) : (T.map (inv f)).map f = T := by
  rw [← map_comp, IsIso.inv_hom_id, map_id]

/-- Transport along an isomorphism of cells `f : X ⟶ Y`, as an equivalence between the PL
triangulations of the boundaries of `X` and `Y`, with transport along `inv f` as its inverse. -/
def mapEquiv (f : X ⟶ Y) : X.BoundaryPLTriangulation ≃ Y.BoundaryPLTriangulation where
  toFun := map f
  invFun := map (inv f)
  left_inv := map_inv_map f
  right_inv := map_map_inv f

@[simp]
theorem mapEquiv_apply (f : X ⟶ Y) (T : X.BoundaryPLTriangulation) : mapEquiv f T = T.map f :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (f : X ⟶ Y) (T : Y.BoundaryPLTriangulation) :
    (mapEquiv f).symm T = T.map (inv f) :=
  (rfl)

end BoundaryPLTriangulation

end PLCell

end SymplecticGeometry

end
