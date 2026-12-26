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
whole triangulating complex.
Like PL triangulations of a cell (`SymplecticGeometry.PLCell.PLTriangulation`), these are
stratified PL triangulations
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`), here of the boundary with
the boundary triangulation and the restriction of the strata, so that they share its API, such as
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.toPLHomeomorph`,
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.ext` and
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.subcomplex_top`.

The boundary of a cell is the union of its closed strata over the lower set of the strata below
the greatest one (`SymplecticGeometry.PLCell.boundary_eq_preimage_lowerSet_Iio`). So it is
triangulated by a subcomplex of every PL triangulation `T` of the cell, the subcomplex over that
lower set, `T.lowerSetSubcomplex (LowerSet.Iio ⊤)`, which is the only subcomplex with that
polyhedron: this is the case `D = LowerSet.Iio ⊤` of
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetSubcomplex`,
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.preimage_lowerSet` and
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.eq_lowerSetSubcomplex`
(`SymplecticGeometry.PLCell.PLTriangulation.boundary_eq_image_lowerSetSubcomplex` states the
boundary as the image of its polyhedron). The restriction of `T` to such a subcomplex, through
`SymplecticGeometry.OrderedTriangulation.restrict`, is a PL triangulation of the boundary
(`SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary`); for the triangulation of `X`
itself it is the boundary triangulation
(`SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary_refl`). A vertex keeps its stratum in
the restriction (`SymplecticGeometry.PLCell.PLTriangulation.vertexStratum_restrictBoundary`). If
the subcomplex is full and the restriction is chain-stratified, then so is `T`
(`SymplecticGeometry.PLCell.PLTriangulation.isChainStratified_of_restrictBoundary`):
a face with all its vertices on the boundary is a face of the subcomplex, and so of the
restriction, while a face with a vertex off the boundary has that vertex in the greatest stratum,
whose subcomplex is the whole triangulating complex.

Conversely, an ordered triangulation `t` of a cell `X` (for which the identity is piecewise
linear from the triangulation of `X`) is a PL triangulation of `X` as soon as a subcomplex `P`
with the boundary as polyhedron is identified with a PL triangulation `T` of the boundary: by an
equivalence `F` of vertices that carries the faces of the restriction of `t` to `P` onto those
of `T` and induces the identity of the boundary
(`SymplecticGeometry.PLCell.PLTriangulation.ofBoundaryEquiv`). Its subcomplex of a proper stratum
is that of `T`, carried into `t` along `F.symm`, since the barycentric coordinates of a point of
the boundary in `t` are those in `T`, carried along `F.symm`
(`SymplecticGeometry.PLCell.PLTriangulation.e_symm_val_eq_mapDomain_comp_symm`); its restriction
to the boundary is `T`, up to `F`
(`SymplecticGeometry.PLCell.PLTriangulation.map_restrictBoundary_ofBoundaryEquiv_subcomplex`).

An isomorphism of cells `f : X ⟶ Y` restricts to a piecewise-linear homeomorphism of the
boundaries (`SymplecticGeometry.PLCell.Iso.boundaryPLHomeomorph`) that maps closed strata to
closed strata through `f.idxIso`
(`SymplecticGeometry.PLCell.Iso.stratum_boundaryPLHomeomorph_apply`). The transport of the
stratified PL triangulation along it and `f.idxIso`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map`) carries a PL
triangulation `T` of the boundary of `X` to one of the boundary of `Y`, `T.map f`
(`SymplecticGeometry.PLCell.BoundaryPLTriangulation.map`), compatibly with identities and
composites, with the argument order and lemma names of the transport of PL triangulations of a
cell (`SymplecticGeometry.PLCell.PLTriangulation.map`).

These are the triangulations of the boundary of a cell, with its proper closed strata as
subcomplexes, that Pardon's proof of [Pardon2016, Lemma 8.7.7] extends over the cell.

## Main definitions

* `SymplecticGeometry.PLCell.BoundaryPLTriangulation`: PL triangulations of the boundary of a
  cell.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.refl`: the boundary triangulation, as a PL
  triangulation of the boundary.
* `SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary`: the restriction of a PL
  triangulation of a cell to the boundary.
* `SymplecticGeometry.PLCell.PLTriangulation.ofBoundaryEquiv`: a PL triangulation of a cell
  from an ordered triangulation with a subcomplex triangulating the boundary, identified with a
  PL triangulation of the boundary.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.map`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.mapEquiv`: the transport of PL
  triangulations of the boundary along an isomorphism of cells, and the equivalence it gives.

## Main results

* `SymplecticGeometry.PLCell.PLTriangulation.boundary_eq_image_lowerSetSubcomplex`: the boundary
  is the image of the polyhedron of the subcomplex of a PL triangulation over the strata below
  the greatest one.
* `SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary_refl`: the restriction of the
  triangulation of the cell to the boundary is the boundary triangulation.
* `SymplecticGeometry.PLCell.PLTriangulation.isChainStratified_of_restrictBoundary`:
  a PL triangulation is chain-stratified if its subcomplex over the boundary is full and its
  restriction to the boundary is chain-stratified.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.map_id`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.map_comp`: transport along the identity is
  the identity, and transport along a composite is the composite of the transports.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.map_inv_map`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.map_map_inv`: transport along `f` and along
  `inv f` are inverse to each other.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.vertexStratum_map`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.isChainStratified_map_iff`: transport
  carries the stratum of a vertex along `f.idxIso`, and keeps chain-stratified triangulations
  chain-stratified.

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
set of points of the boundary that lie in the closed stratum of `s`; that is, a stratified PL
triangulation for the boundary triangulation and the strata of `X` restricted to the boundary. -/
abbrev BoundaryPLTriangulation (X : PLCell.{u}) :=
  X.boundaryTriangulation.StratifiedPLTriangulation fun x : X.boundary => X.stratum x

namespace PLTriangulation

variable {X : PLCell.{u}} (T : X.PLTriangulation)

/-! ### The subcomplex that triangulates the boundary -/

/-- The boundary of a cell is the image, under the triangulation homeomorphism of a PL
triangulation `T`, of the polyhedron of the subcomplex of `T` over the strata below the greatest
one. -/
theorem boundary_eq_image_lowerSetSubcomplex :
    X.boundary = T.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron
      T.triangulation.K (T.lowerSetSubcomplex (LowerSet.Iio ⊤)) :=
  X.boundary_eq_preimage_lowerSet_Iio.trans (T.preimage_lowerSet _)

/-! ### Restriction to the boundary -/

variable {P : PreAbstractSimplicialComplex T.triangulation.ι}
  (hP : P ≤ T.triangulation.K.toPreAbstractSimplicialComplex)
  (hA : X.boundary = T.triangulation.e ''
    AbstractSimplicialComplex.realizationPolyhedron T.triangulation.K P)

/-- The **restriction** of a PL triangulation `T` of a cell to the boundary, given a subcomplex
`P` of its triangulating complex whose polyhedron is the boundary (by `eq_lowerSetSubcomplex`,
`P` is the subcomplex over `LowerSet.Iio ⊤`): the restriction of the triangulation of `T` to
`P`, with, for each stratum `s`, the faces of `P` that lie in the subcomplex of `s`. The
subcomplex over `LowerSet.Iio ⊤` itself is a valid `P` (`lowerSetSubcomplex_le`,
`boundary_eq_image_lowerSetSubcomplex`). The body is exposed so that its triangulation is the
restriction of that of `T` by definition, with the vertices of `P` as its vertices. -/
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
it is the restriction to the subcomplex over the strata below the greatest one. -/
theorem restrictBoundary_eq :
    T.restrictBoundary hP hA = T.restrictBoundary (T.lowerSetSubcomplex_le (LowerSet.Iio ⊤))
      T.boundary_eq_image_lowerSetSubcomplex := by
  obtain rfl := T.eq_lowerSetSubcomplex _ hP (X.boundary_eq_preimage_lowerSet_Iio.symm.trans hA)
  rfl

/-- The stratum of a vertex of `P` in the restriction of a PL triangulation `T` to the boundary
is its stratum in `T`. -/
@[simp]
theorem vertexStratum_restrictBoundary (v : P.vertices) :
    (T.restrictBoundary hP hA).vertexStratum v = T.vertexStratum v.val := by
  refine eq_of_forall_ge_iff fun s => (T.restrictBoundary hP hA).vertexStratum_le_iff.trans <|
    (T.mem_restrictBoundary_subcomplex_iff hP hA s ({v} : Finset P.vertices)).trans ?_
  rw [Finset.map_singleton, Function.Embedding.subtype_apply, T.vertexStratum_le_iff]
  exact and_iff_left (PreAbstractSimplicialComplex.mem_vertices.mp v.property)

/-- **A PL triangulation is chain-stratified if its boundary subcomplex is full and its
restriction to the boundary is chain-stratified.** Let `T` be a PL triangulation of a cell and `P`
the subcomplex of its triangulating complex whose polyhedron is the boundary. If `P` is full in
that complex and the restriction of `T` to the boundary is chain-stratified, then `T` is
chain-stratified. By `eq_lowerSetSubcomplex`, `P` can only be the subcomplex
`T.lowerSetSubcomplex (LowerSet.Iio ⊤)`. -/
theorem isChainStratified_of_restrictBoundary
    (hfull : P.IsFull T.triangulation.K.toPreAbstractSimplicialComplex)
    (hT : (T.restrictBoundary hP hA).IsChainStratified) : T.IsChainStratified := by
  classical
  rw [OrderedTriangulation.StratifiedPLTriangulation.isChainStratified_iff_exists_mem_subcomplex]
    at hT ⊢
  intro σ hσ
  by_cases hσP : (σ : Set T.triangulation.ι) ⊆ P.vertices
  · -- `σ` is a face of `P`, so it comes from a face `σ'` of the restriction.
    set σ' : Finset P.vertices := σ.subtype (· ∈ P.vertices)
    have hσ' : σ'.map (Function.Embedding.subtype _) = σ :=
      Finset.subtype_map_of_mem fun v hv => hσP hv
    obtain ⟨w, hw, hmem⟩ := hT σ' ((T.triangulation.mem_restrict_K_iff hP hA σ').mpr
      (hσ' ▸ hfull.mem hσ hσP))
    have h := ((T.mem_restrictBoundary_subcomplex_iff hP hA _ σ').mp hmem).1
    rw [hσ', vertexStratum_restrictBoundary T hP hA w] at h
    exact ⟨_, hσ' ▸ Finset.mem_map_of_mem _ hw, h⟩
  · -- `σ` has a vertex `w` off the boundary, whose stratum is the greatest one.
    obtain ⟨w, hw, hwP⟩ := Set.not_subset.mp hσP
    refine ⟨w, hw, ?_⟩
    have hw_top : T.vertexStratum w = ⊤ := by
      by_contra hne
      obtain rfl := T.eq_lowerSetSubcomplex _ hP
        (X.boundary_eq_preimage_lowerSet_Iio.symm.trans hA)
      exact hwP (PreAbstractSimplicialComplex.mem_vertices.mpr <| T.mem_lowerSetSubcomplex_iff.mpr
        ⟨_, lt_top_iff_ne_top.mpr hne, T.vertexStratum_le_iff.mp le_rfl⟩)
    rw [hw_top, T.subcomplex_top]
    exact hσ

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
    (refl X).coe_toPLHomeomorph.trans (OrderedTriangulation.PLHomeomorph.coe_refl _).symm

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

/-! ### Extending a PL triangulation of the boundary -/

section OfBoundaryEquiv

open OrderedTriangulation

variable {T : X.BoundaryPLTriangulation} {t : OrderedTriangulation X}
  (ht : X.triangulation.IsPLMap t id) {P : PreAbstractSimplicialComplex t.ι}
  (hP : P ≤ t.K.toPreAbstractSimplicialComplex)
  (hA : X.boundary = t.e '' AbstractSimplicialComplex.realizationPolyhedron t.K P)
  (F : P.vertices ≃ T.triangulation.ι)
  (hK : (t.restrict P hP X.boundary hA).K.toPreAbstractSimplicialComplex.map F.toEmbedding =
    T.triangulation.K.toPreAbstractSimplicialComplex)
  (hF : ⇑(PLHomeomorph.ofVertexEquiv (s := t.restrict P hP X.boundary hA) (t := T.triangulation)
    F hK) = id)

include hK

/-- The complex of `T`, carried into `t` along `F.symm`, is the subcomplex `P`. -/
theorem map_triangulation_K_comp_symm :
    T.triangulation.K.toPreAbstractSimplicialComplex.map (Subtype.val ∘ F.symm) = P := by
  classical
  have h := PreAbstractSimplicialComplex.map_symm_of_map_eq F hK
  rw [Equiv.coe_toEmbedding] at h
  rw [← PreAbstractSimplicialComplex.map_map, h]
  exact PreAbstractSimplicialComplex.map_val_toComplexOnVertices P

/-- The subcomplex of a stratum of `T`, carried into `t` along `F.symm`, lies in `P`. -/
theorem map_subcomplex_comp_symm_le (s : X.Idx) :
    (T.subcomplex s).map (Subtype.val ∘ F.symm) ≤ P :=
  (PreAbstractSimplicialComplex.map_mono _ (T.subcomplex_le s)).trans
    (map_triangulation_K_comp_symm hP hA F hK).le

include hF

/-- If the identification `F` of the vertices of `P` with those of `T` induces the identity of
the boundary, then the barycentric coordinates in `t` of a point of the boundary are its
barycentric coordinates in `T`, carried along `F.symm`. -/
theorem e_symm_val_eq_mapDomain_comp_symm {x : X} (hx : x ∈ X.boundary) :
    (t.e.symm x).val =
      Finsupp.mapDomain (Subtype.val ∘ F.symm) (T.triangulation.e.symm ⟨x, hx⟩).val := by
  -- The realization lemma is stated at `id ⟨x, hx⟩`; the ascription reads it at `⟨x, hx⟩`.
  have h : (T.triangulation.e.symm ⟨x, hx⟩).val = _ :=
    realizes_iff.mp (PLHomeomorph.realizes_id_of_coe_ofVertexEquiv_eq_id
      (s := t.restrict P hP X.boundary hA) (t := T.triangulation) F hK hF) ⟨x, hx⟩
  rw [h, ← Finsupp.mapDomain_comp, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact (t.restrict_e_symm_val hP hA ⟨x, hx⟩).symm

/-- The support of the barycentric coordinates in `t` of a point of the boundary is the image
under `F.symm` of their support in `T`. -/
theorem support_e_symm_val_eq_image {x : X} (hx : x ∈ X.boundary) :
    (t.e.symm x).val.support =
      (T.triangulation.e.symm ⟨x, hx⟩).val.support.image (Subtype.val ∘ F.symm) := by
  classical
  rw [e_symm_val_eq_mapDomain_comp_symm hP hA F hK hF hx,
    Finsupp.mapDomain_support_of_injective (Subtype.val_injective.comp F.symm.injective)]

omit hK hF in
open Classical in
/-- The stratum subcomplexes of `ofBoundaryEquiv`: for a proper stratum `s`, the subcomplex of `s`
in `T`, carried into `t` along `F.symm`; for the greatest stratum, the whole complex of `t`. -/
def ofBoundaryEquivSubcomplex (s : X.Idx) : PreAbstractSimplicialComplex t.ι :=
  if s = ⊤ then t.K.toPreAbstractSimplicialComplex
  else (T.subcomplex s).map (Subtype.val ∘ F.symm)

omit hK hF in
/-- For the greatest stratum, `ofBoundaryEquivSubcomplex` is the whole complex. -/
@[simp]
theorem ofBoundaryEquivSubcomplex_top :
    ofBoundaryEquivSubcomplex F ⊤ = t.K.toPreAbstractSimplicialComplex := by
  simp [ofBoundaryEquivSubcomplex]

omit hK hF in
/-- For a proper stratum, `ofBoundaryEquivSubcomplex` is the subcomplex of `T`, carried along
`F.symm`. -/
theorem ofBoundaryEquivSubcomplex_of_ne_top {s : X.Idx} (hs : s ≠ ⊤) :
    ofBoundaryEquivSubcomplex F s = (T.subcomplex s).map (Subtype.val ∘ F.symm) := by
  simp [ofBoundaryEquivSubcomplex, hs]

omit hF in
/-- The stratum subcomplexes of `ofBoundaryEquiv` are subcomplexes of the complex of `t`. -/
theorem ofBoundaryEquivSubcomplex_le (s : X.Idx) :
    ofBoundaryEquivSubcomplex F s ≤ t.K.toPreAbstractSimplicialComplex := by
  by_cases hs : s = ⊤
  · rw [hs, ofBoundaryEquivSubcomplex_top]
  · rw [ofBoundaryEquivSubcomplex_of_ne_top F hs]
    exact (map_subcomplex_comp_symm_le hP hA F hK s).trans hP

/-- A point of `X` lies in the closed stratum of `s` exactly when its barycentric coordinates in
`t` are supported on a face of `ofBoundaryEquivSubcomplex F s`. -/
theorem stratum_le_iff_ofBoundaryEquivSubcomplex (x : X) (s : X.Idx) :
    X.stratum x ≤ s ↔ t.e.symm x ∈
      AbstractSimplicialComplex.realizationPolyhedron t.K (ofBoundaryEquivSubcomplex F s) := by
  by_cases hs : s = ⊤
  · rw [hs, ofBoundaryEquivSubcomplex_top, AbstractSimplicialComplex.realizationPolyhedron_self]
    exact iff_of_true le_top (mem_univ _)
  rw [ofBoundaryEquivSubcomplex_of_ne_top F hs,
    AbstractSimplicialComplex.mem_realizationPolyhedron]
  constructor
  · intro h
    have hx : x ∈ X.boundary := mem_boundary_iff.mpr fun h' => hs (top_le_iff.mp (h' ▸ h))
    rw [support_e_symm_val_eq_image hP hA F hK hF hx]
    exact (PreAbstractSimplicialComplex.image_mem_map_iff
      (Subtype.val_injective.comp F.symm.injective)).mpr
      ((T.stratum_le_iff_support_mem ⟨x, hx⟩ s).mp h)
  · intro h
    have hx : x ∈ X.boundary := by
      rw [hA, t.mem_image_e_realizationPolyhedron]
      exact map_subcomplex_comp_symm_le hP hA F hK s h
    rw [support_e_symm_val_eq_image hP hA F hK hF hx,
      PreAbstractSimplicialComplex.image_mem_map_iff
        (Subtype.val_injective.comp F.symm.injective)] at h
    exact (T.stratum_le_iff_support_mem ⟨x, hx⟩ s).mpr h

/-- **A PL triangulation of `X` from one whose boundary is identified with `T`.** Let `t` be an
ordered triangulation of `X` for which the identity is piecewise linear from `X.triangulation`,
`P` a subcomplex of its complex whose polyhedron is the boundary, and `F` an identification of
the vertices of `P` with those of `T` that carries the faces of the restriction of `t` to `P`
onto those of `T` and induces the identity of the boundary. Then `t` is a PL triangulation of
`X`, with, for a proper stratum, the subcomplex of `T` carried into `t` along `F.symm`, and the
whole complex of `t` for the greatest stratum. The body is exposed so that its triangulation is
`t` by definition. -/
@[expose]
def ofBoundaryEquiv : X.PLTriangulation where
  triangulation := t
  isPLMap_id := ht
  subcomplex := ofBoundaryEquivSubcomplex F
  subcomplex_le := ofBoundaryEquivSubcomplex_le hP hA F hK
  stratum_le_iff := stratum_le_iff_ofBoundaryEquivSubcomplex hP hA F hK hF

/-- The triangulation of `ofBoundaryEquiv` is `t`. -/
@[simp]
theorem ofBoundaryEquiv_triangulation :
    (ofBoundaryEquiv ht hP hA F hK hF).triangulation = t :=
  (rfl)

/-- The subcomplex of a stratum in `ofBoundaryEquiv` is `ofBoundaryEquivSubcomplex`. -/
@[simp]
theorem ofBoundaryEquiv_subcomplex (s : X.Idx) :
    (ofBoundaryEquiv ht hP hA F hK hF).subcomplex s = ofBoundaryEquivSubcomplex F s :=
  (rfl)

/-- The restriction of `ofBoundaryEquiv` to the boundary is `T` up to `F`: `F` carries the
subcomplex of each stratum in the restriction onto that in `T`. -/
theorem map_restrictBoundary_ofBoundaryEquiv_subcomplex (s : X.Idx) :
    (((ofBoundaryEquiv ht hP hA F hK hF).restrictBoundary hP hA).subcomplex s).map F =
      T.subcomplex s := by
  set T' := (ofBoundaryEquiv ht hP hA F hK hF).restrictBoundary hP hA
  exact T'.triangulation.map_eq_of_stratum_le_iff F
    (PLHomeomorph.realizes_id_of_coe_ofVertexEquiv_eq_id
      (s := t.restrict P hP X.boundary hA) (t := T.triangulation) F hK hF)
    T'.subcomplex_le T'.stratum_le_iff T.subcomplex_le T.stratum_le_iff s

end OfBoundaryEquiv

end PLTriangulation

/-! ### Transport along isomorphisms of cells -/

namespace BoundaryPLTriangulation

open CategoryTheory

open OrderedTriangulation (StratifiedPLTriangulation)

variable {X Y Z : PLCell.{u}}

/-- The **transport** of a PL triangulation `T` of the boundary of `X` along an isomorphism of
cells `f : X ⟶ Y`: the transport of the stratified PL triangulation `T` along the restriction
`Iso.boundaryPLHomeomorph f` of `f` to the boundaries and the order isomorphism `f.idxIso` of
the strata. The body is exposed so that the transported triangulation has the vertices and the
complex of `T` by definition. -/
@[expose]
def map (T : X.BoundaryPLTriangulation) (f : X ⟶ Y) : Y.BoundaryPLTriangulation :=
  StratifiedPLTriangulation.map T (Iso.boundaryPLHomeomorph f) f.idxIso
    (Iso.stratum_boundaryPLHomeomorph_apply f)

variable (T : X.BoundaryPLTriangulation)

theorem map_def (f : X ⟶ Y) :
    T.map f = StratifiedPLTriangulation.map T (Iso.boundaryPLHomeomorph f) f.idxIso
      (Iso.stratum_boundaryPLHomeomorph_apply f) :=
  (rfl)

/-- The triangulation of the transport of a PL triangulation of the boundary is its triangulation
carried along the restriction of the isomorphism to the boundaries. -/
@[simp]
theorem map_triangulation (f : X ⟶ Y) :
    (T.map f).triangulation = T.triangulation.map (Iso.boundaryPLHomeomorph f).toHomeomorph := by
  rw [map_def, StratifiedPLTriangulation.map_triangulation]

/-- The subcomplex of a stratum `t` in the transport of a PL triangulation of the boundary along
`f` is the subcomplex of the stratum `f.idxIso.symm t` in the original one. -/
theorem map_subcomplex (f : X ⟶ Y) (t : Y.Idx) :
    (T.map f).subcomplex t = T.subcomplex (f.idxIso.symm t) :=
  (rfl)

/-- A simplex lies in the subcomplex of a stratum `t` in the transport of a PL triangulation `T`
of the boundary along `f` exactly when it lies in the subcomplex of `f.idxIso.symm t` in `T`. -/
@[simp]
theorem mem_map_subcomplex_iff (f : X ⟶ Y) (t : Y.Idx) (σ : Finset (T.map f).triangulation.ι) :
    σ ∈ (T.map f).subcomplex t ↔ σ ∈ T.subcomplex (f.idxIso.symm t) :=
  Iff.rfl

/-- `mem_map_subcomplex_iff` for a simplex typed over the vertex type of `T` rather than over
that of its transport. -/
@[simp]
theorem mem_map_subcomplex_iff' (f : X ⟶ Y) (t : Y.Idx) (σ : Finset T.triangulation.ι) :
    σ ∈ (T.map f).subcomplex t ↔ σ ∈ T.subcomplex (f.idxIso.symm t) :=
  Iff.rfl

/-- The stratum of a vertex in the transport of `T` along `f` is the image under `f.idxIso` of its
stratum in `T`. -/
@[simp]
theorem vertexStratum_map (f : X ⟶ Y) (v : T.triangulation.ι) :
    (T.map f).vertexStratum v = f.idxIso (T.vertexStratum v) := by
  -- `T.map f` is `StratifiedPLTriangulation.map` by definition (`map_def`), and the statement
  -- already needs this to read `v` as a vertex of `T.map f`, so `rw [map_def]` cannot apply.
  exact StratifiedPLTriangulation.vertexStratum_map T (Iso.boundaryPLHomeomorph f) f.idxIso _ v

/-- The transport of `T` along an isomorphism of cells is chain-stratified exactly when `T` is. -/
@[simp]
theorem isChainStratified_map_iff (f : X ⟶ Y) :
    (T.map f).IsChainStratified ↔ T.IsChainStratified := by
  rw [map_def, StratifiedPLTriangulation.isChainStratified_map_iff]

/-- Transport along the identity of a cell is the identity. -/
@[simp]
theorem map_id : T.map (𝟙 X) = T := by
  simp only [map_def, Iso.boundaryPLHomeomorph_id, id_idxIso, StratifiedPLTriangulation.map_refl]

/-- Transport along a composite of isomorphisms of cells is the transport along the first, then
along the second. -/
@[simp]
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : T.map (f ≫ g) = (T.map f).map g := by
  simp only [map_def, Iso.boundaryPLHomeomorph_comp, comp_idxIso,
    StratifiedPLTriangulation.map_map]

/-- Transport along `f` and then along `inv f` is the identity. -/
@[simp]
theorem map_inv_map (f : X ⟶ Y) : (T.map f).map (inv f) = T := by
  rw [← map_comp, IsIso.hom_inv_id, map_id]

/-- Transport along `inv f` and then along `f` is the identity. -/
@[simp]
theorem map_map_inv (f : X ⟶ Y) (T : Y.BoundaryPLTriangulation) : (T.map (inv f)).map f = T := by
  rw [← map_comp, IsIso.inv_hom_id, map_id]

/-- Transport along an isomorphism of cells `f : X ⟶ Y`, as an equivalence between the PL
triangulations of the boundaries of `X` and `Y`, with transport along `inv f` as its inverse. -/
def mapEquiv (f : X ⟶ Y) : X.BoundaryPLTriangulation ≃ Y.BoundaryPLTriangulation where
  toFun T := T.map f
  invFun T := T.map (inv f)
  left_inv T := T.map_inv_map f
  right_inv T := T.map_map_inv f

@[simp]
theorem mapEquiv_apply (f : X ⟶ Y) : mapEquiv f T = T.map f :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (f : X ⟶ Y) (T : Y.BoundaryPLTriangulation) :
    (mapEquiv f).symm T = T.map (inv f) :=
  (rfl)

/-- The equivalence of PL triangulations of the boundaries that an isomorphism of cells `f` gives
is the equivalence of stratified PL triangulations that `Iso.boundaryPLHomeomorph f` and
`f.idxIso` give. -/
theorem mapEquiv_eq (f : X ⟶ Y) :
    mapEquiv f = StratifiedPLTriangulation.mapEquiv (Iso.boundaryPLHomeomorph f) f.idxIso
      (Iso.stratum_boundaryPLHomeomorph_apply f) :=
  Equiv.ext fun T => by
    rw [mapEquiv_apply, StratifiedPLTriangulation.mapEquiv_apply, map_def]

end BoundaryPLTriangulation

end PLCell

end SymplecticGeometry

end
