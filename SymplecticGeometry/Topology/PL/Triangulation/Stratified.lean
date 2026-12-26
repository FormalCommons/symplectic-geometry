/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.PL.Triangulation.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
public import SymplecticGeometry.Topology.PL.Triangulation.Restrict.Basic
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Triangulations whose subcomplexes triangulate the closed strata of a map

Let `t` be an ordered triangulation of a space `M` and `stratum : M → I` a map to a preorder. A
family `L : I → PreAbstractSimplicialComplex t.ι` triangulates the closed strata of `stratum` when
`stratum x ≤ s` exactly when `t.e.symm x` lies in the polyhedron of `L s`. The first section
derives what this condition gives alone, or together with `L s ≤ t.K` for every `s`: the closed
stratum of `s` is the image of the polyhedron of `L s`, a face of `t.K` lies in `L s` exactly when
the points it carries lie in the closed stratum, so that `L` is monotone, `L ⊤` is all of `t.K`,
and `L` is determined by `stratum`; and two such families in two triangulations correspond under a
bijection of vertices that induces the identity of `M`.

A **stratified PL triangulation**
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation t₀ stratum`) is a new ordered
triangulation of `M` itself, for which the identity of `M` is a piecewise-linear homeomorphism
from `t₀`, together with such a family of subcomplexes. The space is `M` by the type of the field
`triangulation`, so that no definitional unfolding is needed to compare the two triangulations.

The identity is recorded as the field `isPLMap_id`, that it is piecewise linear from `t₀` to the
new triangulation; the inverse direction follows (`OrderedTriangulation.IsPLMap.symm`), and the
identity as a piecewise-linear homeomorphism is
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.toPLHomeomorph`. A stratified
PL triangulation is determined by its triangulation
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.ext`): the subcomplex of a
stratum consists of the faces whose points all lie in the closed stratum
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mem_subcomplex_iff`). A
stratified PL triangulation `S` relative to the triangulation of another one `T` is one relative
to `t₀`, with the triangulation and subcomplexes of `S`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.trans`).

The supremum of the subcomplexes of the strata in a lower set `D`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetSubcomplex`)
triangulates the union of the closed strata over `D`, and is the only subcomplex that does
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.preimage_lowerSet`,
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.eq_lowerSetSubcomplex`). It is
monotone in `D`, is the subcomplex of `s` for the strata below or at `s`, the whole complex for
all strata and empty for none, and takes unions of lower sets to suprema. For the strata below
the greatest one, it triangulates the boundary of a cell.

The restriction of the triangulation of `T` to the subcomplex over `D`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetTriangulation`,
by `SymplecticGeometry.OrderedTriangulation.restrict`) is the **reference triangulation** of
`stratum ⁻¹' D`; the inclusion into `M` is piecewise linear from it, and a map into
`stratum ⁻¹' D` is piecewise linear into it exactly when its composite with the inclusion is. For
lower sets `D ≤ D'`, the points of `stratum ⁻¹' D'` whose stratum lies in `D` are triangulated
by the restriction of the reference triangulation over `D'` to the subcomplex over `D`
(`StratifiedPLTriangulation.restrictLowerSetTriangulation`),
and the inclusion of `stratum ⁻¹' D` onto them, the inverse of Tau Ceti's
`Homeomorph.Set.preimageVal`, is a piecewise-linear homeomorphism from the reference triangulation
over `D`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetPLHomeomorphRestrict`).
These spaces are the subtypes of `SymplecticGeometry.unionClosedStrata stratum D`, a definition
equal to `stratum ⁻¹' D` that `simp` does not unfold. `simp` rewrites the arguments of a term that
it cannot rewrite by congruence, such as a type, with its `rfl` lemmas. On the preimage itself it
would rewrite the coercion of a lower set such as `LowerSet.Iic s ⊔ D` into a union of preimages
inside the type of the points, and a `simp` lemma about a triangulation of that space, whose
statement has the type as it was, would then no longer be found.

The stratum of a vertex `v` of a stratified PL triangulation
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.vertexStratum`) is the stratum
of the point whose barycentric coordinates have support `{v}`; it lies below `s` exactly when
`{v}` is a face of the subcomplex of `s`. A stratified PL triangulation is **chain-stratified**
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.IsChainStratified`) when the
strata of the vertices of every face form a chain with a greatest element, in whose subcomplex the
face lies. The triangulation of a cell by its barycentric subdivision is an example
(`SymplecticGeometry.PLCell.isChainStratified_subdivision`, in
`SymplecticGeometry/AlgebraicTopology/ChainModel/Cell/Subdivision/Basic.lean`).

The vertices of a stratified PL triangulation can be given another linear order
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.reorder`), with the same
complex, homeomorphism and subcomplexes. This keeps the strata of the vertices, so the result is
chain-stratified exactly when the original one is. Gluing two triangulations needs this when the
bijection of the common vertices is not monotone.

When `M` is empty, the triangulating complex has no vertices and no faces
(`SymplecticGeometry.OrderedTriangulation.notMem_K_of_isEmpty`), so every subcomplex of a
stratified PL triangulation is empty and the triangulation is chain-stratified. The reference
triangulation with empty subcomplexes is then one
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.ofIsEmpty`); the union of
the closed strata over the empty lower set is such a space.

A stratified PL triangulation `T` of `(M, t₀, stratum)` is carried along a piecewise-linear
homeomorphism `φ : PLHomeomorph t₀ t₁` and an order isomorphism `e : I ≃o J` that `φ` respects,
`stratum' (φ x) = e (stratum x)`, to one of `(N, t₁, stratum')`, `T.map φ e h`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map`). Its triangulation is
that of `T` pushed forward along `φ` (`SymplecticGeometry.OrderedTriangulation.map`), with the
vertices and the complex of `T`, and its subcomplex at `t : J` is that of `T` at `e.symm t`. The
identity of `N` is piecewise linear from `t₁` to it: read back in `M`, it is `φ⁻¹` followed by
the identity of `M` from `t₀` to the triangulation of `T`. Transport along the identity is the
identity, transport along a composite is the composite of the transports, and `φ`, `φ.symm` give
inverse bijections
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mapEquiv`). Transport keeps
the stratum of a vertex up to `e`, and so keeps chain-stratified triangulations
chain-stratified.

More generally, `T` is carried along `φ` and a monotone map `e : I →o J` that `φ` respects to
`T.mapOrderHom φ e h`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mapOrderHom`), with the same
triangulation and, at `u : J`, the supremum of the subcomplexes of `T` at the `i` with `e i ≤ u`.
This applies where `e` is only an order embedding, such as the inclusion of the strata of a face
of a cell into those of the cell. For an order isomorphism it is `map`, and the lemmas on
chain-stratification for `map` follow from those for it. It is functorial in `(φ, e)`. It keeps
the stratum of a vertex up to `e` and keeps chain-stratified triangulations chain-stratified, with
the converse when `e` reflects the order.

Cells (`SymplecticGeometry.PLCell`, in
`SymplecticGeometry/AlgebraicTopology/ChainModel/Cell/Basic.lean`) have fields of this form, and
their PL triangulations (`SymplecticGeometry.PLCell.PLTriangulation`, in
`SymplecticGeometry/AlgebraicTopology/ChainModel/Cell/PLTriangulation/Basic.lean`) are stratified
PL triangulations. The transports of PL triangulations of a cell and of its boundary along an
isomorphism of cells are instances of `StratifiedPLTriangulation.map`.

## Main definitions

* `SymplecticGeometry.unionClosedStrata`: the union of the closed strata of a map over a lower set,
  the points whose stratum lies in it.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`: stratified PL
  triangulations.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.toPLHomeomorph`: the
  identity, as a piecewise-linear homeomorphism from the reference triangulation to a stratified
  PL triangulation.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.trans`: a stratified PL
  triangulation relative to the triangulation of another, read relative to the reference one.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetSubcomplex`: the
  subcomplex over a lower set of strata.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetTriangulation`,
  `StratifiedPLTriangulation.restrictLowerSetTriangulation`:
  the reference triangulation of the union of the closed strata over a lower set, and of the
  points of that union over a larger lower set whose stratum lies in a smaller one.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetPLHomeomorphRestrict`:
  the inclusion of the union over a lower set onto that piece of the union over a larger one, as
  a piecewise-linear homeomorphism.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mapEquiv`: the transport of
  a stratified PL triangulation along a piecewise-linear homeomorphism and an order isomorphism of
  the strata, and the bijection it gives.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mapOrderHom`: the transport
  of a stratified PL triangulation along a piecewise-linear homeomorphism and a monotone map of
  the strata.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.vertexStratum`: the stratum
  of a vertex.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.IsChainStratified`: the
  strata of the vertices of every face form a chain, whose greatest element has the face in its
  subcomplex.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.reorder`: the same
  stratified PL triangulation with another order on the vertices.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.ofIsEmpty`: the stratified
  PL triangulation of an empty space.

## Main results

* `SymplecticGeometry.OrderedTriangulation.preimage_Iic_of_stratum_le_iff`,
  `SymplecticGeometry.OrderedTriangulation.mem_iff_of_stratum_le_iff`,
  `SymplecticGeometry.OrderedTriangulation.le_of_stratum_le_iff`,
  `SymplecticGeometry.OrderedTriangulation.apply_top_of_stratum_le_iff`: a family of subcomplexes
  that triangulates the closed strata of a map gives each closed stratum as the image of a
  polyhedron, has as faces the faces whose points lie in the closed stratum, is monotone, and is
  the whole complex at a greatest index.
* `SymplecticGeometry.OrderedTriangulation.eq_of_stratum_le_iff`: two such families for the same
  map in the same triangulation are equal.
* `SymplecticGeometry.OrderedTriangulation.preimage_lowerSet_of_stratum_le_iff`,
  `SymplecticGeometry.OrderedTriangulation.eq_iSup_of_stratum_le_iff`: the union of the closed
  strata over a lower set is the image of the polyhedron of the supremum of the family over it,
  and of no other subcomplex.
* `SymplecticGeometry.OrderedTriangulation.isClosed_preimage_lowerSet_of_stratum_le_iff`,
  `SymplecticGeometry.OrderedTriangulation.isClosed_preimage_Iic_of_stratum_le_iff`: for such a
  family, the union of the closed strata over a lower set is closed, and so is each closed stratum.
* `SymplecticGeometry.OrderedTriangulation.map_eq_of_stratum_le_iff`: two such families for the
  same map, in two triangulations, correspond under a bijection of vertices that induces the
  identity.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.preimage_Iic`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.isClosed_preimage_Iic`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.subcomplex_mono`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.subcomplex_top`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mem_subcomplex_iff`: these
  facts for a stratified PL triangulation.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.ext`: a stratified PL
  triangulation is determined by its triangulation.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.preimage_lowerSet`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.eq_lowerSetSubcomplex`: the
  union of the closed strata over a lower set is the image of the polyhedron of the subcomplex
  over it, and of no other subcomplex.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.isClosed_preimage_lowerSet`,
  `StratifiedPLTriangulation.isClosed_preimage_val_preimage_lowerSet`: the union of the closed
  strata over a lower set is closed, and so are the points of it whose stratum lies in another
  lower set.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetSubcomplex_Iic`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetSubcomplex_top`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetSubcomplex_bot`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetSubcomplex_sup`:
  `lowerSetSubcomplex` on principal lower sets and under the lattice operations on lower sets.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map_refl`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map_map`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map_symm_map`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map_map_symm`: transport
  along the identity is the identity, transport along a composite is the composite of the
  transports, and transport along the inverses undoes it.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.vertexStratum_le_iff`: the
  stratum of a vertex `v` lies below `s` exactly when `{v}` lies in the subcomplex of `s`.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.isChainStratified_iff`: a
  stratified PL triangulation is chain-stratified exactly when the strata of the vertices of every
  face form a chain and the face lies in the subcomplex of the stratum of one of its vertices;
  by `StratifiedPLTriangulation.isChainStratified_iff_exists_mem_subcomplex`, the second
  condition alone is equivalent.
* `StratifiedPLTriangulation.IsChainStratified.mem_subcomplex_of_vertexStratum_le`,
  `StratifiedPLTriangulation.IsChainStratified.isFull_subcomplex`,
  `StratifiedPLTriangulation.IsChainStratified.isFull_iSup_subcomplex`,
  `StratifiedPLTriangulation.IsChainStratified.isFull_lowerSetSubcomplex`:
  in a chain-stratified triangulation, a face whose vertices all have strata below `s` lies in
  the subcomplex of `s`, so that the subcomplex of each stratum, and the supremum of the
  subcomplexes of any set of strata, is full in the triangulating complex.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.IsChainStratified.map`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.isChainStratified_map_iff`:
  transport keeps chain-stratified triangulations chain-stratified.
* `StratifiedPLTriangulation.mapOrderHom_toOrderHom`,
  `StratifiedPLTriangulation.IsChainStratified.mapOrderHom`,
  `StratifiedPLTriangulation.isChainStratified_mapOrderHom_iff`:
  transport along a monotone map of the strata extends `map`, keeps chain-stratified
  triangulations chain-stratified, and reflects this when the map reflects the order.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.vertexStratum_reorder`,
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.isChainStratified_reorder_iff`:
  a change of the vertex order keeps the strata of the vertices and chain-stratification.
* `StratifiedPLTriangulation.IsChainStratified.of_vertexEquiv`: chain-stratification passes
  back along an equivalence of vertices that matches the complexes and the subcomplexes of the
  strata.
* `StratifiedPLTriangulation.subcomplex_eq_bot_of_isEmpty`,
  `StratifiedPLTriangulation.isChainStratified_of_isEmpty`: a stratified PL triangulation of an
  empty space has empty subcomplexes and is chain-stratified.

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

/-! ### The union of the closed strata over a lower set -/

section UnionClosedStrata

variable {M : Type*} {I : Type*} [Preorder I]

/-- The **union of the closed strata** of a map `stratum : M → I` over a lower set `D` of `I`: the
points whose stratum lies in `D`, that is, `stratum ⁻¹' D`. It is a definition of its own, and
not that preimage, so that `simp` keeps it as it is in the types of its points: otherwise `simp`
would rewrite the coercion of a lower set such as `LowerSet.Iic s ⊔ D` there, by the `rfl` lemmas
`LowerSet.coe_sup`, `LowerSet.coe_Iic` and `Set.preimage_union`, and `simp` lemmas about
triangulations of it would no longer match. The body is exposed so that other files can use
that it is that preimage by definition. -/
@[expose]
def unionClosedStrata (stratum : M → I) (D : LowerSet I) : Set M :=
  stratum ⁻¹' (D : Set I)

/-- The union of the closed strata over a lower set `D` is the preimage of `D`. -/
theorem unionClosedStrata_def (stratum : M → I) (D : LowerSet I) :
    unionClosedStrata stratum D = stratum ⁻¹' (D : Set I) :=
  (rfl)

/-- A point lies in the union of the closed strata over a lower set `D` exactly when its stratum
lies in `D`. -/
@[simp]
theorem mem_unionClosedStrata {stratum : M → I} {D : LowerSet I} {x : M} :
    x ∈ unionClosedStrata stratum D ↔ stratum x ∈ D :=
  Iff.rfl

/-- The union of the closed strata grows with the lower set. -/
theorem unionClosedStrata_mono (stratum : M → I) : Monotone (unionClosedStrata stratum) :=
  fun _ _ h => Set.preimage_mono (LowerSet.coe_subset_coe.mpr h)

/-- The union of the closed strata over the empty lower set is empty. -/
@[simp]
theorem unionClosedStrata_bot (stratum : M → I) : unionClosedStrata stratum ⊥ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ => id

instance (stratum : M → I) : IsEmpty (unionClosedStrata stratum ⊥) :=
  ⟨fun x => x.property⟩

end UnionClosedStrata

namespace OrderedTriangulation

/-! ### Subcomplexes that triangulate the closed strata of a map

The lemmas of this section hold for any map `stratum : M → I` to a preorder and any family `L` of
subcomplexes of the complex of an ordered triangulation `t` of `M` such that `stratum x ≤ s`
exactly when `t.e.symm x` lies in the polyhedron of `L s`. -/

section StratumLeIff

variable {M : Type*} [TopologicalSpace M] (t : OrderedTriangulation M) {I : Type*} [Preorder I]
  {stratum : M → I} {L : I → PreAbstractSimplicialComplex t.ι}

/-- If `stratum x ≤ s` exactly when `t.e.symm x` lies in the polyhedron of `L s`, then the closed
stratum of `s` is the image under `t.e` of the polyhedron of `L s`. -/
theorem preimage_Iic_of_stratum_le_iff
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    (s : I) :
    stratum ⁻¹' Iic s = t.e '' AbstractSimplicialComplex.realizationPolyhedron t.K (L s) := by
  rw [t.e.image_eq_preimage_symm]
  exact Set.ext fun x => h x s

/-- If `stratum x ≤ s` exactly when `t.e.symm x` lies in the polyhedron of `L s`, then
`stratum x ≤ s` exactly when the support of the barycentric coordinates of `t.e.symm x` is a face
of `L s`. -/
theorem stratum_le_iff_support_mem_of_stratum_le_iff
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    (x : M) (s : I) : stratum x ≤ s ↔ (t.e.symm x).val.support ∈ L s :=
  (h x s).trans AbstractSimplicialComplex.mem_realizationPolyhedron

/-- If `stratum x ≤ s` exactly when `t.e.symm x` lies in the polyhedron of `L s`, then every face
`σ` of `t.K` is the support of the barycentric coordinates of `t.e.symm x` for some point `x`,
and `stratum x ≤ s` exactly when `σ` is a face of `L s`. -/
theorem exists_support_eq_of_stratum_le_iff
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    {σ : Finset t.ι} (hσ : σ ∈ t.K.toPreAbstractSimplicialComplex) :
    ∃ x : M, (t.e.symm x).val.support = σ ∧ ∀ s, stratum x ≤ s ↔ σ ∈ L s := by
  obtain ⟨y, hy⟩ := AbstractSimplicialComplex.exists_support_eq hσ
  have hx : (t.e.symm (t.e y)).val.support = σ := by rw [Homeomorph.symm_apply_apply, hy]
  exact ⟨t.e y, hx, fun s => hx ▸ t.stratum_le_iff_support_mem_of_stratum_le_iff h _ s⟩

/-- If each `L s` is a subcomplex of `t.K` and `stratum x ≤ s` exactly when `t.e.symm x` lies in
the polyhedron of `L s`, then `σ` is a face of `L s` exactly when it is a face of `t.K` and every
point `x` whose barycentric coordinates `t.e.symm x` have support `σ` has `stratum x ≤ s`. -/
theorem mem_iff_of_stratum_le_iff (hL : ∀ s, L s ≤ t.K.toPreAbstractSimplicialComplex)
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    {σ : Finset t.ι} {s : I} :
    σ ∈ L s ↔ σ ∈ t.K.toPreAbstractSimplicialComplex ∧
      ∀ x : M, (t.e.symm x).val.support = σ → stratum x ≤ s := by
  refine ⟨fun hσ => ⟨hL s hσ, fun x hx =>
    (t.stratum_le_iff_support_mem_of_stratum_le_iff h x s).mpr (hx ▸ hσ)⟩, fun ⟨hσ, hs⟩ => ?_⟩
  obtain ⟨x, hx, hxs⟩ := t.exists_support_eq_of_stratum_le_iff h hσ
  exact (hxs s).mp (hs x hx)

/-- If each `L s` is a subcomplex of `t.K` and `stratum x ≤ s` exactly when `t.e.symm x` lies in
the polyhedron of `L s`, then `L` is monotone. -/
theorem le_of_stratum_le_iff (hL : ∀ s, L s ≤ t.K.toPreAbstractSimplicialComplex)
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    {s s' : I} (hss' : s ≤ s') : L s ≤ L s' := by
  intro σ hσ
  obtain ⟨x, -, hx⟩ := t.exists_support_eq_of_stratum_le_iff h (hL s hσ)
  exact (hx s').mp (((hx s).mpr hσ).trans hss')

/-- If each `L s` is a subcomplex of `t.K` and `stratum x ≤ s` exactly when `t.e.symm x` lies in
the polyhedron of `L s`, then `L ⊤` is the whole of `t.K`. -/
theorem apply_top_of_stratum_le_iff [OrderTop I]
    (hL : ∀ s, L s ≤ t.K.toPreAbstractSimplicialComplex)
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s)) :
    L ⊤ = t.K.toPreAbstractSimplicialComplex := by
  refine le_antisymm (hL ⊤) fun σ hσ => ?_
  obtain ⟨x, -, hx⟩ := t.exists_support_eq_of_stratum_le_iff h hσ
  exact (hx ⊤).mp le_top

/-- If the families `L` and `L'` of subcomplexes of `t.K` both triangulate the closed strata of
the same map `stratum`, in the sense of the hypotheses of `mem_iff_of_stratum_le_iff`, then they
are equal. -/
theorem eq_of_stratum_le_iff {L' : I → PreAbstractSimplicialComplex t.ι}
    (hL : ∀ s, L s ≤ t.K.toPreAbstractSimplicialComplex)
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    (hL' : ∀ s, L' s ≤ t.K.toPreAbstractSimplicialComplex)
    (h' : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L' s)) :
    L = L' :=
  funext fun _ => SetLike.ext fun _ =>
    (t.mem_iff_of_stratum_le_iff hL h).trans (t.mem_iff_of_stratum_le_iff hL' h').symm

/-- If `stratum x ≤ s` exactly when `t.e.symm x` lies in the polyhedron of `L s`, then the stratum
of `x` lies in a lower set `D` exactly when the support of the barycentric coordinates of
`t.e.symm x` is a face of the supremum of the `L s` over `s ∈ D`. -/
theorem stratum_mem_iff_support_mem_iSup_of_stratum_le_iff
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    (D : LowerSet I) (x : M) :
    stratum x ∈ D ↔ (t.e.symm x).val.support ∈ ⨆ s ∈ D, L s := by
  simp_rw [PreAbstractSimplicialComplex.mem_iSup₂,
    ← t.stratum_le_iff_support_mem_of_stratum_le_iff h]
  exact ⟨fun hx => ⟨_, hx, le_rfl⟩, fun ⟨_, hs, hx⟩ => D.lower hx hs⟩

/-- If `stratum x ≤ s` exactly when `t.e.symm x` lies in the polyhedron of `L s`, then the union
of the closed strata over a lower set `D` is the image under `t.e` of the polyhedron of the
supremum of the `L s` over `s ∈ D`. -/
theorem preimage_lowerSet_of_stratum_le_iff
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    (D : LowerSet I) :
    stratum ⁻¹' (D : Set I) =
      t.e '' AbstractSimplicialComplex.realizationPolyhedron t.K (⨆ s ∈ D, L s) := by
  rw [t.e.image_eq_preimage_symm]
  exact Set.ext fun x => (t.stratum_mem_iff_support_mem_iSup_of_stratum_le_iff h D x).trans
    AbstractSimplicialComplex.mem_realizationPolyhedron.symm

/-- If `stratum x ≤ s` exactly when `t.e.symm x` lies in the polyhedron of `L s`, then the union
of the closed strata of `stratum` over a lower set is closed. -/
theorem isClosed_preimage_lowerSet_of_stratum_le_iff
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    (D : LowerSet I) : IsClosed (stratum ⁻¹' (D : Set I)) := by
  rw [t.preimage_lowerSet_of_stratum_le_iff h D]
  exact t.e.isClosedMap _ (AbstractSimplicialComplex.isClosed_realizationPolyhedron _ _)

/-- If `stratum x ≤ s` exactly when `t.e.symm x` lies in the polyhedron of `L s`, then the closed
strata of `stratum` are closed. -/
theorem isClosed_preimage_Iic_of_stratum_le_iff
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    (s : I) : IsClosed (stratum ⁻¹' Iic s) := by
  simpa using t.isClosed_preimage_lowerSet_of_stratum_le_iff h (LowerSet.Iic s)

/-- If each `L s` is a subcomplex of `t.K` and `stratum x ≤ s` exactly when `t.e.symm x` lies in
the polyhedron of `L s`, then the supremum of the `L s` over a lower set `D` is the only
subcomplex of `t.K` whose polyhedron has the union of the closed strata over `D` as its image
under `t.e`. -/
theorem eq_iSup_of_stratum_le_iff (hL : ∀ s, L s ≤ t.K.toPreAbstractSimplicialComplex)
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    (D : LowerSet I) {P : PreAbstractSimplicialComplex t.ι}
    (hP : P ≤ t.K.toPreAbstractSimplicialComplex)
    (hA : stratum ⁻¹' (D : Set I) = t.e '' AbstractSimplicialComplex.realizationPolyhedron t.K P) :
    P = ⨆ s ∈ D, L s :=
  (AbstractSimplicialComplex.realizationPolyhedron_inj hP (iSup₂_le fun s _ => hL s)).mp <|
    t.e.injective.image_injective (hA.symm.trans (t.preimage_lowerSet_of_stratum_le_iff h D))

variable {t} {t' : OrderedTriangulation M} {L' : I → PreAbstractSimplicialComplex t'.ι} in
/-- Let `t` and `t'` be ordered triangulations of `M` and `g` a bijection of their vertices that
realizes the identity of `M` in barycentric coordinates (`OrderedTriangulation.Realizes`), so
that it carries the faces of `t.K` onto those of `t'.K` (`OrderedTriangulation.Realizes.map_eq`).
If the families `L` and `L'` of subcomplexes of `t.K` and `t'.K` both triangulate the closed
strata of the same map `stratum`, then `g` carries each `L s` onto `L' s`. -/
theorem map_eq_of_stratum_le_iff (g : t.ι ≃ t'.ι) (hx : t.Realizes t' g id)
    (hL : ∀ s, L s ≤ t.K.toPreAbstractSimplicialComplex)
    (h : ∀ x s, stratum x ≤ s ↔
      t.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t.K (L s))
    (hL' : ∀ s, L' s ≤ t'.K.toPreAbstractSimplicialComplex)
    (h' : ∀ x s, stratum x ≤ s ↔
      t'.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron t'.K (L' s))
    (s : I) : (L s).map g = L' s := by
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_map_equiv_iff, t.mem_iff_of_stratum_le_iff hL h,
    t'.mem_iff_of_stratum_le_iff hL' h', ← hx.map_eq Function.surjective_id,
    PreAbstractSimplicialComplex.mem_map_equiv_iff]
  refine and_congr_right fun _ => forall_congr' fun x => imp_congr_left ?_
  -- `hx.support_e_symm_val` is stated at `id x`; the `show` reads it at `x`.
  rw [show (t'.e.symm x).val.support = _ from hx.support_e_symm_val x]
  generalize (t.e.symm x).val.support = τ
  constructor <;> rintro rfl <;> simp [Finset.map_eq_image, Finset.image_image]

end StratumLeIff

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
  PLHomeomorph.coe_symm_eq_id T.coe_toPLHomeomorph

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

include T in
/-- The closed strata of a map with a stratified PL triangulation are closed. -/
theorem isClosed_preimage_Iic (s : I) : IsClosed (stratum ⁻¹' Iic s) :=
  T.triangulation.isClosed_preimage_Iic_of_stratum_le_iff T.stratum_le_iff s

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

/-- A stratified PL triangulation `S` relative to the triangulation of a stratified PL
triangulation `T`, read as a stratified PL triangulation relative to `t₀`: the triangulation and
subcomplexes of `S`. The identity of `M` is piecewise linear from `t₀` to it, as the composite of
the identities from `t₀` to the triangulation of `T` and from there to that of `S`. -/
@[expose]
def trans (S : T.triangulation.StratifiedPLTriangulation stratum) :
    t₀.StratifiedPLTriangulation stratum where
  triangulation := S.triangulation
  isPLMap_id := S.isPLMap_id.comp T.isPLMap_id
  subcomplex := S.subcomplex
  subcomplex_le := S.subcomplex_le
  stratum_le_iff := S.stratum_le_iff

/-- The triangulation of `T.trans S` is that of `S`. -/
@[simp]
theorem trans_triangulation (S : T.triangulation.StratifiedPLTriangulation stratum) :
    (T.trans S).triangulation = S.triangulation :=
  (rfl)

/-- The subcomplex of a stratum in `T.trans S` is its subcomplex in `S`. -/
@[simp]
theorem trans_subcomplex (S : T.triangulation.StratifiedPLTriangulation stratum) (s : I) :
    (T.trans S).subcomplex s = S.subcomplex s :=
  (rfl)

/-! ### Chain-stratified triangulations -/

/-- The **stratum of a vertex** `v` of a stratified PL triangulation: the stratum of the point of
`M` whose barycentric coordinates in the triangulation have support `{v}`, the point that the
vertex `v` of the realization gives. -/
def vertexStratum (v : T.triangulation.ι) : I :=
  stratum (T.triangulation.e (AbstractSimplicialComplex.vertex T.triangulation.K v))

theorem vertexStratum_def (v : T.triangulation.ι) :
    T.vertexStratum v =
      stratum (T.triangulation.e (AbstractSimplicialComplex.vertex T.triangulation.K v)) :=
  (rfl)

/-- The stratum of a vertex `v` is that of every point whose barycentric coordinates have support
`{v}`. -/
theorem vertexStratum_eq_of_support_eq {x : M} {v : T.triangulation.ι}
    (hx : (T.triangulation.e.symm x).val.support = {v}) : T.vertexStratum v = stratum x := by
  rw [vertexStratum_def, ← AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ _ hx,
    Homeomorph.apply_symm_apply]

/-- The stratum of a vertex `v` lies below `s` exactly when the singleton `{v}` is a face of the
subcomplex of `s`. -/
theorem vertexStratum_le_iff {v : T.triangulation.ι} {s : I} :
    T.vertexStratum v ≤ s ↔ {v} ∈ T.subcomplex s := by
  rw [vertexStratum_def, T.stratum_le_iff_support_mem, Homeomorph.symm_apply_apply,
    AbstractSimplicialComplex.support_vertex]

/-- If a face `σ` lies in the subcomplex of `s`, the stratum of every vertex of `σ` lies below
`s`. -/
theorem vertexStratum_le_of_mem_subcomplex {σ : Finset T.triangulation.ι} {s : I}
    (hσ : σ ∈ T.subcomplex s) {v : T.triangulation.ι} (hv : v ∈ σ) : T.vertexStratum v ≤ s :=
  T.vertexStratum_le_iff.mpr <|
    ((T.subcomplex s).isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)

/-- A stratified PL triangulation is **chain-stratified** when, for every face `σ` of its
triangulating complex, the strata of the vertices of `σ` (`vertexStratum`) form a chain with a
greatest element `u`, and `σ` is a face of the subcomplex of `u`. -/
def IsChainStratified : Prop :=
  ∀ σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex,
    IsChain (· ≤ ·) (T.vertexStratum '' (σ : Set T.triangulation.ι)) ∧
      ∃ u, IsGreatest (T.vertexStratum '' (σ : Set T.triangulation.ι)) u ∧ σ ∈ T.subcomplex u

theorem isChainStratified_def :
    T.IsChainStratified ↔ ∀ σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex,
      IsChain (· ≤ ·) (T.vertexStratum '' (σ : Set T.triangulation.ι)) ∧
        ∃ u, IsGreatest (T.vertexStratum '' (σ : Set T.triangulation.ι)) u ∧
          σ ∈ T.subcomplex u :=
  Iff.rfl

/-- A stratified PL triangulation is chain-stratified exactly when, for every face `σ` of its
triangulating complex, the strata of the vertices of `σ` form a chain and `σ` is a face of the
subcomplex of the stratum of one of its vertices: that stratum is then the greatest one. -/
theorem isChainStratified_iff :
    T.IsChainStratified ↔ ∀ σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex,
      IsChain (· ≤ ·) (T.vertexStratum '' (σ : Set T.triangulation.ι)) ∧
        ∃ w ∈ σ, σ ∈ T.subcomplex (T.vertexStratum w) := by
  refine forall₂_congr fun σ _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨u, ⟨⟨w, hw, rfl⟩, -⟩, hσ⟩
    exact ⟨w, hw, hσ⟩
  · rintro ⟨w, hw, hσ⟩
    refine ⟨_, ⟨⟨w, hw, rfl⟩, ?_⟩, hσ⟩
    rintro _ ⟨v, hv, rfl⟩
    exact T.vertexStratum_le_of_mem_subcomplex hσ hv

/-- A stratified PL triangulation is chain-stratified exactly when every face `σ` of its
triangulating complex is a face of the subcomplex of the stratum of one of its vertices. The
chain condition follows, by applying this to the edges of `σ`. -/
theorem isChainStratified_iff_exists_mem_subcomplex :
    T.IsChainStratified ↔ ∀ σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex,
      ∃ w ∈ σ, σ ∈ T.subcomplex (T.vertexStratum w) := by
  rw [isChainStratified_iff]
  refine ⟨fun hT σ hσ => (hT σ hσ).2, fun hT σ hσ => ⟨?_, hT σ hσ⟩⟩
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ -
  obtain ⟨u, hu, hmem⟩ := hT {v, w} ((T.triangulation.K.isRelLowerSet_faces hσ).2
    (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw)) (Finset.insert_nonempty _ _))
  have hv' := T.vertexStratum_le_of_mem_subcomplex hmem (Finset.mem_insert_self v {w})
  have hw' := T.vertexStratum_le_of_mem_subcomplex hmem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  obtain rfl | rfl := (Finset.mem_insert.mp hu).imp_right Finset.mem_singleton.mp
  · exact Or.inr hw'
  · exact Or.inl hv'

/-! ### Stratified PL triangulations of an empty space -/

section IsEmpty

variable [IsEmpty M]

/-- Every subcomplex of a stratified PL triangulation of an empty space is empty. -/
theorem subcomplex_eq_bot_of_isEmpty (s : I) : T.subcomplex s = ⊥ :=
  le_bot_iff.mp fun σ hσ => (T.triangulation.notMem_K_of_isEmpty σ (T.subcomplex_le s hσ)).elim

/-- Every stratified PL triangulation of an empty space is chain-stratified, since its
triangulating complex has no faces. -/
theorem isChainStratified_of_isEmpty : T.IsChainStratified := fun σ hσ =>
  (T.triangulation.notMem_K_of_isEmpty σ hσ).elim

variable (t₀ stratum)

/-- The **stratified PL triangulation of an empty space**: the reference triangulation `t₀`
itself, with the empty subcomplex at every stratum. -/
def ofIsEmpty : t₀.StratifiedPLTriangulation stratum where
  triangulation := t₀
  isPLMap_id := t₀.isPLMap_id
  subcomplex _ := ⊥
  subcomplex_le _ := bot_le
  stratum_le_iff x := isEmptyElim x

/-- The triangulation of the stratified PL triangulation of an empty space is the reference
triangulation. -/
@[simp]
theorem ofIsEmpty_triangulation : (ofIsEmpty t₀ stratum).triangulation = t₀ :=
  (rfl)

/-- Every subcomplex of the stratified PL triangulation of an empty space is empty. -/
@[simp]
theorem ofIsEmpty_subcomplex (s : I) : (ofIsEmpty t₀ stratum).subcomplex s = ⊥ :=
  (rfl)

end IsEmpty

/-! ### The subcomplex over a lower set of strata -/

/-- The subcomplex of a stratified PL triangulation over a lower set `D` of strata: the supremum of
the subcomplexes of the strata in `D`. Its polyhedron is the union of the closed strata over `D`
(`preimage_lowerSet`). -/
def lowerSetSubcomplex (D : LowerSet I) : PreAbstractSimplicialComplex T.triangulation.ι :=
  ⨆ s ∈ D, T.subcomplex s

/-- The subcomplex over a lower set `D` is the supremum of the subcomplexes of the strata in
`D`. -/
theorem lowerSetSubcomplex_def (D : LowerSet I) :
    T.lowerSetSubcomplex D = ⨆ s ∈ D, T.subcomplex s :=
  (rfl)

/-- A face lies in the subcomplex over a lower set `D` exactly when it lies in the subcomplex of
some stratum in `D`. -/
@[simp]
theorem mem_lowerSetSubcomplex_iff {D : LowerSet I} {σ : Finset T.triangulation.ι} :
    σ ∈ T.lowerSetSubcomplex D ↔ ∃ s ∈ D, σ ∈ T.subcomplex s := by
  simp [lowerSetSubcomplex_def]

/-- A vertex lies in the subcomplex over a lower set `D` exactly when it is a vertex of the
subcomplex of some stratum in `D`. -/
theorem mem_vertices_lowerSetSubcomplex_iff {D : LowerSet I} {v : T.triangulation.ι} :
    v ∈ (T.lowerSetSubcomplex D).vertices ↔ ∃ s ∈ D, v ∈ (T.subcomplex s).vertices := by
  simp [PreAbstractSimplicialComplex.mem_vertices]

/-- The subcomplex over a lower set is a subcomplex of the triangulating complex. -/
theorem lowerSetSubcomplex_le (D : LowerSet I) :
    T.lowerSetSubcomplex D ≤ T.triangulation.K.toPreAbstractSimplicialComplex :=
  iSup₂_le fun s _ => T.subcomplex_le s

/-- The subcomplex of a stratum `s` lies in the subcomplex over any lower set `D` containing
`s`. -/
theorem subcomplex_le_lowerSetSubcomplex {D : LowerSet I} {s : I} (hs : s ∈ D) :
    T.subcomplex s ≤ T.lowerSetSubcomplex D :=
  le_iSup₂ (f := fun s (_ : s ∈ D) => T.subcomplex s) s hs

/-- The subcomplex over a lower set is monotone in the lower set. -/
theorem lowerSetSubcomplex_mono {D D' : LowerSet I} (h : D ≤ D') :
    T.lowerSetSubcomplex D ≤ T.lowerSetSubcomplex D' :=
  iSup₂_le fun _ hs => T.subcomplex_le_lowerSetSubcomplex (h hs)

/-- The subcomplex over the strata below or at `s` is the subcomplex of `s`. -/
@[simp]
theorem lowerSetSubcomplex_Iic (s : I) :
    T.lowerSetSubcomplex (LowerSet.Iic s) = T.subcomplex s :=
  le_antisymm (iSup₂_le fun _ ht => T.subcomplex_mono ht)
    (T.subcomplex_le_lowerSetSubcomplex le_rfl)

/-- The subcomplex over the lower set of all strata is the triangulating complex. -/
@[simp]
theorem lowerSetSubcomplex_top [OrderTop I] :
    T.lowerSetSubcomplex ⊤ = T.triangulation.K.toPreAbstractSimplicialComplex :=
  le_antisymm (T.lowerSetSubcomplex_le ⊤)
    (T.subcomplex_top ▸ T.subcomplex_le_lowerSetSubcomplex trivial)

/-- The subcomplex over the empty lower set has no faces. -/
@[simp]
theorem lowerSetSubcomplex_bot : T.lowerSetSubcomplex ⊥ = ⊥ := by
  simp [lowerSetSubcomplex_def]

/-- The subcomplex over the union of two lower sets is the supremum of their subcomplexes. -/
@[simp]
theorem lowerSetSubcomplex_sup (D D' : LowerSet I) :
    T.lowerSetSubcomplex (D ⊔ D') = T.lowerSetSubcomplex D ⊔ T.lowerSetSubcomplex D' :=
  SetLike.ext fun σ => by simp [or_and_right, exists_or]

/-- A point lies in a closed stratum over a lower set `D` exactly when the support of its
barycentric coordinates is a face of the subcomplex over `D`. -/
theorem stratum_mem_iff_support_mem (D : LowerSet I) (x : M) :
    stratum x ∈ D ↔ (T.triangulation.e.symm x).val.support ∈ T.lowerSetSubcomplex D :=
  T.triangulation.stratum_mem_iff_support_mem_iSup_of_stratum_le_iff T.stratum_le_iff D x

/-- The union of the closed strata over a lower set `D` is the image, under the triangulation
homeomorphism, of the polyhedron of the subcomplex over `D`. -/
theorem preimage_lowerSet (D : LowerSet I) :
    stratum ⁻¹' (D : Set I) = T.triangulation.e ''
      AbstractSimplicialComplex.realizationPolyhedron T.triangulation.K (T.lowerSetSubcomplex D) :=
  T.triangulation.preimage_lowerSet_of_stratum_le_iff T.stratum_le_iff D

include T in
/-- The union of the closed strata over a lower set of a map with a stratified PL triangulation
is closed. -/
theorem isClosed_preimage_lowerSet (D : LowerSet I) : IsClosed (stratum ⁻¹' (D : Set I)) :=
  T.triangulation.isClosed_preimage_lowerSet_of_stratum_le_iff T.stratum_le_iff D

/-- The subcomplex over a lower set `D` is the only subcomplex of the triangulating complex whose
polyhedron is the union of the closed strata over `D`. -/
theorem eq_lowerSetSubcomplex (D : LowerSet I) {P : PreAbstractSimplicialComplex T.triangulation.ι}
    (hP : P ≤ T.triangulation.K.toPreAbstractSimplicialComplex)
    (hA : stratum ⁻¹' (D : Set I) = T.triangulation.e ''
      AbstractSimplicialComplex.realizationPolyhedron T.triangulation.K P) :
    P = T.lowerSetSubcomplex D :=
  T.triangulation.eq_iSup_of_stratum_le_iff T.subcomplex_le T.stratum_le_iff D hP hA

/-! ### The reference triangulation over a lower set of strata -/

/-- The **reference triangulation** of the union of the closed strata over a lower set `D`: the
restriction of the triangulation of `T` to the subcomplex over `D`. The body is exposed so that
its vertices are, by definition, those of that subcomplex. -/
@[expose]
def lowerSetTriangulation (D : LowerSet I) : OrderedTriangulation (unionClosedStrata stratum D) :=
  T.triangulation.restrict _ (T.lowerSetSubcomplex_le D) _ (T.preimage_lowerSet D)

/-- The reference triangulation over a lower set is the restriction of the triangulation of `T`
to the subcomplex over it. -/
theorem lowerSetTriangulation_def (D : LowerSet I) :
    T.lowerSetTriangulation D =
      T.triangulation.restrict _ (T.lowerSetSubcomplex_le D) _ (T.preimage_lowerSet D) :=
  (rfl)

/-- A face of the reference triangulation over a lower set `D` is a set of vertices of the
subcomplex over `D` that is a face of that subcomplex. -/
theorem mem_lowerSetTriangulation_K_iff (D : LowerSet I)
    (σ : Finset (T.lowerSetTriangulation D).ι) :
    σ ∈ (T.lowerSetTriangulation D).K ↔
      σ.map (Function.Embedding.subtype (· ∈ (T.lowerSetSubcomplex D).vertices)) ∈
        T.lowerSetSubcomplex D :=
  T.triangulation.mem_restrict_K_iff (T.lowerSetSubcomplex_le D) (T.preimage_lowerSet D) σ

/-- The face that supports the barycentric coordinates of a point `x` for the reference
triangulation over a lower set, mapped into the vertices of the triangulation of `T`, is the face
that supports those of `x` for the triangulation of `T`. -/
theorem map_support_lowerSetTriangulation_e_symm (D : LowerSet I)
    (x : unionClosedStrata stratum D) :
    ((T.lowerSetTriangulation D).e.symm x).val.support.map
        (Function.Embedding.subtype (· ∈ (T.lowerSetSubcomplex D).vertices)) =
      (T.triangulation.e.symm x.val).val.support :=
  T.triangulation.map_support_restrict_e_symm (T.lowerSetSubcomplex_le D) (T.preimage_lowerSet D) x

/-- The inclusion of a union of closed strata into `M` is piecewise linear from the reference
triangulation to the triangulation of `T`. -/
theorem isPLMap_lowerSetTriangulation_val (D : LowerSet I) :
    (T.lowerSetTriangulation D).IsPLMap T.triangulation Subtype.val :=
  T.triangulation.isPLMap_restrict_val (T.lowerSetSubcomplex_le D) (T.preimage_lowerSet D)

variable {T} in
/-- A map into the union of the closed strata over a lower set is piecewise linear into the
reference triangulation exactly when its composite with the inclusion into `M` is piecewise
linear into the triangulation of `T`. -/
theorem isPLMap_lowerSetTriangulation_iff {D : LowerSet I} {N : Type*} [TopologicalSpace N]
    {r : OrderedTriangulation N} {f : N → unionClosedStrata stratum D} :
    r.IsPLMap (T.lowerSetTriangulation D) f ↔ r.IsPLMap T.triangulation (Subtype.val ∘ f) :=
  T.triangulation.isPLMap_restrict_right_iff (T.lowerSetSubcomplex_le D) (T.preimage_lowerSet D)

/-! ### The closed pieces of a union over a larger lower set -/

section Pieces

variable {D D' : LowerSet I}

/-- For lower sets `D ≤ D'`, the subcomplex over `D`, on the vertices of the subcomplex over
`D'`, is a subcomplex of the triangulating complex of the reference triangulation over `D'`. -/
theorem restrict_lowerSetSubcomplex_le (h : D ≤ D') :
    (T.lowerSetSubcomplex D).restrict (T.lowerSetSubcomplex D').vertices ≤
      (T.lowerSetTriangulation D').K.toPreAbstractSimplicialComplex := fun σ hσ =>
  (T.mem_lowerSetTriangulation_K_iff D' σ).mpr <|
    T.lowerSetSubcomplex_mono h <| (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mp hσ

variable (D D') in
include T in
/-- In the union of the closed strata over a lower set `D'`, the points whose stratum lies in a
lower set `D` form a closed set. -/
theorem isClosed_preimage_val_preimage_lowerSet :
    IsClosed (Subtype.val ⁻¹' unionClosedStrata stratum D : Set (unionClosedStrata stratum D')) :=
  (T.isClosed_preimage_lowerSet D).preimage continuous_subtypeVal

variable (D D') in
/-- The points of the union of the closed strata over a lower set `D'` whose stratum lies in a
lower set `D` are the image, under the reference triangulation over `D'`, of the polyhedron of
the subcomplex over `D` on the vertices of the subcomplex over `D'`. -/
theorem preimage_val_preimage_lowerSet :
    (Subtype.val ⁻¹' unionClosedStrata stratum D : Set (unionClosedStrata stratum D')) =
      (T.lowerSetTriangulation D').e '' AbstractSimplicialComplex.realizationPolyhedron
        (T.lowerSetTriangulation D').K
        ((T.lowerSetSubcomplex D).restrict (T.lowerSetSubcomplex D').vertices) := by
  ext x
  refine (T.stratum_mem_iff_support_mem D x).trans ?_
  refine (iff_of_eq (congrArg (· ∈ T.lowerSetSubcomplex D)
    (T.map_support_lowerSetTriangulation_e_symm D' x).symm)).trans ?_
  exact (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _).symm.trans
    ((T.lowerSetTriangulation D').mem_image_e_realizationPolyhedron).symm

/-- The **reference triangulation of a closed piece** of a union of closed strata: for lower sets
`D ≤ D'`, the restriction of the reference triangulation over `D'` to the subcomplex over `D`, on
the vertices of the subcomplex over `D'`. It triangulates the points of `stratum ⁻¹' D'` whose
stratum lies in `D`. The body is exposed so that its vertices are, by definition, the vertices of
that subcomplex, as for `lowerSetTriangulation`. -/
@[expose]
def restrictLowerSetTriangulation (h : D ≤ D') :
    OrderedTriangulation
      (Subtype.val ⁻¹' unionClosedStrata stratum D : Set (unionClosedStrata stratum D')) :=
  (T.lowerSetTriangulation D').restrict _ (T.restrict_lowerSetSubcomplex_le h) _
    (T.preimage_val_preimage_lowerSet D D')

/-- The reference triangulation of a closed piece is the restriction of the reference
triangulation over the larger lower set. -/
theorem restrictLowerSetTriangulation_def (h : D ≤ D') :
    T.restrictLowerSetTriangulation h =
      (T.lowerSetTriangulation D').restrict _ (T.restrict_lowerSetSubcomplex_le h) _
        (T.preimage_val_preimage_lowerSet D D') :=
  (rfl)

/-- A face of the reference triangulation of the closed piece over `D` of the union over `D'` is
a set of its vertices that, as a set of vertices of the triangulation of `T`, is a face of the
subcomplex over `D`. -/
theorem mem_restrictLowerSetTriangulation_K_iff (h : D ≤ D')
    (σ : Finset (T.restrictLowerSetTriangulation h).ι) :
    σ ∈ (T.restrictLowerSetTriangulation h).K ↔
      (σ.map (Function.Embedding.subtype _)).map (Function.Embedding.subtype _) ∈
        T.lowerSetSubcomplex D :=
  ((T.lowerSetTriangulation D').mem_restrict_K_iff _
    (T.preimage_val_preimage_lowerSet D D') σ).trans
    (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _)

variable {T} in
/-- A map into the closed piece over `D` of the union of the closed strata over `D'` is piecewise
linear into its reference triangulation exactly when its composite with the inclusion into `M`
is piecewise linear into the triangulation of `T`. -/
theorem isPLMap_restrictLowerSetTriangulation_iff (h : D ≤ D') {N : Type*} [TopologicalSpace N]
    {r : OrderedTriangulation N}
    {f : N → (Subtype.val ⁻¹' unionClosedStrata stratum D : Set (unionClosedStrata stratum D'))} :
    r.IsPLMap (T.restrictLowerSetTriangulation h) f ↔
      r.IsPLMap T.triangulation fun x => (f x).val.val :=
  ((T.lowerSetTriangulation D').isPLMap_restrict_right_iff _
    (T.preimage_val_preimage_lowerSet D D')).trans isPLMap_lowerSetTriangulation_iff

/-- The inclusion of the closed piece over `D` of the union of the closed strata over `D'` into
`M` is piecewise linear from its reference triangulation to the triangulation of `T`. -/
theorem isPLMap_restrictLowerSetTriangulation_val (h : D ≤ D') :
    (T.restrictLowerSetTriangulation h).IsPLMap T.triangulation fun x => x.val.val :=
  (isPLMap_restrictLowerSetTriangulation_iff h).mp
    ((T.restrictLowerSetTriangulation h).isPLMap_id)

/-- The inclusion of the union of the closed strata over a lower set `D` into the union over a
larger lower set `D'`, onto the points whose stratum lies in `D`, as a piecewise-linear
homeomorphism from the reference triangulation over `D` to that of the closed piece. -/
def lowerSetPLHomeomorphRestrict (h : D ≤ D') :
    PLHomeomorph (T.lowerSetTriangulation D) (T.restrictLowerSetTriangulation h) where
  toHomeomorph := (Homeomorph.Set.preimageVal (unionClosedStrata_mono stratum h)).symm
  isPLMap := (isPLMap_restrictLowerSetTriangulation_iff h).mpr <| by
    simpa only [Homeomorph.Set.preimageVal_symm_apply] using T.isPLMap_lowerSetTriangulation_val D

/-- The homeomorphism underlying the inclusion of the union over `D` onto a closed piece of the
union over `D'` is the inverse of Tau Ceti's `Homeomorph.Set.preimageVal`. -/
theorem lowerSetPLHomeomorphRestrict_toHomeomorph (h : D ≤ D') :
    (T.lowerSetPLHomeomorphRestrict h).toHomeomorph =
      (Homeomorph.Set.preimageVal (unionClosedStrata_mono stratum h)).symm :=
  (rfl)

/-- The inclusion of the union over `D` onto a closed piece of the union over `D'` does not move
points of `M`. -/
@[simp]
theorem coe_coe_lowerSetPLHomeomorphRestrict_apply (h : D ≤ D') (x : unionClosedStrata stratum D) :
    ((T.lowerSetPLHomeomorphRestrict h x : unionClosedStrata stratum D') : M) = x := by
  rw [← PLHomeomorph.coe_toHomeomorph, T.lowerSetPLHomeomorphRestrict_toHomeomorph,
    Homeomorph.Set.preimageVal_symm_apply]

/-- The inverse of the inclusion of the union over `D` onto a closed piece of the union over `D'`
does not move points of `M`. -/
@[simp]
theorem coe_lowerSetPLHomeomorphRestrict_symm_apply (h : D ≤ D')
    (y : (Subtype.val ⁻¹' unionClosedStrata stratum D : Set (unionClosedStrata stratum D'))) :
    ((T.lowerSetPLHomeomorphRestrict h).symm y : M) = y := by
  rw [← PLHomeomorph.coe_toHomeomorph_symm, T.lowerSetPLHomeomorphRestrict_toHomeomorph,
    Homeomorph.symm_symm, Homeomorph.Set.preimageVal_apply]

/-- The inclusion of the union over `D` onto a closed piece of the union over `D'` keeps the
stratum of each point. -/
theorem stratum_lowerSetPLHomeomorphRestrict_apply (h : D ≤ D') (x : unionClosedStrata stratum D) :
    stratum (T.lowerSetPLHomeomorphRestrict h x : unionClosedStrata stratum D') = stratum x :=
  congrArg stratum (T.coe_coe_lowerSetPLHomeomorphRestrict_apply h x)

end Pieces

/-! ### Fullness of the subcomplexes of a chain-stratified triangulation -/

variable {T}

/-- In a chain-stratified triangulation, a face of the triangulating complex all of whose vertices
have strata below `s` is a face of the subcomplex of `s`: it lies in the subcomplex of the
greatest stratum of its vertices, which lies below `s`. -/
theorem IsChainStratified.mem_subcomplex_of_vertexStratum_le (hT : T.IsChainStratified)
    {σ : Finset T.triangulation.ι} (hσ : σ ∈ T.triangulation.K.toPreAbstractSimplicialComplex)
    {s : I} (h : ∀ v ∈ σ, T.vertexStratum v ≤ s) : σ ∈ T.subcomplex s := by
  obtain ⟨-, -, ⟨⟨w, hw, rfl⟩, -⟩, hσw⟩ := hT σ hσ
  exact T.subcomplex_mono (h w hw) hσw

/-- In a chain-stratified triangulation, the supremum of the subcomplexes of the strata in any set
`D` is full in the triangulating complex: a face of the complex whose vertices are all vertices of
that supremum is a face of it. -/
theorem IsChainStratified.isFull_iSup_subcomplex (hT : T.IsChainStratified) (D : Set I) :
    (⨆ s ∈ D, T.subcomplex s).IsFull T.triangulation.K.toPreAbstractSimplicialComplex := by
  refine PreAbstractSimplicialComplex.isFull_def.mpr fun τ hτ hτD ↦ ?_
  obtain ⟨-, -, ⟨⟨w, hw, rfl⟩, -⟩, hτw⟩ := hT τ hτ
  obtain ⟨s, hs, hws⟩ := PreAbstractSimplicialComplex.mem_iSup₂.mp
    (PreAbstractSimplicialComplex.mem_vertices.mp (hτD hw))
  exact PreAbstractSimplicialComplex.mem_iSup₂.mpr
    ⟨s, hs, T.subcomplex_mono (T.vertexStratum_le_iff.mpr hws) hτw⟩

/-- In a chain-stratified triangulation, the subcomplex of each stratum `s` is full in the
triangulating complex: a face of the complex whose vertices are all vertices of the subcomplex of
`s` is a face of it. -/
theorem IsChainStratified.isFull_subcomplex (hT : T.IsChainStratified) (s : I) :
    (T.subcomplex s).IsFull T.triangulation.K.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.isFull_def.mpr fun _ hτ hτs ↦
    hT.mem_subcomplex_of_vertexStratum_le hτ fun _ hv ↦
      T.vertexStratum_le_iff.mpr (PreAbstractSimplicialComplex.mem_vertices.mp (hτs hv))

/-- In a chain-stratified triangulation, the subcomplex over a lower set of strata is full in the
triangulating complex. -/
theorem IsChainStratified.isFull_lowerSetSubcomplex (hT : T.IsChainStratified) (D : LowerSet I) :
    (T.lowerSetSubcomplex D).IsFull T.triangulation.K.toPreAbstractSimplicialComplex :=
  hT.isFull_iSup_subcomplex D

/-! ### Changing the order of the vertices -/

variable (T) in
/-- A stratified PL triangulation `T` with the vertices of its triangulation ordered by another
linear order `o`: the triangulation `T.triangulation.reorder o`, with the subcomplexes of `T`.
The body is exposed so that its triangulation and subcomplexes are these by definition, and
`implicit_reducible` so that its vertex type unfolds to that of `T` when implicit arguments are
unified. -/
@[expose, implicit_reducible]
def reorder (o : LinearOrder T.triangulation.ι) : t₀.StratifiedPLTriangulation stratum where
  triangulation := T.triangulation.reorder o
  isPLMap_id := (T.triangulation.isPLMap_id_reorder o).comp T.isPLMap_id
  subcomplex := T.subcomplex
  subcomplex_le := T.subcomplex_le
  stratum_le_iff := T.stratum_le_iff

variable (T) (o : LinearOrder T.triangulation.ι)

/-- The triangulation of `T.reorder o` is that of `T` with its vertices ordered by `o`. -/
@[simp]
theorem reorder_triangulation : (T.reorder o).triangulation = T.triangulation.reorder o :=
  (rfl)

/-- The triangulating complex of `T.reorder o` is that of `T`. -/
@[simp]
theorem reorder_triangulation_K : (T.reorder o).triangulation.K = T.triangulation.K :=
  (rfl)

/-- The triangulation homeomorphism of `T.reorder o` is that of `T`. -/
@[simp]
theorem reorder_triangulation_e : (T.reorder o).triangulation.e = T.triangulation.e :=
  (rfl)

/-- The subcomplex of a stratum in `T.reorder o` is its subcomplex in `T`. -/
@[simp]
theorem reorder_subcomplex (s : I) : (T.reorder o).subcomplex s = T.subcomplex s :=
  (rfl)

/-- The stratum of a vertex in `T.reorder o` is its stratum in `T`. -/
@[simp]
theorem vertexStratum_reorder (v : T.triangulation.ι) :
    (T.reorder o).vertexStratum v = T.vertexStratum v :=
  -- Both sides are the stratum of the same point: `T.reorder o` has the complex and the
  -- triangulation homeomorphism of `T` by definition, and `vertexStratum` depends on the vertex
  -- type, so `reorder_K` cannot be rewritten in it.
  (rfl)

/-- `T.reorder o` is chain-stratified exactly when `T` is: the faces, the strata of the vertices
and the subcomplexes are those of `T`. -/
@[simp]
theorem isChainStratified_reorder_iff : (T.reorder o).IsChainStratified ↔ T.IsChainStratified := by
  rw [isChainStratified_iff_exists_mem_subcomplex, isChainStratified_iff_exists_mem_subcomplex]
  -- The two conditions are compared face by face: the faces of `T.reorder o` are those of `T`
  -- (`reorder_triangulation_K`).
  refine forall_congr' fun σ => ?_
  rw [reorder_triangulation_K]
  refine imp_congr_right fun _ => exists_congr fun w => and_congr_right fun _ => ?_
  rw [vertexStratum_reorder, reorder_subcomplex]

/-! ### Chain-stratification along an equivalence of vertices -/

/-- **Chain-stratification passes back along an equivalence of vertices.** Let `T` and `T'` be
stratified PL triangulations whose strata are indexed by the same preorder, and `g` an
equivalence of their vertices that carries the faces of the triangulating complex of `T` onto
those of `T'` and the subcomplex of each stratum in `T` onto that in `T'`. If `T'` is
chain-stratified, so is `T`. -/
theorem IsChainStratified.of_vertexEquiv {N : Type*} [TopologicalSpace N]
    {t₁ : OrderedTriangulation N} {stratum' : N → I} {T : t₀.StratifiedPLTriangulation stratum}
    {T' : t₁.StratifiedPLTriangulation stratum'} (hT' : T'.IsChainStratified)
    (g : T.triangulation.ι ≃ T'.triangulation.ι)
    (hK : T.triangulation.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      T'.triangulation.K.toPreAbstractSimplicialComplex)
    (hS : ∀ s, (T.subcomplex s).map g.toEmbedding = T'.subcomplex s) :
    T.IsChainStratified := by
  classical
  rw [isChainStratified_iff_exists_mem_subcomplex] at hT' ⊢
  intro σ hσ
  obtain ⟨w, hw, hmem⟩ :=
    hT' (σ.map g.toEmbedding) ((PreAbstractSimplicialComplex.map_mem_iff_of_map_eq hK).mpr hσ)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
  refine ⟨v, hv, ?_⟩
  have hvs : T'.vertexStratum (g.toEmbedding v) ≤ T.vertexStratum v := by
    rw [T'.vertexStratum_le_iff, ← Finset.map_singleton,
      PreAbstractSimplicialComplex.map_mem_iff_of_map_eq (hS _)]
    exact T.vertexStratum_le_iff.mp le_rfl
  exact T.subcomplex_mono hvs
    ((PreAbstractSimplicialComplex.map_mem_iff_of_map_eq (hS _)).mp hmem)

end StratifiedPLTriangulation

/-! ### Transport along piecewise-linear homeomorphisms -/

namespace StratifiedPLTriangulation

variable {N P : Type u} [TopologicalSpace N] [TopologicalSpace P] {J : Type*} {K : Type*}
  [Preorder J] [Preorder K] {t₀ : OrderedTriangulation M} {t₁ : OrderedTriangulation N}
  {t₂ : OrderedTriangulation P} {stratum : M → I} {stratum' : N → J} {stratum'' : P → K}

/-- The **transport of a stratified PL triangulation** `T` along a piecewise-linear homeomorphism
`φ` and an order isomorphism `e` of the strata that `φ` respects: the triangulation of `T` pushed
forward along `φ`, with the subcomplex of `T` at `e.symm t` as the subcomplex of `t`. The body is
exposed so that its triangulation and subcomplexes are these by definition. -/
@[expose]
def map (T : t₀.StratifiedPLTriangulation stratum) (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) : t₁.StratifiedPLTriangulation stratum' where
  triangulation := T.triangulation.map φ.toHomeomorph
  isPLMap_id := by
    rw [isPLMap_map_right_iff, Function.comp_id, PLHomeomorph.coe_toHomeomorph_symm]
    exact T.isPLMap_id.comp φ.symm.isPLMap
  subcomplex t := T.subcomplex (e.symm t)
  subcomplex_le _ := T.subcomplex_le _
  stratum_le_iff y t := by
    have := T.stratum_le_iff (φ.symm y) (e.symm t)
    rw [OrderIso.le_symm_apply, ← h, PLHomeomorph.apply_symm_apply] at this
    rw [map_e, Homeomorph.symm_trans_apply, PLHomeomorph.coe_toHomeomorph_symm]
    -- The complex of the push-forward is that of `T` by the definition of
    -- `OrderedTriangulation.map`, which states it in no lemma.
    exact this

variable (T : t₀.StratifiedPLTriangulation stratum)

/-- The triangulation of the transport of `T` along `φ` is that of `T`, pushed forward along
`φ`. -/
@[simp]
theorem map_triangulation (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) :
    (T.map φ e h).triangulation = T.triangulation.map φ.toHomeomorph :=
  (rfl)

/-- The inverse of the triangulation homeomorphism of the transport of `T` along `φ` and `e` sends
a point `y` to the coordinates in `T` of `φ.symm y`. -/
theorem map_triangulation_e_symm_apply (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (y : N) :
    (T.map φ e h).triangulation.e.symm y = T.triangulation.e.symm (φ.symm y) := by
  rw [← PLHomeomorph.coe_toHomeomorph_symm]
  -- The triangulation of `T.map φ e h` is `T.triangulation.map φ.toHomeomorph` by definition,
  -- and the inverse of its homeomorphism is `φ.toHomeomorph.symm` followed by that of `T`.
  exact (rfl)

/-- The subcomplex of `t` in the transport of `T` along `φ` and `e` is the subcomplex of
`e.symm t` in `T`. -/
theorem map_subcomplex (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (t : J) :
    (T.map φ e h).subcomplex t = T.subcomplex (e.symm t) :=
  (rfl)

/-- A simplex lies in the subcomplex of `t` in the transport of `T` along `φ` and `e` exactly
when it lies in the subcomplex of `e.symm t` in `T`. -/
@[simp]
theorem mem_map_subcomplex_iff (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (t : J) (σ : Finset (T.map φ e h).triangulation.ι) :
    σ ∈ (T.map φ e h).subcomplex t ↔ σ ∈ T.subcomplex (e.symm t) :=
  Iff.rfl

/-- A simplex over the vertices of `T` lies in the subcomplex of `t` in the transport of `T` along
`φ` and `e` exactly when it lies in the subcomplex of `e.symm t` in `T`: this is
`mem_map_subcomplex_iff` for a simplex typed over the vertex type of `T` rather than over that of
its transport. -/
@[simp]
theorem mem_map_subcomplex_iff' (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (t : J) (σ : Finset T.triangulation.ι) :
    σ ∈ (T.map φ e h).subcomplex t ↔ σ ∈ T.subcomplex (e.symm t) :=
  Iff.rfl

/-- Transport along the identity is the identity. -/
@[simp]
theorem map_refl (h : ∀ x, stratum (PLHomeomorph.refl t₀ x) = OrderIso.refl I (stratum x)) :
    T.map (PLHomeomorph.refl t₀) (OrderIso.refl I) h = T :=
  ext <| by rw [map_triangulation, PLHomeomorph.refl_toHomeomorph, OrderedTriangulation.map_refl]

/-- Transport along `φ` and `e`, then along `ψ` and `e'`, is transport along `φ.trans ψ` and
`e.trans e'`. -/
@[simp]
theorem map_map (φ : PLHomeomorph t₀ t₁) (e : I ≃o J) (h : ∀ x, stratum' (φ x) = e (stratum x))
    (ψ : PLHomeomorph t₁ t₂) (e' : J ≃o K) (h' : ∀ y, stratum'' (ψ y) = e' (stratum' y)) :
    (T.map φ e h).map ψ e' h' = T.map (φ.trans ψ) (e.trans e') (fun x => by
      rw [PLHomeomorph.trans_apply, h', h, OrderIso.trans_apply]) :=
  ext <| by
    rw [map_triangulation, map_triangulation, map_triangulation, PLHomeomorph.trans_toHomeomorph,
      OrderedTriangulation.map_map]

/-- Transport along `φ` and `e`, then along their inverses, is the identity. -/
theorem map_symm_map (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) :
    (T.map φ e h).map φ.symm e.symm (PLHomeomorph.stratum_symm_apply h) = T :=
  ext <| by
    rw [map_triangulation, map_triangulation, OrderedTriangulation.map_map,
      PLHomeomorph.symm_toHomeomorph, Homeomorph.self_trans_symm, OrderedTriangulation.map_refl]

/-- Transport along the inverses of `φ` and `e`, then along `φ` and `e`, is the identity. -/
theorem map_map_symm (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (T : t₁.StratifiedPLTriangulation stratum') :
    (T.map φ.symm e.symm (PLHomeomorph.stratum_symm_apply h)).map φ e h = T :=
  ext <| by
    rw [map_triangulation, map_triangulation, OrderedTriangulation.map_map,
      PLHomeomorph.symm_toHomeomorph, Homeomorph.symm_trans_self, OrderedTriangulation.map_refl]

/-- The **bijection of stratified PL triangulations** that a piecewise-linear homeomorphism `φ`
and an order isomorphism `e` of the strata that it respects give: the transport along `φ` and
`e`, with the transport along their inverses as inverse. -/
def mapEquiv (φ : PLHomeomorph t₀ t₁) (e : I ≃o J) (h : ∀ x, stratum' (φ x) = e (stratum x)) :
    t₀.StratifiedPLTriangulation stratum ≃ t₁.StratifiedPLTriangulation stratum' where
  toFun T := T.map φ e h
  invFun T := T.map φ.symm e.symm (PLHomeomorph.stratum_symm_apply h)
  left_inv T := T.map_symm_map φ e h
  right_inv T := map_map_symm φ e h T

@[simp]
theorem mapEquiv_apply (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) : mapEquiv φ e h T = T.map φ e h :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (T : t₁.StratifiedPLTriangulation stratum') :
    (mapEquiv φ e h).symm T = T.map φ.symm e.symm (PLHomeomorph.stratum_symm_apply h) :=
  (rfl)

/-! ### Transport along a monotone map of the strata -/

/-- The **transport of a stratified PL triangulation** `T` along a piecewise-linear homeomorphism
`φ` and a monotone map `e` of the strata that `φ` respects: the triangulation of `T` pushed forward
along `φ`, with the supremum of the subcomplexes of `T` at the `i` with `e i ≤ u` as the subcomplex
of `u`. A point `y` has `stratum' y ≤ u` exactly when `stratum (φ.symm y) ≤ i` for some such `i`,
namely `i = stratum (φ.symm y)`. For an order isomorphism `e` this is `map`
(`mapOrderHom_toOrderHom`). The body is exposed so that its triangulation and subcomplexes are
these by definition. -/
@[expose]
def mapOrderHom (T : t₀.StratifiedPLTriangulation stratum) (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) : t₁.StratifiedPLTriangulation stratum' where
  triangulation := T.triangulation.map φ.toHomeomorph
  isPLMap_id := by
    rw [isPLMap_map_right_iff, Function.comp_id, PLHomeomorph.coe_toHomeomorph_symm]
    exact T.isPLMap_id.comp φ.symm.isPLMap
  subcomplex u := ⨆ (i) (_ : e i ≤ u), T.subcomplex i
  subcomplex_le _ := iSup₂_le fun i _ => T.subcomplex_le i
  stratum_le_iff y u := by
    rw [map_e, Homeomorph.symm_trans_apply, PLHomeomorph.coe_toHomeomorph_symm,
      AbstractSimplicialComplex.mem_realizationPolyhedron, ← PLHomeomorph.apply_symm_apply φ y, h,
      PLHomeomorph.apply_symm_apply]
    exact T.triangulation.stratum_mem_iff_support_mem_iSup_of_stratum_le_iff T.stratum_le_iff
      ⟨e ⁻¹' Set.Iic u, fun _ _ hab hb => (e.monotone hab).trans hb⟩ (φ.symm y)

/-- The triangulation of the transport of `T` along `φ` and a monotone map `e` is that of `T`,
pushed forward along `φ`. -/
@[simp]
theorem mapOrderHom_triangulation (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) :
    (T.mapOrderHom φ e h).triangulation = T.triangulation.map φ.toHomeomorph :=
  (rfl)

/-- The subcomplex of `u` in the transport of `T` along `φ` and a monotone map `e` is the
supremum of the subcomplexes of `T` at the `i` with `e i ≤ u`. -/
theorem mapOrderHom_subcomplex (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (u : J) :
    (T.mapOrderHom φ e h).subcomplex u = ⨆ (i) (_ : e i ≤ u), T.subcomplex i :=
  (rfl)

/-- A simplex lies in the subcomplex of `u` in the transport of `T` along `φ` and a monotone map
`e` exactly when it lies in the subcomplex of `T` at some `i` with `e i ≤ u`. -/
@[simp]
theorem mem_mapOrderHom_subcomplex_iff (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (u : J)
    (σ : Finset (T.mapOrderHom φ e h).triangulation.ι) :
    σ ∈ (T.mapOrderHom φ e h).subcomplex u ↔ ∃ i, e i ≤ u ∧ σ ∈ T.subcomplex i :=
  PreAbstractSimplicialComplex.mem_iSup₂.trans <| exists_congr fun _ => exists_prop

/-- A simplex over the vertices of `T` lies in the subcomplex of `u` in the transport of `T` along
`φ` and a monotone map `e` exactly when it lies in the subcomplex of `T` at some `i` with
`e i ≤ u`: this is `mem_mapOrderHom_subcomplex_iff` for a simplex typed over the vertex type of
`T` rather than over that of its transport. -/
@[simp]
theorem mem_mapOrderHom_subcomplex_iff' (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (u : J) (σ : Finset T.triangulation.ι) :
    σ ∈ (T.mapOrderHom φ e h).subcomplex u ↔ ∃ i, e i ≤ u ∧ σ ∈ T.subcomplex i :=
  T.mem_mapOrderHom_subcomplex_iff φ e h u σ

/-- The subcomplex of `e i` in the transport of `T` along `φ` and a monotone map `e` contains the
subcomplex of `i` in `T`. -/
theorem subcomplex_le_mapOrderHom_subcomplex (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (i : I) :
    T.subcomplex i ≤ (T.mapOrderHom φ e h).subcomplex (e i) :=
  fun σ hσ => (T.mem_mapOrderHom_subcomplex_iff' φ e h (e i) σ).mpr ⟨i, le_rfl, hσ⟩

/-- At a `u` above the image `e ⊤` of the greatest stratum, the subcomplex of `u` in the
transport of `T` along `φ` and a monotone map `e` is the whole triangulating complex. -/
theorem mapOrderHom_subcomplex_of_le [OrderTop I] (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) {u : J} (hu : e ⊤ ≤ u) :
    (T.mapOrderHom φ e h).subcomplex u =
      (T.mapOrderHom φ e h).triangulation.K.toPreAbstractSimplicialComplex :=
  le_antisymm (subcomplex_le _ u) (T.subcomplex_top.symm.le.trans
    ((T.subcomplex_le_mapOrderHom_subcomplex φ e h ⊤).trans (subcomplex_mono _ hu)))

/-- Transport along `φ` and an order isomorphism `e`, read as a monotone map, is the transport
`map` along `φ` and `e`. -/
@[simp]
theorem mapOrderHom_toOrderHom (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) :
    T.mapOrderHom φ e.toOrderHom h = T.map φ e h :=
  ext (rfl)

/-- Transport along the identity and the identity map of the strata is the identity. -/
@[simp]
theorem mapOrderHom_id (h : ∀ x, stratum (PLHomeomorph.refl t₀ x) = OrderHom.id (stratum x)) :
    T.mapOrderHom (PLHomeomorph.refl t₀) OrderHom.id h = T :=
  ext <| by
    rw [mapOrderHom_triangulation, PLHomeomorph.refl_toHomeomorph, OrderedTriangulation.map_refl]

/-- Transport along `φ` and a monotone map `e`, then along `ψ` and a monotone map `e'`, is
transport along `φ.trans ψ` and `e'.comp e`. -/
@[simp]
theorem mapOrderHom_mapOrderHom (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (ψ : PLHomeomorph t₁ t₂) (e' : J →o K)
    (h' : ∀ y, stratum'' (ψ y) = e' (stratum' y)) :
    (T.mapOrderHom φ e h).mapOrderHom ψ e' h' = T.mapOrderHom (φ.trans ψ) (e'.comp e) (fun x => by
      rw [PLHomeomorph.trans_apply, h', h, OrderHom.comp_coe, Function.comp_apply]) :=
  ext <| by
    rw [mapOrderHom_triangulation, mapOrderHom_triangulation, mapOrderHom_triangulation,
      PLHomeomorph.trans_toHomeomorph, OrderedTriangulation.map_map]

/-- The stratum of a vertex in the transport of `T` along `φ` and a monotone map `e` is the image
under `e` of its stratum in `T`. -/
@[simp]
theorem vertexStratum_mapOrderHom (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (v : T.triangulation.ι) :
    (T.mapOrderHom φ e h).vertexStratum v = e (T.vertexStratum v) := by
  -- The triangulation of the transport has the complex of `T` and the homeomorphism of `T`
  -- followed by `φ`, by the definitions of `mapOrderHom` and `OrderedTriangulation.map`, so the
  -- left side is the stratum of the image under `φ` of the point of `v` in `T`.
  exact h (T.triangulation.e (AbstractSimplicialComplex.vertex T.triangulation.K v))

/-- Transport along a piecewise-linear homeomorphism `φ` and a monotone map `e` of the strata
keeps stratified PL triangulations chain-stratified. -/
theorem IsChainStratified.mapOrderHom {T : t₀.StratifiedPLTriangulation stratum}
    (hT : T.IsChainStratified) (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) : (T.mapOrderHom φ e h).IsChainStratified := by
  rw [isChainStratified_iff_exists_mem_subcomplex] at hT ⊢
  -- The vertex type and the complex of the transport are those of `T` by definition.
  intro (σ : Finset T.triangulation.ι) hσ
  obtain ⟨w, hw, hσw⟩ := hT σ hσ
  refine ⟨w, hw, ?_⟩
  rw [vertexStratum_mapOrderHom]
  exact T.subcomplex_le_mapOrderHom_subcomplex φ e h _ hσw

/-- If a monotone map `e` of the strata reflects the order, as an order embedding does, the
transport of `T` along a piecewise-linear homeomorphism `φ` and `e` is chain-stratified exactly
when `T` is. -/
theorem isChainStratified_mapOrderHom_iff (φ : PLHomeomorph t₀ t₁) (e : I →o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (he : ∀ ⦃i j⦄, e i ≤ e j → i ≤ j) :
    (T.mapOrderHom φ e h).IsChainStratified ↔ T.IsChainStratified := by
  refine ⟨fun hT => ?_, fun hT => hT.mapOrderHom φ e h⟩
  rw [isChainStratified_iff_exists_mem_subcomplex] at hT ⊢
  intro σ hσ
  -- The vertex type and the complex of the transport are those of `T` by definition.
  obtain ⟨w, hw, hσw⟩ := hT σ hσ
  obtain ⟨i, hi, hσi⟩ := (T.mem_mapOrderHom_subcomplex_iff' φ e h _ σ).mp hσw
  exact ⟨w, hw, T.subcomplex_mono (he (hi.trans_eq (T.vertexStratum_mapOrderHom φ e h w))) hσi⟩

/-! ### Transport of chain-stratified triangulations along an order isomorphism -/

/-- The stratum of a vertex in the transport of `T` along `φ` and `e` is the image under `e` of
its stratum in `T`. -/
@[simp]
theorem vertexStratum_map (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (v : T.triangulation.ι) :
    (T.map φ e h).vertexStratum v = e (T.vertexStratum v) :=
  T.vertexStratum_mapOrderHom φ e.toOrderHom h v

/-- Transport along a piecewise-linear homeomorphism `φ` and an order isomorphism `e` of the
strata keeps stratified PL triangulations chain-stratified. The transports of PL triangulations of
a cell and of its boundary along an isomorphism of cells are such transports. -/
theorem IsChainStratified.map {T : t₀.StratifiedPLTriangulation stratum} (hT : T.IsChainStratified)
    (φ : PLHomeomorph t₀ t₁) (e : I ≃o J) (h : ∀ x, stratum' (φ x) = e (stratum x)) :
    (T.map φ e h).IsChainStratified := by
  have := hT.mapOrderHom φ e.toOrderHom h
  rwa [mapOrderHom_toOrderHom] at this

/-- The transport of `T` along a piecewise-linear homeomorphism and an order isomorphism of the
strata is chain-stratified exactly when `T` is. -/
@[simp]
theorem isChainStratified_map_iff (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) :
    (T.map φ e h).IsChainStratified ↔ T.IsChainStratified := by
  have := T.isChainStratified_mapOrderHom_iff φ e.toOrderHom h fun _ _ => e.le_iff_le.mp
  rwa [mapOrderHom_toOrderHom] at this

end StratifiedPLTriangulation

end OrderedTriangulation

end SymplecticGeometry

end
