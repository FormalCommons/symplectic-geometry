/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Glue
public import SymplecticGeometry.Topology.PL.Triangulation.Restrict.Basic
public import SymplecticGeometry.Order.Extension.Common
public import SymplecticGeometry.Topology.PL.Triangulation.Stratified
import SymplecticGeometry.Topology.Homeomorph.Subtype.Basic
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings

/-!
# Gluing two ordered triangulations along a common subcomplex

Let `M` be the union of two closed sets `A` and `B`, triangulated by ordered triangulations `s`
of `A` and `t` of `B`. Suppose that a subcomplex `P ≤ s.K` triangulates `A ∩ B`: the points of
`A` that lie in `B` are those on the polyhedron of `P`. Suppose that a subcomplex `Q ≤ t.K`
receives it: an order isomorphism `φ` from the vertices of `P` to those of `Q` carries the faces
of `P` to faces of `Q`, and a point on the polyhedron of `P` has the same barycentric coordinates
in `s` and in `t` up to `φ`. Nothing asks that `Q` triangulate `A ∩ B` too: its polyhedron may be
larger, as when `A` is an arc of two edges, `B` an arc of one edge with the same endpoints, `P`
the two endpoints and `Q` all of `t.K`. Suppose also that `P` is full in `s.K`: a face of `s.K`
whose vertices are vertices of `P` is a face of `P`. These data form a
`SymplecticGeometry.OrderedTriangulation.GlueData A B`.

From them we build an ordered triangulation `GlueData.triangulation` of `M`:

* its complex is the abstract complex `AbstractSimplicialComplex.glue s.K t.K φ` glued from `s.K`
  and `t.K` along `φ`, on the vertex type `GlueVertex s.ι Q`, so that each face is the image of a
  face of `s.K` or of `t.K` (`GlueData.mem_triangulation_K_iff`);
* its vertices are ordered by a common linear extension of the orders of `s` and `t`
  (`exists_linearOrder_strictMono_of_le_iff_le`), which exists because `φ` preserves the order;
* its homeomorphism is `s.e` on the piece of `s.K` and `t.e` on that of `t.K`. The realization of
  the glued complex and `M` are both covered by two closed embeddings of `|s.K|` and `|t.K|`
  that identify the same pairs of points, so Tau Ceti's `Homeomorph.ofIsClosedEmbeddings` gives
  the homeomorphism, and neither a compactness nor a separation argument is needed.

The images `s.K.map inl` and `t.K.map (inr φ)` of the two complexes are subcomplexes of the glued
complex whose polyhedra are carried onto `A` and `B`. Restricted to them, the glued triangulation
is `s` and `t` up to relabelling the vertices: the order isomorphisms `GlueData.leftVertexIso` and
`GlueData.rightVertexIso` induce piecewise-linear homeomorphisms
(`OrderedTriangulation.PLHomeomorph.ofVertexEquiv`) that are the identity of `A` and of `B`.

So a map `f : M → N` is piecewise linear from the glued triangulation to a triangulation `r` of
`N` as soon as its restrictions to `A` and `B` are piecewise linear from `s` and `t`
(`GlueData.isPLMap_of_isPLMap_comp_val`): by `OrderedTriangulation.isPLMap_of_restrict_of_restrict`
it suffices to check this on the two pieces, where `f` is its restriction composed with the
inverse of a relabelling. For `f = id`, the identity of `M` is piecewise linear from the glued
triangulation to any triangulation of `M` in which both pieces sit piecewise linearly
(`GlueData.isPLMap_id_of_isPLMap_val`).

Fullness of `P` cannot be dropped: if `A` and `B` are two arcs meeting in their endpoints, each
triangulated by one edge, and `P`, `Q` are the two endpoints, then both edges have the same two
glued vertices and the glued complex is a single edge, not a circle.

Stratifications glue too. Let `stratum : M → I` map to a preorder, and let families `L` and `R`
of subcomplexes of `s.K` and `t.K` triangulate the closed strata of `stratum` restricted to `A`
and to `B`, as the subcomplexes of a stratified PL triangulation do. Then the subcomplexes
`(L u).map inl ⊔ (R u).map (inr φ)` triangulate the closed strata of `stratum` in the glued
triangulation (`GlueData.stratum_le_iff_map_inl_sup_map_inr`), since the polyhedron of a
supremum is the union of the polyhedra, and the polyhedra of the two images are those of `L u`
in `A` and of `R u` in `B`. This makes the glued triangulation a stratified PL triangulation
(`GlueData.stratifiedPLTriangulation`) relative to any triangulation of `M` in which both pieces
sit piecewise linearly. Its vertices `inl v` and `inr φ w` are the points that `v` and `w` give
in `A` and `B`, so they keep their strata; and since each face of the glued complex comes from a
face of `s.K` or of `t.K`, the glued stratified triangulation is chain-stratified when both
families are (`GlueData.isChainStratified_stratifiedPLTriangulation`). The families are taken
as data, rather than stratified PL triangulations whose triangulations are `s` and `t`, so that
no equality of triangulations has to be transported.

## Main definitions

* `SymplecticGeometry.OrderedTriangulation.GlueData`: two ordered triangulations of closed pieces
  that agree on a common full subcomplex.
* `SymplecticGeometry.OrderedTriangulation.GlueData.triangulation`: the glued ordered
  triangulation.
* `SymplecticGeometry.OrderedTriangulation.GlueData.leftSubcomplex`,
  `SymplecticGeometry.OrderedTriangulation.GlueData.rightSubcomplex`: the subcomplexes of the two
  pieces, with the restrictions `GlueData.restrictLeft` and `GlueData.restrictRight` to them.
* `SymplecticGeometry.OrderedTriangulation.GlueData.restrictLeftPLHomeomorph`,
  `SymplecticGeometry.OrderedTriangulation.GlueData.restrictRightPLHomeomorph`: the
  piecewise-linear homeomorphisms from `s` and `t` to these restrictions given by relabelling the
  vertices.
* `SymplecticGeometry.OrderedTriangulation.GlueData.stratifiedPLTriangulation`: the glued
  triangulation as a stratified PL triangulation, from families of subcomplexes of the two pieces
  that triangulate the closed strata.

## Main results

* `SymplecticGeometry.OrderedTriangulation.GlueData.mem_triangulation_K_iff`: every face of the
  glued complex is the image of a face of `s.K` or of `t.K`.
* `SymplecticGeometry.OrderedTriangulation.GlueData.triangulation_e_realizationGlueInl`,
  `SymplecticGeometry.OrderedTriangulation.GlueData.triangulation_e_realizationGlueInr`: the
  glued homeomorphism is `s.e` and `t.e` on the two pieces;
  `SymplecticGeometry.OrderedTriangulation.GlueData.triangulation_e_of_val_eq_mapDomain_inl` and
  `SymplecticGeometry.OrderedTriangulation.GlueData.triangulation_e_of_val_eq_mapDomain_inr` say
  the same of a point of the glued realization given by its barycentric coordinates.
* `SymplecticGeometry.OrderedTriangulation.GlueData.image_e_realizationPolyhedron_map_inl`: a
  subcomplex of `s.K`, carried into the glued complex, has the polyhedron that it has in `s`.
* `SymplecticGeometry.OrderedTriangulation.GlueData.image_e_realizationPolyhedron_map_inr`: the
  same for a subcomplex of `t.K`.
* `SymplecticGeometry.OrderedTriangulation.GlueData.triangulation_e_vertex_inl`,
  `SymplecticGeometry.OrderedTriangulation.GlueData.triangulation_e_vertex_inr`: the vertices of
  the glued triangulation give the points that they give in `s` and in `t`;
  `triangulation_e_vertex_glue_inl` and `triangulation_e_vertex_glue_inr` say the same with the
  vertex taken in the glued complex.
* `SymplecticGeometry.OrderedTriangulation.GlueData.stratum_le_iff_map_inl_sup_map_inr`: the
  images of families of subcomplexes that triangulate the closed strata in `A` and in `B`
  triangulate the closed strata in `M`.
* `SymplecticGeometry.OrderedTriangulation.GlueData.vertexStratum_stratifiedPLTriangulation_inl`,
  `SymplecticGeometry.OrderedTriangulation.GlueData.vertexStratum_stratifiedPLTriangulation_inr`,
  `SymplecticGeometry.OrderedTriangulation.GlueData.isChainStratified_stratifiedPLTriangulation`:
  the strata of the vertices of the glued stratified triangulation, and it is chain-stratified
  when the families on the two pieces are.
* `SymplecticGeometry.OrderedTriangulation.GlueData.coe_restrictLeftPLHomeomorph`,
  `SymplecticGeometry.OrderedTriangulation.GlueData.coe_restrictRightPLHomeomorph`: the
  restrictions to the two pieces are `s` and `t` up to the relabelling of vertices.
* `SymplecticGeometry.OrderedTriangulation.GlueData.isPLMap_of_isPLMap_comp_val`: a map out of
  `M` is piecewise linear from the glued triangulation if its restrictions to `A` and `B` are
  piecewise linear from `s` and `t`.
* `SymplecticGeometry.OrderedTriangulation.GlueData.isPLMap_id_of_isPLMap_val`: the identity of
  `M` is piecewise linear from the glued triangulation to any triangulation of `M` for which the
  inclusions of `A` and `B` are piecewise linear from `s` and `t`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open AbstractSimplicialComplex AbstractSimplicialComplex.GlueVertex PreAbstractSimplicialComplex
  Set Topology

namespace SymplecticGeometry

namespace OrderedTriangulation

universe u

variable {M : Type u} [TopologicalSpace M]

/-- **Data for gluing two ordered triangulations along a common subcomplex.** The space `M` is
the union of closed sets `A` and `B`, triangulated by `s` and `t`. An order isomorphism `φ` from
the vertices of a subcomplex `P ≤ s.K` to those of a subcomplex `Q ≤ t.K` carries faces of `P`
to faces of `Q`; the points of `A` that lie in `B` are the images of the polyhedron of `P`, while
`Q` need only contain the images of the faces of `P`; the
point of `|s.K|` with barycentric coordinates `w` on the vertices of `P` and the point of `|t.K|`
with the coordinates `w` pushed forward along `φ` are the same point of `M`; and `P` is full in
`s.K`. -/
structure GlueData (A B : Set M) where
  isClosed_left : IsClosed A
  isClosed_right : IsClosed B
  union_eq_univ : A ∪ B = univ
  /-- The triangulation of `A`. -/
  s : OrderedTriangulation A
  /-- The triangulation of `B`. -/
  t : OrderedTriangulation B
  /-- The subcomplex of `s.K` along which the triangulations are glued. -/
  P : PreAbstractSimplicialComplex s.ι
  /-- The subcomplex of `t.K` along which the triangulations are glued. -/
  Q : PreAbstractSimplicialComplex t.ι
  P_le : P ≤ s.K.toPreAbstractSimplicialComplex
  Q_le : Q ≤ t.K.toPreAbstractSimplicialComplex
  /-- The identification of the vertices of `P` with those of `Q`. -/
  φ : P.vertices ≃o Q.vertices
  map_φ_le : P.toComplexOnVertices.toPreAbstractSimplicialComplex.map φ.toEquiv ≤
    Q.toComplexOnVertices.toPreAbstractSimplicialComplex
  full : P.IsFull s.K.toPreAbstractSimplicialComplex
  image_e_realizationPolyhedron : s.e '' realizationPolyhedron s.K P = Subtype.val ⁻¹' B
  e_eq_e : ∀ (w : P.vertices →₀ ℝ) (x : Realization s.K) (y : Realization t.K),
    x.val = Finsupp.mapDomain Subtype.val w →
      y.val = Finsupp.mapDomain (fun v ↦ (φ v : t.ι)) w → (s.e x : M) = t.e y

namespace GlueData

variable {A B : Set M} (D : GlueData A B)

/-! ### The vertex order -/

/-- The orders of `s` and `t` agree on the glued vertices that come from both: these are the
vertices of `P` and `Q`, identified by the order isomorphism `φ`. -/
theorem le_iff_le_of_inl_eq_inr {a a' : D.s.ι} {b b' : D.t.ι}
    (h : (inl a : GlueVertex D.s.ι D.Q) = inr D.φ.toEquiv b)
    (h' : (inl a' : GlueVertex D.s.ι D.Q) = inr D.φ.toEquiv b') : a ≤ a' ↔ b ≤ b' := by
  obtain ⟨hb, rfl⟩ := (inl_eq_inr_iff _).mp h
  obtain ⟨hb', rfl⟩ := (inl_eq_inr_iff _).mp h'
  rw [Subtype.coe_le_coe, ← OrderIso.toEquiv_symm, OrderIso.coe_toEquiv, OrderIso.le_iff_le,
    Subtype.mk_le_mk]

/-- There is a linear order on the glued vertices in which the vertices of `s` and of `t` keep
their orders: `φ` preserves the order, so the two orders agree on the vertices that come from
both. -/
theorem exists_linearOrder :
    ∃ o : LinearOrder (GlueVertex D.s.ι D.Q),
      @StrictMono _ _ _ o.toPreorder inl ∧ @StrictMono _ _ _ o.toPreorder (inr D.φ.toEquiv) :=
  exists_linearOrder_strictMono_of_le_iff_le inl_injective (inr_injective D.φ.toEquiv)
    fun _ _ _ _ ↦ D.le_iff_le_of_inl_eq_inr

/-! ### The glued homeomorphism -/

/-- A point of `|s.K|` and a point of `|t.K|` that `s.e` and `t.e` send to the same point of `M`
go to the same point of the realization of the glued complex. -/
theorem realizationGlueInl_eq_realizationGlueInr_of_e_eq {x : Realization D.s.K}
    {y : Realization D.t.K} (h : (D.s.e x : M) = D.t.e y) :
    (realizationGlueInl D.s.K D.t.K D.φ.toEquiv x : Realization (glue D.s.K D.t.K D.φ.toEquiv)) =
      realizationGlueInr D.s.K D.t.K D.φ.toEquiv y := by
  -- The point `x` lies on the polyhedron of `P`, since `s.e x` lies in `B`.
  have hx : x ∈ realizationPolyhedron D.s.K D.P := by
    have : D.s.e x ∈ D.s.e '' realizationPolyhedron D.s.K D.P := by
      rw [D.image_e_realizationPolyhedron, mem_preimage, h]
      exact (D.t.e y).property
    exact D.s.e.injective.mem_set_image.mp this
  have hz : (realizationGlueInl D.s.K D.t.K D.φ.toEquiv x :
      Realization (glue D.s.K D.t.K D.φ.toEquiv)) ∈
        realizationPolyhedron (glue D.s.K D.t.K D.φ.toEquiv) (D.P.map inl) := by
    rw [mem_realizationPolyhedron] at hx ⊢
    rw [coe_realizationGlueInl_apply_val, Finsupp.mapDomain_support_of_injective inl_injective]
    exact mem_map_iff.mpr ⟨_, hx, rfl⟩
  obtain ⟨w, x', y', hx', hy', hxz, hyz⟩ :=
    exists_realizationGlueInl_eq_and_realizationGlueInr_eq D.P_le D.Q_le D.map_φ_le hz
  obtain rfl := (isClosedEmbedding_realizationGlueInl _ _ _).injective hxz
  obtain rfl : y' = y := D.t.e.injective (Subtype.ext ((D.e_eq_e w _ y' hx' hy').symm.trans h))
  exact hyz.symm

/-- A point of `|s.K|` and a point of `|t.K|` go to the same point of the realization of the
glued complex exactly when `s.e` and `t.e` send them to the same point of `M`. -/
theorem realizationGlueInl_eq_realizationGlueInr_iff (x : Realization D.s.K)
    (y : Realization D.t.K) :
    (realizationGlueInl D.s.K D.t.K D.φ.toEquiv x : Realization (glue D.s.K D.t.K D.φ.toEquiv)) =
        realizationGlueInr D.s.K D.t.K D.φ.toEquiv y ↔ (D.s.e x : M) = D.t.e y :=
  ⟨fun h ↦ apply_eq_apply_of_realizationGlueInl_eq_realizationGlueInr D.P_le D.Q_le D.map_φ_le
      D.full
      ⟨fun x ↦ (D.s.e x : M),
        (D.s.e.isClosedEmbedding_coe_subtype D.isClosed_left).continuous⟩
      ⟨fun y ↦ (D.t.e y : M),
        (D.t.e.isClosedEmbedding_coe_subtype D.isClosed_right).continuous⟩
      D.e_eq_e h,
    D.realizationGlueInl_eq_realizationGlueInr_of_e_eq⟩

/-- The homeomorphism from the realization of the glued complex onto `M` that is `s.e` on the
piece of `s.K` and `t.e` on the piece of `t.K`. -/
def realizationHomeomorph : Realization (glue D.s.K D.t.K D.φ.toEquiv) ≃ₜ M :=
  Homeomorph.ofIsClosedEmbeddings (isClosedEmbedding_realizationGlueInl _ _ _)
    (isClosedEmbedding_realizationGlueInr _ _ _)
    (range_realizationGlueInl_union_range_realizationGlueInr _ _ _)
    (D.s.e.isClosedEmbedding_coe_subtype D.isClosed_left)
    (D.t.e.isClosedEmbedding_coe_subtype D.isClosed_right)
    (by rw [D.s.e.range_coe_subtype, D.t.e.range_coe_subtype, D.union_eq_univ])
    D.realizationGlueInl_eq_realizationGlueInr_iff

/-- The glued homeomorphism is `s.e` on the piece of `s.K`. -/
@[simp]
theorem realizationHomeomorph_realizationGlueInl (x : Realization D.s.K) :
    D.realizationHomeomorph (realizationGlueInl D.s.K D.t.K D.φ.toEquiv x) = (D.s.e x : M) :=
  Homeomorph.ofIsClosedEmbeddings_apply_left _ _ _ _ _ _ _ x

/-- The glued homeomorphism is `t.e` on the piece of `t.K`. -/
@[simp]
theorem realizationHomeomorph_realizationGlueInr (y : Realization D.t.K) :
    D.realizationHomeomorph (realizationGlueInr D.s.K D.t.K D.φ.toEquiv y) = (D.t.e y : M) :=
  Homeomorph.ofIsClosedEmbeddings_apply_right _ _ _ _ _ _ _ y

/-! ### The glued triangulation -/

/-- The **ordered triangulation of `M` glued from `s` and `t`**: its complex is the abstract
complex glued from `s.K` and `t.K` along `φ`, its vertices are ordered by a common linear
extension of the orders of `s` and `t`, and its homeomorphism is `s.e` on the piece of `s.K` and
`t.e` on the piece of `t.K`. The body is exposed so that the vertex type and the complex are
these by definition, and it is `implicit_reducible` so that its vertex type unfolds to
`GlueVertex s.ι Q` when implicit arguments are unified. The vertex order keeps the decidable
equality of that sum type, so that images of faces taken in the glued complex and in the
triangulation agree by definition. -/
@[expose, implicit_reducible]
def triangulation : OrderedTriangulation M where
  ι := GlueVertex D.s.ι D.Q
  linearOrder :=
    let o := D.exists_linearOrder.choose
    { o with
      toDecidableEq := inferInstanceAs (DecidableEq (GlueVertex D.s.ι D.Q))
      compare_eq_compareOfLessAndEq := fun a b ↦ by
        convert o.compare_eq_compareOfLessAndEq a b }
  K := glue D.s.K D.t.K D.φ.toEquiv
  e := D.realizationHomeomorph

/-- The vertices of `s` enter the glued triangulation in their order. -/
theorem strictMono_inl :
    StrictMono (β := D.triangulation.ι) (inl : D.s.ι → GlueVertex D.s.ι D.Q) :=
  D.exists_linearOrder.choose_spec.1

/-- The vertices of `t` enter the glued triangulation in their order. -/
theorem strictMono_inr : StrictMono (β := D.triangulation.ι) (inr D.φ.toEquiv) :=
  D.exists_linearOrder.choose_spec.2

/-- The faces of the glued triangulation are the images of the faces of `s.K` under `inl` and of
the faces of `t.K` under `inr φ`. -/
theorem mem_triangulation_K_iff {σ : Finset (GlueVertex D.s.ι D.Q)} :
    σ ∈ D.triangulation.K ↔
      (∃ τ ∈ D.s.K, τ.image inl = σ) ∨
        ∃ τ ∈ D.t.K, τ.image (inr D.φ.toEquiv) = σ :=
  mem_glue_iff _ _ _

/-- The complex of the glued triangulation is the abstract complex glued from `s.K` and `t.K`
along `φ`. -/
theorem triangulation_K : D.triangulation.K = glue D.s.K D.t.K D.φ.toEquiv :=
  (rfl)

/-- The homeomorphism of the glued triangulation is that of the realization of the glued
complex onto `M`. -/
theorem triangulation_e : D.triangulation.e = D.realizationHomeomorph :=
  (rfl)

/-- The glued triangulation is `s.e` on the piece of `s.K`. -/
@[simp]
theorem triangulation_e_realizationGlueInl (x : Realization D.s.K) :
    D.triangulation.e (realizationGlueInl D.s.K D.t.K D.φ.toEquiv x :
      Realization (glue D.s.K D.t.K D.φ.toEquiv)) = (D.s.e x : M) :=
  D.realizationHomeomorph_realizationGlueInl _

/-- The glued triangulation is `t.e` on the piece of `t.K`. -/
@[simp]
theorem triangulation_e_realizationGlueInr (y : Realization D.t.K) :
    D.triangulation.e (realizationGlueInr D.s.K D.t.K D.φ.toEquiv y :
      Realization (glue D.s.K D.t.K D.φ.toEquiv)) = (D.t.e y : M) :=
  D.realizationHomeomorph_realizationGlueInr _

/-- The vertex `inl v` of the glued triangulation is the point of `A` that the vertex `v` of `s`
gives. -/
@[simp]
theorem triangulation_e_vertex_inl (v : D.s.ι) :
    D.triangulation.e (vertex D.triangulation.K (inl v)) = (D.s.e (vertex D.s.K v) : M) :=
  -- `D.triangulation.K` is `glue D.s.K D.t.K D.φ.toEquiv` by definition (`triangulation_K`).
  (congrArg D.triangulation.e (realizationGlueInl_vertex _ _ _ v)).symm.trans
    (D.triangulation_e_realizationGlueInl _)

/-- The vertex `inr φ w` of the glued triangulation is the point of `B` that the vertex `w` of
`t` gives. -/
@[simp]
theorem triangulation_e_vertex_inr (w : D.t.ι) :
    D.triangulation.e (vertex D.triangulation.K (inr D.φ.toEquiv w)) =
      (D.t.e (vertex D.t.K w) : M) :=
  -- `D.triangulation.K` is `glue D.s.K D.t.K D.φ.toEquiv` by definition (`triangulation_K`).
  (congrArg D.triangulation.e (realizationGlueInr_vertex _ _ _ w)).symm.trans
    (D.triangulation_e_realizationGlueInr _)

/-- `triangulation_e_vertex_inl` with the vertex taken in the glued complex `glue s.K t.K φ`:
the form that `simp` reaches from `realizationGlueInl s.K t.K φ (vertex s.K v)` by
`realizationGlueInl_vertex`. -/
@[simp]
theorem triangulation_e_vertex_glue_inl (v : D.s.ι) :
    D.triangulation.e (vertex (glue D.s.K D.t.K D.φ.toEquiv) (inl v)) =
      (D.s.e (vertex D.s.K v) : M) :=
  D.triangulation_e_vertex_inl v

/-- `triangulation_e_vertex_inr` with the vertex taken in the glued complex `glue s.K t.K φ`:
the form that `simp` reaches from `realizationGlueInr s.K t.K φ (vertex t.K w)` by
`realizationGlueInr_vertex`. -/
@[simp]
theorem triangulation_e_vertex_glue_inr (w : D.t.ι) :
    D.triangulation.e (vertex (glue D.s.K D.t.K D.φ.toEquiv) (inr D.φ.toEquiv w)) =
      (D.t.e (vertex D.t.K w) : M) :=
  D.triangulation_e_vertex_inr w

/- `simp` sends the image of a vertex of `s` or `t` under the glued homeomorphism to the point
that the vertex gives in `s` or `t`, by `realizationGlueInl_vertex` or
`realizationGlueInr_vertex` and the two lemmas above. -/
example (v : D.s.ι) :
    D.triangulation.e (realizationGlueInl D.s.K D.t.K D.φ.toEquiv (vertex D.s.K v) :
      Realization (glue D.s.K D.t.K D.φ.toEquiv)) = (D.s.e (vertex D.s.K v) : M) := by
  simp

example (w : D.t.ι) :
    D.triangulation.e (realizationGlueInr D.s.K D.t.K D.φ.toEquiv (vertex D.t.K w) :
      Realization (glue D.s.K D.t.K D.φ.toEquiv)) = (D.t.e (vertex D.t.K w) : M) := by
  simp

/-- The barycentric coordinates of a point of `A` in the glued triangulation are those in `s`,
pushed forward along `inl`. -/
theorem triangulation_e_symm_coe_left_val (x : A) :
    (D.triangulation.e.symm x).val = Finsupp.mapDomain inl (D.s.e.symm x).val := by
  have : D.triangulation.e.symm x =
      (realizationGlueInl D.s.K D.t.K D.φ.toEquiv (D.s.e.symm x) :
        Realization (glue D.s.K D.t.K D.φ.toEquiv)) :=
    D.triangulation.e.symm_apply_eq.mpr <| by
      rw [triangulation_e_realizationGlueInl, Homeomorph.apply_symm_apply]
  rw [this, coe_realizationGlueInl_apply_val]

/-- The barycentric coordinates of a point of `B` in the glued triangulation are those in `t`,
pushed forward along `inr φ`. -/
theorem triangulation_e_symm_coe_right_val (y : B) :
    (D.triangulation.e.symm y).val = Finsupp.mapDomain (inr D.φ.toEquiv) (D.t.e.symm y).val := by
  have : D.triangulation.e.symm y =
      (realizationGlueInr D.s.K D.t.K D.φ.toEquiv (D.t.e.symm y) :
        Realization (glue D.s.K D.t.K D.φ.toEquiv)) :=
    D.triangulation.e.symm_apply_eq.mpr <| by
      rw [triangulation_e_realizationGlueInr, Homeomorph.apply_symm_apply]
  rw [this, coe_realizationGlueInr_apply_val]

/-- A point of the glued realization whose barycentric coordinates are those of a point `x` of
`|s.K|`, pushed forward along `inl`, is carried by the glued homeomorphism to the point that `s`
gives for `x`. -/
theorem triangulation_e_of_val_eq_mapDomain_inl {x : Realization D.s.K}
    {z : Realization D.triangulation.K} (h : z.val = Finsupp.mapDomain inl x.val) :
    (D.triangulation.e z : M) = D.s.e x := by
  have : z = (realizationGlueInl D.s.K D.t.K D.φ.toEquiv x :
      Realization (glue D.s.K D.t.K D.φ.toEquiv)) :=
    Subtype.ext (h.trans (coe_realizationGlueInl_apply_val _ _ _ x).symm)
  rw [this, triangulation_e_realizationGlueInl]

/-- A point of the glued realization whose barycentric coordinates are those of a point `y` of
`|t.K|`, pushed forward along `inr φ`, is carried by the glued homeomorphism to the point that
`t` gives for `y`. -/
theorem triangulation_e_of_val_eq_mapDomain_inr {y : Realization D.t.K}
    {z : Realization D.triangulation.K} (h : z.val = Finsupp.mapDomain (inr D.φ.toEquiv) y.val) :
    (D.triangulation.e z : M) = D.t.e y := by
  have : z = (realizationGlueInr D.s.K D.t.K D.φ.toEquiv y :
      Realization (glue D.s.K D.t.K D.φ.toEquiv)) :=
    Subtype.ext (h.trans (coe_realizationGlueInr_apply_val _ _ _ y).symm)
  rw [this, triangulation_e_realizationGlueInr]

/-! ### The two pieces -/

/-- The subcomplex of the glued triangulation that comes from `s`: the image of `s.K`. -/
abbrev leftSubcomplex : PreAbstractSimplicialComplex D.triangulation.ι :=
  D.s.K.toPreAbstractSimplicialComplex.map inl

/-- The subcomplex of the glued triangulation that comes from `t`: the image of `t.K`. -/
abbrev rightSubcomplex : PreAbstractSimplicialComplex D.triangulation.ι :=
  D.t.K.toPreAbstractSimplicialComplex.map (inr D.φ.toEquiv)

/-- The piece of `s.K` is a subcomplex of the glued complex. -/
theorem leftSubcomplex_le :
    D.leftSubcomplex ≤ D.triangulation.K.toPreAbstractSimplicialComplex :=
  map_inl_le_glue _ _ _

/-- The piece of `t.K` is a subcomplex of the glued complex. -/
theorem rightSubcomplex_le :
    D.rightSubcomplex ≤ D.triangulation.K.toPreAbstractSimplicialComplex :=
  map_inr_le_glue _ _ _

/-- The homeomorphism of the glued triangulation carries the polyhedron of the piece of `s.K`
onto `A`. -/
theorem eq_image_e_realizationPolyhedron_left :
    A = D.triangulation.e '' realizationPolyhedron D.triangulation.K D.leftSubcomplex := by
  have : realizationPolyhedron D.triangulation.K D.leftSubcomplex =
      range (fun x ↦ (realizationGlueInl D.s.K D.t.K D.φ.toEquiv x :
        Realization (glue D.s.K D.t.K D.φ.toEquiv))) :=
    -- The two polyhedra differ only in the type, `triangulation.ι` or `GlueVertex s.ι Q`, in
    -- which the image complex is stated.
    (range_realizationGlueInl _ _ _).symm
  rw [this]
  ext m
  constructor
  · intro hm
    obtain ⟨x, hx⟩ : m ∈ range (fun x ↦ (D.s.e x : M)) :=
      D.s.e.range_coe_subtype.symm ▸ hm
    exact ⟨_, ⟨x, rfl⟩, (D.triangulation_e_realizationGlueInl x).trans hx⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [D.triangulation_e_realizationGlueInl]
    exact (D.s.e x).property

/-- The homeomorphism of the glued triangulation carries the polyhedron of the piece of `t.K`
onto `B`. -/
theorem eq_image_e_realizationPolyhedron_right :
    B = D.triangulation.e '' realizationPolyhedron D.triangulation.K D.rightSubcomplex := by
  have : realizationPolyhedron D.triangulation.K D.rightSubcomplex =
      range (fun y ↦ (realizationGlueInr D.s.K D.t.K D.φ.toEquiv y :
        Realization (glue D.s.K D.t.K D.φ.toEquiv))) :=
    -- The two polyhedra differ only in the type, `triangulation.ι` or `GlueVertex s.ι Q`, in
    -- which the image complex is stated.
    (range_realizationGlueInr _ _ _).symm
  rw [this]
  ext m
  constructor
  · intro hm
    obtain ⟨y, hy⟩ : m ∈ range (fun y ↦ (D.t.e y : M)) :=
      D.t.e.range_coe_subtype.symm ▸ hm
    exact ⟨_, ⟨y, rfl⟩, (D.triangulation_e_realizationGlueInr y).trans hy⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    rw [D.triangulation_e_realizationGlueInr]
    exact (D.t.e y).property

/-- The restriction of the glued triangulation to the piece of `s.K`, a triangulation of `A`. -/
abbrev restrictLeft : OrderedTriangulation A :=
  D.triangulation.restrict D.leftSubcomplex D.leftSubcomplex_le A
    D.eq_image_e_realizationPolyhedron_left

/-- The restriction of the glued triangulation to the piece of `t.K`, a triangulation of `B`. -/
abbrev restrictRight : OrderedTriangulation B :=
  D.triangulation.restrict D.rightSubcomplex D.rightSubcomplex_le B
    D.eq_image_e_realizationPolyhedron_right

/-- The barycentric coordinates of a point `x` of `A` in the glued triangulation are supported
on the image under `inl` of a face of a precomplex `P'` on the vertices of `s` exactly when its
barycentric coordinates in `s` are supported on a face of `P'`. -/
theorem support_triangulation_e_symm_coe_left_mem_map_inl_iff
    {P' : PreAbstractSimplicialComplex D.s.ι} (x : A) :
    (D.triangulation.e.symm x).val.support ∈ P'.map inl ↔ (D.s.e.symm x).val.support ∈ P' := by
  rw [D.triangulation_e_symm_coe_left_val, Finsupp.mapDomain_support_of_injective inl_injective,
    image_mem_map_iff inl_injective]

/-- The image under `inl` of a subcomplex of `s.K` is a subcomplex of the glued complex. -/
theorem map_inl_le {P' : PreAbstractSimplicialComplex D.s.ι}
    (hP' : P' ≤ D.s.K.toPreAbstractSimplicialComplex) :
    P'.map inl ≤ D.triangulation.K.toPreAbstractSimplicialComplex :=
  (map_mono _ hP').trans D.leftSubcomplex_le

/-- **Subcomplexes of `s` in the glued triangulation.** For a subcomplex `P'` of `s.K`, the
homeomorphism of the glued triangulation carries the polyhedron of the image of `P'` under `inl`
onto the set of points of `A` that `s.e` carries the polyhedron of `P'` onto. -/
theorem image_e_realizationPolyhedron_map_inl {P' : PreAbstractSimplicialComplex D.s.ι}
    (hP' : P' ≤ D.s.K.toPreAbstractSimplicialComplex) :
    D.triangulation.e '' realizationPolyhedron D.triangulation.K (P'.map inl) =
      Subtype.val '' (D.s.e '' realizationPolyhedron D.s.K P') := by
  ext x
  constructor
  · intro hx
    have hxA : x ∈ A := by
      rw [D.eq_image_e_realizationPolyhedron_left]
      exact image_mono (realizationPolyhedron_mono (map_mono _ hP')) hx
    refine ⟨⟨x, hxA⟩, ?_, rfl⟩
    rw [D.s.mem_image_e_realizationPolyhedron,
      ← D.support_triangulation_e_symm_coe_left_mem_map_inl_iff]
    exact D.triangulation.mem_image_e_realizationPolyhedron.mp hx
  · rintro ⟨a, ha, rfl⟩
    rw [D.triangulation.mem_image_e_realizationPolyhedron,
      D.support_triangulation_e_symm_coe_left_mem_map_inl_iff]
    exact D.s.mem_image_e_realizationPolyhedron.mp ha

/-- The barycentric coordinates of a point `y` of `B` in the glued triangulation are supported
on the image under `inr φ` of a face of a precomplex `Q'` on the vertices of `t` exactly when its
barycentric coordinates in `t` are supported on a face of `Q'`. -/
theorem support_triangulation_e_symm_coe_right_mem_map_inr_iff
    {Q' : PreAbstractSimplicialComplex D.t.ι} (y : B) :
    (D.triangulation.e.symm y).val.support ∈ Q'.map (inr D.φ.toEquiv) ↔
      (D.t.e.symm y).val.support ∈ Q' := by
  rw [D.triangulation_e_symm_coe_right_val,
    Finsupp.mapDomain_support_of_injective (inr_injective _), image_mem_map_iff (inr_injective _)]

/-- The image under `inr φ` of a subcomplex of `t.K` is a subcomplex of the glued complex. -/
theorem map_inr_le {Q' : PreAbstractSimplicialComplex D.t.ι}
    (hQ' : Q' ≤ D.t.K.toPreAbstractSimplicialComplex) :
    Q'.map (inr D.φ.toEquiv) ≤ D.triangulation.K.toPreAbstractSimplicialComplex :=
  (map_mono _ hQ').trans D.rightSubcomplex_le

/-- **Subcomplexes of `t` in the glued triangulation.** For a subcomplex `Q'` of `t.K`, the
homeomorphism of the glued triangulation carries the polyhedron of the image of `Q'` under
`inr φ` onto the set of points of `B` that `t.e` carries the polyhedron of `Q'` onto. -/
theorem image_e_realizationPolyhedron_map_inr {Q' : PreAbstractSimplicialComplex D.t.ι}
    (hQ' : Q' ≤ D.t.K.toPreAbstractSimplicialComplex) :
    D.triangulation.e '' realizationPolyhedron D.triangulation.K (Q'.map (inr D.φ.toEquiv)) =
      Subtype.val '' (D.t.e '' realizationPolyhedron D.t.K Q') := by
  ext x
  constructor
  · intro hx
    have hxB : x ∈ B := by
      rw [D.eq_image_e_realizationPolyhedron_right]
      exact image_mono (realizationPolyhedron_mono (map_mono _ hQ')) hx
    refine ⟨⟨x, hxB⟩, ?_, rfl⟩
    rw [D.t.mem_image_e_realizationPolyhedron,
      ← D.support_triangulation_e_symm_coe_right_mem_map_inr_iff]
    exact D.triangulation.mem_image_e_realizationPolyhedron.mp hx
  · rintro ⟨b, hb, rfl⟩
    rw [D.triangulation.mem_image_e_realizationPolyhedron,
      D.support_triangulation_e_symm_coe_right_mem_map_inr_iff]
    exact D.t.mem_image_e_realizationPolyhedron.mp hb

/-- The vertices of `s` as the vertices of the piece of `s.K`, in their order. -/
def leftVertexIso : D.s.ι ≃o D.leftSubcomplex.vertices :=
  D.s.K.orderIsoVerticesMap D.strictMono_inl

/-- The vertices of `t` as the vertices of the piece of `t.K`, in their order. -/
def rightVertexIso : D.t.ι ≃o D.rightSubcomplex.vertices :=
  D.t.K.orderIsoVerticesMap D.strictMono_inr

theorem leftVertexIso_def : D.leftVertexIso = D.s.K.orderIsoVerticesMap D.strictMono_inl :=
  (rfl)

theorem rightVertexIso_def : D.rightVertexIso = D.t.K.orderIsoVerticesMap D.strictMono_inr :=
  (rfl)

@[simp]
theorem coe_leftVertexIso_apply (v : D.s.ι) :
    (D.leftVertexIso v : D.triangulation.ι) = inl v := by
  rw [leftVertexIso_def, coe_orderIsoVerticesMap_apply]

@[simp]
theorem coe_rightVertexIso_apply (v : D.t.ι) :
    (D.rightVertexIso v : D.triangulation.ι) = inr D.φ.toEquiv v := by
  rw [rightVertexIso_def, coe_orderIsoVerticesMap_apply]

/-- The piecewise-linear homeomorphism from `s` to the restriction of the glued triangulation to
the piece of `s.K` given by relabelling the vertices along `leftVertexIso`. It is the identity
of `A` (`coe_restrictLeftPLHomeomorph`). -/
def restrictLeftPLHomeomorph : PLHomeomorph D.s D.restrictLeft :=
  PLHomeomorph.ofVertexEquiv D.leftVertexIso.toEquiv <| by
    rw [Equiv.coe_toEmbedding, leftVertexIso_def]
    -- `convert` matches the `DecidableEq` instances on the vertices: the order's here, the
    -- subtype's in `map_orderIsoVerticesMap`.
    convert D.s.K.map_orderIsoVerticesMap D.strictMono_inl

/-- The piecewise-linear homeomorphism from `t` to the restriction of the glued triangulation to
the piece of `t.K` given by relabelling the vertices along `rightVertexIso`. It is the identity
of `B` (`coe_restrictRightPLHomeomorph`). -/
def restrictRightPLHomeomorph : PLHomeomorph D.t D.restrictRight :=
  PLHomeomorph.ofVertexEquiv D.rightVertexIso.toEquiv <| by
    rw [Equiv.coe_toEmbedding, rightVertexIso_def]
    -- `convert` matches the `DecidableEq` instances on the vertices: the order's here, the
    -- subtype's in `map_orderIsoVerticesMap`.
    convert D.t.K.map_orderIsoVerticesMap D.strictMono_inr

/-- **The glued triangulation restricts to `s`.** Relabelling the vertices of `s` along
`leftVertexIso` gives the restriction of the glued triangulation to the piece of `s.K`: the
induced piecewise-linear homeomorphism is the identity of `A`. -/
@[simp]
theorem coe_restrictLeftPLHomeomorph : ⇑D.restrictLeftPLHomeomorph = id := by
  funext x
  refine D.restrictLeft.e.symm.injective (Subtype.ext ?_)
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  rw [restrictLeftPLHomeomorph, PLHomeomorph.e_symm_ofVertexEquiv_apply_val, id,
    D.triangulation.restrict_e_symm_val, ← Finsupp.mapDomain_comp, leftVertexIso_def,
    orderIsoVerticesMap_toEquiv]
  exact (congrArg (Finsupp.mapDomain · _) (D.s.K.val_comp_equivVerticesMap inl_injective)).trans
    (D.triangulation_e_symm_coe_left_val x).symm

/-- **The glued triangulation restricts to `t`.** Relabelling the vertices of `t` along
`rightVertexIso` gives the restriction of the glued triangulation to the piece of `t.K`: the
induced piecewise-linear homeomorphism is the identity of `B`. -/
@[simp]
theorem coe_restrictRightPLHomeomorph : ⇑D.restrictRightPLHomeomorph = id := by
  funext y
  refine D.restrictRight.e.symm.injective (Subtype.ext ?_)
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  rw [restrictRightPLHomeomorph, PLHomeomorph.e_symm_ofVertexEquiv_apply_val, id,
    D.triangulation.restrict_e_symm_val, ← Finsupp.mapDomain_comp, rightVertexIso_def,
    orderIsoVerticesMap_toEquiv]
  exact (congrArg (Finsupp.mapDomain · _)
    (D.t.K.val_comp_equivVerticesMap (inr_injective D.φ.toEquiv))).trans
    (D.triangulation_e_symm_coe_right_val y).symm

/-- The inverse of the relabelling `restrictLeftPLHomeomorph` is the identity of `A`. -/
@[simp]
theorem coe_restrictLeftPLHomeomorph_symm : ⇑D.restrictLeftPLHomeomorph.symm = id :=
  PLHomeomorph.coe_symm_eq_id D.coe_restrictLeftPLHomeomorph

/-- The inverse of the relabelling `restrictRightPLHomeomorph` is the identity of `B`. -/
@[simp]
theorem coe_restrictRightPLHomeomorph_symm : ⇑D.restrictRightPLHomeomorph.symm = id :=
  PLHomeomorph.coe_symm_eq_id D.coe_restrictRightPLHomeomorph

/-! ### Comparison with other triangulations -/

/-- **Maps out of the glued triangulation.** A map `f : M → N` is piecewise linear from the
glued triangulation to an ordered triangulation `r` of `N` if its restrictions to `A` and to `B`
are piecewise linear from `s` and from `t` to `r`. -/
theorem isPLMap_of_isPLMap_comp_val {N : Type*} [TopologicalSpace N]
    {r : OrderedTriangulation N} {f : M → N}
    (hA : D.s.IsPLMap r (f ∘ Subtype.val)) (hB : D.t.IsPLMap r (f ∘ Subtype.val)) :
    D.triangulation.IsPLMap r f := by
  refine D.triangulation.isPLMap_of_restrict_of_restrict D.leftSubcomplex_le
    D.rightSubcomplex_le D.eq_image_e_realizationPolyhedron_left
    D.eq_image_e_realizationPolyhedron_right D.union_eq_univ ?_ ?_
  · simpa using hA.comp D.restrictLeftPLHomeomorph.symm.isPLMap_coe
  · simpa using hB.comp D.restrictRightPLHomeomorph.symm.isPLMap_coe

/-- **The identity is piecewise linear from the glued triangulation.**
If `r` is an ordered triangulation of `M` such that the inclusions of `A` and of `B` into `M`
are piecewise linear from `s` and from `t` to `r`, then the identity of `M` is piecewise linear
from the glued triangulation to `r`. -/
theorem isPLMap_id_of_isPLMap_val {r : OrderedTriangulation M}
    (hA : D.s.IsPLMap r Subtype.val) (hB : D.t.IsPLMap r Subtype.val) :
    D.triangulation.IsPLMap r id :=
  D.isPLMap_of_isPLMap_comp_val hA hB

/-! ### Gluing stratified triangulations -/

section Stratified

variable {I : Type*} [Preorder I] {stratum : M → I}

/-- **The closed strata in the glued triangulation.** If the subcomplexes `L u` of `s.K` and
`R u` of `t.K` triangulate the closed strata of `stratum` restricted to `A` and to `B`, then
their images `(L u).map inl ⊔ (R u).map (inr φ)` triangulate the closed strata of `stratum` in
the glued triangulation. -/
theorem stratum_le_iff_map_inl_sup_map_inr
    {L : I → PreAbstractSimplicialComplex D.s.ι} {R : I → PreAbstractSimplicialComplex D.t.ι}
    (hL : ∀ u, L u ≤ D.s.K.toPreAbstractSimplicialComplex)
    (hR : ∀ u, R u ≤ D.t.K.toPreAbstractSimplicialComplex)
    (hLs : ∀ x u, (stratum ∘ Subtype.val) x ≤ u ↔
      D.s.e.symm x ∈ realizationPolyhedron D.s.K (L u))
    (hRs : ∀ y u, (stratum ∘ Subtype.val) y ≤ u ↔
      D.t.e.symm y ∈ realizationPolyhedron D.t.K (R u))
    (x : M) (u : I) :
    stratum x ≤ u ↔ D.triangulation.e.symm x ∈ realizationPolyhedron D.triangulation.K
      ((L u).map inl ⊔ (R u).map (inr D.φ.toEquiv)) := by
  rw [← mem_preimage, ← D.triangulation.e.image_eq_preimage_symm, realizationPolyhedron_sup,
    image_union, D.image_e_realizationPolyhedron_map_inl (hL u),
    D.image_e_realizationPolyhedron_map_inr (hR u), ← D.s.preimage_Iic_of_stratum_le_iff hLs u,
    ← D.t.preimage_Iic_of_stratum_le_iff hRs u]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain hA | hB : x ∈ A ∪ B := D.union_eq_univ ▸ mem_univ x
    · exact Or.inl ⟨⟨x, hA⟩, h, rfl⟩
    · exact Or.inr ⟨⟨x, hB⟩, h, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    exacts [ha, hb]

/-- **The glued stratified PL triangulation.** Let `t₀` be an ordered triangulation of `M` such
that the inclusions of `A` and of `B` are piecewise linear from `s` and from `t` to `t₀`, and let
the subcomplexes `L u` of `s.K` and `R u` of `t.K` triangulate the closed strata of `stratum`
restricted to `A` and to `B`. Then the glued triangulation, with the subcomplexes
`(L u).map inl ⊔ (R u).map (inr φ)`, is a stratified PL triangulation of `(M, t₀, stratum)`.

When `s` and `t` are the triangulations of stratified PL triangulations `S` and `T` of `A` and
`B` for `stratum ∘ Subtype.val`, the families are `S.subcomplex` and `T.subcomplex`, with
`S.subcomplex_le`, `T.subcomplex_le`, `S.stratum_le_iff` and `T.stratum_le_iff`. -/
@[expose, implicit_reducible]
def stratifiedPLTriangulation {t₀ : OrderedTriangulation M} (hA : D.s.IsPLMap t₀ Subtype.val)
    (hB : D.t.IsPLMap t₀ Subtype.val) (L : I → PreAbstractSimplicialComplex D.s.ι)
    (R : I → PreAbstractSimplicialComplex D.t.ι)
    (hL : ∀ u, L u ≤ D.s.K.toPreAbstractSimplicialComplex)
    (hR : ∀ u, R u ≤ D.t.K.toPreAbstractSimplicialComplex)
    (hLs : ∀ x u, (stratum ∘ Subtype.val) x ≤ u ↔
      D.s.e.symm x ∈ realizationPolyhedron D.s.K (L u))
    (hRs : ∀ y u, (stratum ∘ Subtype.val) y ≤ u ↔
      D.t.e.symm y ∈ realizationPolyhedron D.t.K (R u)) :
    t₀.StratifiedPLTriangulation stratum where
  triangulation := D.triangulation
  isPLMap_id := by
    simpa using IsPLMap.symm (f := Homeomorph.refl M) (D.isPLMap_id_of_isPLMap_val hA hB)
  subcomplex u := (L u).map inl ⊔ (R u).map (inr D.φ.toEquiv)
  subcomplex_le u := sup_le (D.map_inl_le (hL u)) (D.map_inr_le (hR u))
  stratum_le_iff := D.stratum_le_iff_map_inl_sup_map_inr hL hR hLs hRs

variable {t₀ : OrderedTriangulation M} (hA : D.s.IsPLMap t₀ Subtype.val)
  (hB : D.t.IsPLMap t₀ Subtype.val) (L : I → PreAbstractSimplicialComplex D.s.ι)
  (R : I → PreAbstractSimplicialComplex D.t.ι)
  (hL : ∀ u, L u ≤ D.s.K.toPreAbstractSimplicialComplex)
  (hR : ∀ u, R u ≤ D.t.K.toPreAbstractSimplicialComplex)
  (hLs : ∀ x u, (stratum ∘ Subtype.val) x ≤ u ↔
    D.s.e.symm x ∈ realizationPolyhedron D.s.K (L u))
  (hRs : ∀ y u, (stratum ∘ Subtype.val) y ≤ u ↔
    D.t.e.symm y ∈ realizationPolyhedron D.t.K (R u))

/-- The triangulation of the glued stratified PL triangulation is the glued triangulation. -/
@[simp]
theorem stratifiedPLTriangulation_triangulation :
    (D.stratifiedPLTriangulation hA hB L R hL hR hLs hRs).triangulation = D.triangulation :=
  (rfl)

/-- The subcomplex of a stratum in the glued stratified PL triangulation is the union of the
images of the subcomplexes of the two pieces. -/
@[simp]
theorem stratifiedPLTriangulation_subcomplex (u : I) :
    (D.stratifiedPLTriangulation hA hB L R hL hR hLs hRs).subcomplex u =
      (L u).map inl ⊔ (R u).map (inr D.φ.toEquiv) :=
  (rfl)

/-- The stratum of the vertex `inl v` of the glued stratified PL triangulation is the stratum of
the point of `A` that the vertex `v` of `s` gives. -/
@[simp]
theorem vertexStratum_stratifiedPLTriangulation_inl (v : D.s.ι) :
    (D.stratifiedPLTriangulation hA hB L R hL hR hLs hRs).vertexStratum (inl v) =
      stratum (D.s.e (vertex D.s.K v)) := by
  rw [StratifiedPLTriangulation.vertexStratum_def]
  exact congrArg stratum (D.triangulation_e_vertex_inl v)

/-- The stratum of the vertex `inr φ w` of the glued stratified PL triangulation is the stratum
of the point of `B` that the vertex `w` of `t` gives. -/
@[simp]
theorem vertexStratum_stratifiedPLTriangulation_inr (w : D.t.ι) :
    (D.stratifiedPLTriangulation hA hB L R hL hR hLs hRs).vertexStratum (inr D.φ.toEquiv w) =
      stratum (D.t.e (vertex D.t.K w)) := by
  rw [StratifiedPLTriangulation.vertexStratum_def]
  exact congrArg stratum (D.triangulation_e_vertex_inr w)

/-- **Gluing keeps chain-stratification.** If every face of `s.K` lies in the subcomplex `L u`
for `u` the stratum of one of its vertices, and likewise for `t.K` and `R`, then the glued
stratified PL triangulation is chain-stratified. For stratified PL triangulations `S` and `T`,
these hypotheses say that `S` and `T` are chain-stratified
(`StratifiedPLTriangulation.isChainStratified_iff_exists_mem_subcomplex`). -/
theorem isChainStratified_stratifiedPLTriangulation
    (hLc : ∀ σ ∈ D.s.K.toPreAbstractSimplicialComplex,
      ∃ v ∈ σ, σ ∈ L (stratum (D.s.e (vertex D.s.K v))))
    (hRc : ∀ σ ∈ D.t.K.toPreAbstractSimplicialComplex,
      ∃ w ∈ σ, σ ∈ R (stratum (D.t.e (vertex D.t.K w)))) :
    (D.stratifiedPLTriangulation hA hB L R hL hR hLs hRs).IsChainStratified := by
  rw [StratifiedPLTriangulation.isChainStratified_iff_exists_mem_subcomplex]
  intro σ hσ
  rcases D.mem_triangulation_K_iff.mp hσ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
  · obtain ⟨v, hv, hτv⟩ := hLc τ hτ
    refine ⟨inl v, Finset.mem_image_of_mem _ hv, ?_⟩
    rw [vertexStratum_stratifiedPLTriangulation_inl, stratifiedPLTriangulation_subcomplex]
    exact mem_sup.mpr (Or.inl ((image_mem_map_iff inl_injective).mpr hτv))
  · obtain ⟨w, hw, hτw⟩ := hRc τ hτ
    refine ⟨inr D.φ.toEquiv w, Finset.mem_image_of_mem _ hw, ?_⟩
    rw [vertexStratum_stratifiedPLTriangulation_inr, stratifiedPLTriangulation_subcomplex]
    exact mem_sup.mpr (Or.inr ((image_mem_map_iff (inr_injective _)).mpr hτw))

end Stratified

end GlueData

end OrderedTriangulation

end SymplecticGeometry

end
