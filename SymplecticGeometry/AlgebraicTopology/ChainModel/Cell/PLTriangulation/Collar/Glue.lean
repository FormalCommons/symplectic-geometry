/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Collar.Basic
public import SymplecticGeometry.Topology.PL.Triangulation.Glue
public import SymplecticGeometry.Topology.PL.Triangulation.SpaceEq

/-!
# Gluing the collar's prism to the rest of the cell

Let `c : X.BoundaryCollar` be a collar of the boundary of a cell `X` and `T` a PL triangulation
of the boundary. The cell is the union of two closed sets: the image `range c` of the collar, and
the rest `Q`, the complement of the image of the points of parameter less than `1`. They meet in
level `1` of the collar (`BoundaryCollar.range_inter_compl_image_setOf_lt_one`).

Given

* a retriangulation `r` of `T.triangulation`, and a map `G` from the coordinate space of
  `T.triangulation` to that of `X.triangulation`, injective on the space of `r.complex` and affine
  on its closed simplices, sending the coordinate vector of `x` to that of `c (x, single 1)`, with
  image complex `N = r.complex.map G`;
* a finite complex `R` in the coordinate space of `X.triangulation` whose space is the set of
  coordinate vectors of the points of `Q` and whose restriction to level `1` is `N`,

as `exists_isSubdivision_space_eq_restrict_eq` and `exists_isSubdivision_coordComplex_map_eq`
provide them, we build the data `SymplecticGeometry.PLCell.BoundaryCollar.glueData` for gluing
two ordered triangulations (`OrderedTriangulation.GlueData`):

* on `range c`, the prism over `r` moved onto the image of the collar (`BoundaryCollar.prism`),
  with its subcomplex `r.prismLevel 1` at level `1`, which is full
  (`OrderedTriangulation.Retriangulation.isFull_prismLevel`);
* on `Q`, the triangulation `OrderedTriangulation.ofSpaceEqImage` given by `R`, its vertices
  ordered by a linear order (`Function.Injective.extendLinearOrder`) that extends the order that
  `N` receives from `r` along the inclusion of the vertices of `N` into those of `R`, with the
  image of the vertex scheme of `N` as subcomplex;
* the vertex identification `Retriangulation.prismLevelOneMapOrderIso` followed by
  `AbstractSimplicialComplex.orderIsoVerticesMap` for that inclusion.

A point of level `1` of the prism has as coordinate vector in `X` the point with the same
barycentric coordinates on the corresponding vertices of `N`
(`BoundaryCollar.coord_eq_linearCombination_prismLevelOneMapOrderIso`), and so does the point of
`Q` with those coordinates in `R` (`OrderedTriangulation.coord_coe_homeomorphOfSpaceEqImage_apply`);
injectivity of the coordinates gives the compatibility of the two homeomorphisms. Level `1` of the
prism is carried onto the points `c (x, single 1)`
(`BoundaryCollar.image_prism_e_realizationPolyhedron_prismLevel_one`), which are the points of
`range c` in `Q`.

The glued triangulation is related to `X.triangulation` by the identity, piecewise linearly in
both directions (`BoundaryCollar.isPLMap_id_glueData_triangulation`,
`BoundaryCollar.isPLMap_id_glueData_triangulation_symm`): both pieces sit piecewise linearly in
`X` (`BoundaryCollar.isPLMap_prism_val`, `OrderedTriangulation.isPLMap_val_ofSpaceEqImage`), so
`OrderedTriangulation.GlueData.isPLMap_id_of_isPLMap_val` applies. Data as above always exist
(`BoundaryCollar.exists_isPLMap_id_glueData_triangulation`). When the boundary is empty,
`range c`, `N` and level `1` are empty and no separate case is needed.

Level `0` of the prism, carried into the glued complex by `inl`, is a subcomplex
`BoundaryCollar.glueDataLevelZero` whose polyhedron is the boundary of `X`
(`BoundaryCollar.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero`, from
`OrderedTriangulation.GlueData.image_e_realizationPolyhedron_map_inl` and
`BoundaryCollar.image_prism_e_realizationPolyhedron_prismLevel_zero`). It is full in the glued
complex (`BoundaryCollar.isFull_glueDataLevelZero`): level `0` is full in the prism and shares
no vertex with level `1`, so `AbstractSimplicialComplex.isFull_map_inl_glue` applies. Its
vertices are ordered as those of `T.triangulation` (`BoundaryCollar.glueDataLevelZeroOrderIso`,
through `Retriangulation.prismLevelZeroOrderIso`), with the same faces, and the induced
piecewise-linear homeomorphism from the restriction of the glued triangulation to
`T.triangulation` is the identity of the boundary
(`BoundaryCollar.coe_ofVertexEquiv_glueDataLevelZeroOrderIso`): the barycentric coordinates of a
boundary point in the glued triangulation are those in the prism,
moved along `inl` (`OrderedTriangulation.GlueData.triangulation_e_symm_coe_left_val`), and level
`0` of the moved prism is `T` (`BoundaryCollar.coe_ofVertexEquiv_prismLevelZeroOrderIso_apply`).

This is the triangulation of a collared cell in Pardon's proof of [Pardon2016, Lemma 8.7.7]: the
collar is triangulated as a product and glued to a triangulation of the rest of the cell along
level `1`.

## Main definitions

* `SymplecticGeometry.PLCell.BoundaryCollar.glueData`: the data for gluing the collar's prism to
  a triangulation of the rest of the cell.
* `SymplecticGeometry.PLCell.BoundaryCollar.glueDataLevelZero`: level `0` of the glued
  triangulation, a subcomplex whose polyhedron is the boundary.
* `SymplecticGeometry.PLCell.BoundaryCollar.glueDataLevelZeroOrderIso`: its vertices, as the
  vertices of `T.triangulation`.

## Main results

* `SymplecticGeometry.PLCell.BoundaryCollar.isPLMap_id_glueData_triangulation`: the identity
  of `X` is piecewise linear from the glued triangulation to `X.triangulation`.
* `SymplecticGeometry.PLCell.BoundaryCollar.isPLMap_id_glueData_triangulation_symm`: the identity
  of `X` is piecewise linear from `X.triangulation` to the glued triangulation.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_isPLMap_id_glueData_triangulation`: data for
  the gluing exist.
* `BoundaryCollar.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero`:
  the polyhedron of level `0` of the glued triangulation is the boundary.
* `SymplecticGeometry.PLCell.BoundaryCollar.isFull_glueDataLevelZero`: level `0` of the glued
  triangulation is full in the glued complex.
* `SymplecticGeometry.PLCell.BoundaryCollar.map_glueDataLevelZeroOrderIso`,
  `SymplecticGeometry.PLCell.BoundaryCollar.coe_ofVertexEquiv_glueDataLevelZeroOrderIso`: level
  `0` of the glued triangulation has the faces of `T.triangulation`, and the induced
  piecewise-linear homeomorphism to `T.triangulation` is the identity.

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

open Set AbstractSimplicialComplex AbstractSimplicialComplex.GlueVertex OrderedTriangulation

namespace PLCell

universe u

namespace BoundaryCollar

variable {X : PLCell.{u}} (c : X.BoundaryCollar) {T : X.BoundaryPLTriangulation}
  (r : T.triangulation.Retriangulation)

variable {G : (T.triangulation.ι → ℝ) → (X.triangulation.ι → ℝ)}
  {hG : InjOn G r.complex.space}
  {haffG : ∀ σ ∈ r.complex.faces,
    ∃ g : (T.triangulation.ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
      EqOn G g (convexHull ℝ (σ : Set _))}
  {N R : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ)}

/-- The **data for gluing the collar's prism to the rest of the cell.** On the image of the
collar, the prism over `r` moved there, glued along its subcomplex at level `1`; on the rest of
the cell, the triangulation given by `R`, with its vertices ordered by
`Function.Injective.extendLinearOrder` for the inclusion of the vertices of `N`, glued along the
vertex scheme of its restriction `N` to level `1`, carried to the vertices of `R`. The vertex
`(v, 1)` of the prism is identified with the vertex `G v` of `N`. The body is exposed so that its
two triangulations and subcomplexes are these by definition. -/
@[expose]
def glueData (hGN : r.complex.map G hG haffG = N)
    (hGc : ∀ x, G (T.triangulation.coord x) =
      X.triangulation.coord (c (x, Convexity.StdSimplex.single 1)))
    (hRf : R.faces.Finite)
    (hRQ : R.space = X.triangulation.coord ''
      (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ)
    (hRN : R.restrict
      (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)) = N) :
    GlueData (range c) (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ :=
  letI := Geometry.SimplicialComplex.Vertex.mapLinearOrder r.complex hGN
  have hNR : N ≤ R := hRN ▸ Geometry.SimplicialComplex.restrict_le
  letI := (Geometry.SimplicialComplex.Vertex.inclusion_injective hNR).extendLinearOrder
  { isClosed_left := c.isClosed_range
    isClosed_right := c.isClosed_compl_image_setOf_lt_one
    union_eq_univ := c.range_union_compl_image_setOf_lt_one
    s := c.prism r
    t := X.triangulation.ofSpaceEqImage R hRf hRQ
    P := r.prismLevel 1
    Q := (Geometry.SimplicialComplex.Vertex.vertexScheme N).toPreAbstractSimplicialComplex.map
      (Geometry.SimplicialComplex.Vertex.inclusion hNR)
    P_le := r.prismLevel_le 1
    Q_le := Geometry.SimplicialComplex.Vertex.map_inclusion_le _
    φ := (r.prismLevelOneMapOrderIso hGN).trans
      ((Geometry.SimplicialComplex.Vertex.vertexScheme N).orderIsoVerticesMap
        (Geometry.SimplicialComplex.Vertex.inclusion_injective hNR).strictMono_extendLinearOrder)
    map_φ_le := by
      refine le_of_eq ?_
      rw [OrderIso.toEquiv_trans, Equiv.coe_trans, ← PreAbstractSimplicialComplex.map_map,
        ← Equiv.coe_toEmbedding, r.map_prismLevelOneMapOrderIso hGN]
      exact map_orderIsoVerticesMap _ _
    full := r.isFull_prismLevel
    image_e_realizationPolyhedron := by
      rw [c.image_prism_e_realizationPolyhedron_prismLevel_one,
        ← c.range_inter_compl_image_setOf_lt_one]
      ext z
      simp only [mem_preimage, mem_inter_iff, Subtype.coe_prop, true_and]
    e_eq_e := by
      intro w x y hx hy
      apply X.triangulation.coord_injective
      -- The point `x` lies on the polyhedron of level `1`, by fullness.
      have hxP : x ∈ realizationPolyhedron (c.prism r).K (r.prismLevel 1) := by
        rw [mem_realizationPolyhedron]
        refine r.isFull_prismLevel.mem (support_mem _ x) ?_
        rw [hx, Finsupp.mapDomain_support_of_injective Subtype.val_injective]
        intro p hp
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
        exact v.property
      set A' := (c.prism r).e '' realizationPolyhedron (c.prism r).K (r.prismLevel 1)
      set z : A' := ⟨(c.prism r).e x, mem_image_of_mem _ hxP⟩
      -- Its barycentric coordinates in the restriction to level `1` are `w`.
      have hw : (((c.prism r).restrict (r.prismLevel 1) (r.prismLevel_le 1) A' rfl).e.symm
          z).val = w :=
        Finsupp.mapDomain_injective Subtype.val_injective (by
          rw [restrict_e_symm_val, Homeomorph.symm_apply_apply, hx])
      have hz : ((c.prism r).e x : X) = ((z : range c) : X) := rfl
      rw [hz, c.coord_eq_linearCombination_prismLevelOneMapOrderIso r hGN hGc rfl z, hw,
        ofSpaceEqImage_e, Homeomorph.trans_apply, coord_coe_homeomorphOfSpaceEqImage_apply,
        Geometry.SimplicialComplex.Vertex.realizationToAmbient_realizationHomeomorph, hy,
        Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain]
      congr 2
      funext v
      simp only [Function.comp_apply, OrderIso.trans_apply, coe_orderIsoVerticesMap_apply,
        Geometry.SimplicialComplex.Vertex.inclusion_val] }

variable (hGN : r.complex.map G hG haffG = N)
  (hGc : ∀ x, G (T.triangulation.coord x) =
    X.triangulation.coord (c (x, Convexity.StdSimplex.single 1)))
  (hRf : R.faces.Finite)
  (hRQ : R.space = X.triangulation.coord ''
    (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ)
  (hRN : R.restrict
    (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)) = N)

/-- The triangulation of the image of the collar in `glueData` is the prism over `r` moved
there. -/
theorem glueData_s : (c.glueData r hGN hGc hRf hRQ hRN).s = c.prism r :=
  (rfl)

/-- The triangulation of the rest of the cell in `glueData` is the one given by `R`, with its
vertices ordered by `Function.Injective.extendLinearOrder`, extending the order that `N` receives
from `r`. -/
theorem glueData_t :
    (c.glueData r hGN hGc hRf hRQ hRN).t =
      letI := Geometry.SimplicialComplex.Vertex.mapLinearOrder r.complex hGN
      letI := (Geometry.SimplicialComplex.Vertex.inclusion_injective
        (hRN ▸ Geometry.SimplicialComplex.restrict_le : N ≤ R)).extendLinearOrder
      X.triangulation.ofSpaceEqImage R hRf hRQ :=
  (rfl)

/-- The subcomplex of the prism along which `glueData` glues is level `1` of the prism. -/
theorem glueData_P : (c.glueData r hGN hGc hRf hRQ hRN).P = r.prismLevel 1 :=
  (rfl)

/-- **The glued triangulation is piecewise linear into `X`.** The identity of `X` is piecewise
linear from the triangulation glued from `glueData` to `X.triangulation`: the inclusions of the
image of the collar and of the rest of the cell are piecewise linear from the moved prism and
from the triangulation given by `R`. -/
theorem isPLMap_id_glueData_triangulation :
    (c.glueData r hGN hGc hRf hRQ hRN).triangulation.IsPLMap X.triangulation id :=
  letI := Geometry.SimplicialComplex.Vertex.mapLinearOrder r.complex hGN
  letI := (Geometry.SimplicialComplex.Vertex.inclusion_injective
    (hRN ▸ Geometry.SimplicialComplex.restrict_le : N ≤ R)).extendLinearOrder
  GlueData.isPLMap_id_of_isPLMap_val _ (c.isPLMap_prism_val r)
    (X.triangulation.isPLMap_val_ofSpaceEqImage hRf hRQ)

/-- **`X.triangulation` is piecewise linear into the glued triangulation.** The identity of `X`
is piecewise linear from `X.triangulation` to the triangulation glued from `glueData`. -/
theorem isPLMap_id_glueData_triangulation_symm :
    X.triangulation.IsPLMap (c.glueData r hGN hGc hRf hRQ hRN).triangulation id :=
  IsPLMap.symm (f := Homeomorph.refl X)
    (c.isPLMap_id_glueData_triangulation r hGN hGc hRf hRQ hRN)

/-! ### Level `0` of the glued triangulation -/

/-- **Level `0` of the glued triangulation.** The subcomplex of the triangulation glued from
`glueData` that comes from the subcomplex `r.prismLevel 0` of the prism, at level `0` of the
collar: its image under the inclusion `inl` of the vertices of the prism. -/
abbrev glueDataLevelZero :
    PreAbstractSimplicialComplex (c.glueData r hGN hGc hRf hRQ hRN).triangulation.ι :=
  (r.prismLevel 0).map inl

/-- Level `0` of the glued triangulation is a subcomplex of the glued complex. -/
theorem glueDataLevelZero_le :
    c.glueDataLevelZero r hGN hGc hRf hRQ hRN ≤
      (c.glueData r hGN hGc hRf hRQ hRN).triangulation.K.toPreAbstractSimplicialComplex :=
  (c.glueData r hGN hGc hRf hRQ hRN).map_inl_le (r.prismLevel_le 0)

/-- **Level `0` of the glued triangulation is full** in the glued complex: a face of the glued
complex all of whose vertices are vertices of `glueDataLevelZero` is a face of it. Level `0` of the
prism is full in the prism, and it has no vertex in common with level `1`, along which the prism
is glued to the rest of the cell. -/
theorem isFull_glueDataLevelZero :
    (c.glueDataLevelZero r hGN hGc hRf hRQ hRN).IsFull
      (c.glueData r hGN hGc hRf hRQ hRN).triangulation.K.toPreAbstractSimplicialComplex := by
  rw [GlueData.triangulation_K]
  refine isFull_map_inl_glue _ r.isFull_prismLevel ?_
  rw [glueData_P]
  refine Set.disjoint_left.mpr fun p h₀ h₁ ↦ ?_
  rw [Retriangulation.mem_vertices_prismLevel_iff] at h₀ h₁
  exact zero_ne_one (h₀.symm.trans h₁)

/-- **Level `0` of the glued triangulation is the boundary.** The homeomorphism of the
triangulation glued from `glueData` carries the polyhedron of its subcomplex
`glueDataLevelZero` onto the boundary of `X`. -/
theorem boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero :
    X.boundary = (c.glueData r hGN hGc hRf hRQ hRN).triangulation.e ''
      realizationPolyhedron (c.glueData r hGN hGc hRf hRQ hRN).triangulation.K
        (c.glueDataLevelZero r hGN hGc hRf hRQ hRN) := by
  refine Eq.trans ?_ ((c.glueData r hGN hGc hRf hRQ hRN).image_e_realizationPolyhedron_map_inl
    (r.prismLevel_le 0)).symm
  refine Eq.trans ?_ (congrArg (Subtype.val '' ·)
    (c.image_prism_e_realizationPolyhedron_prismLevel_zero r).symm)
  rw [Subtype.image_preimage_coe, inter_eq_right.mpr (c.boundary_subset_range)]

/-- The vertices of level `0` of the glued triangulation, ordered as vertices of the glued
triangulation, correspond to the vertices of `T.triangulation`: the vertex `inl p` corresponds to
the vertex of `T.triangulation` that `prismLevelZeroOrderIso` gives for `p`. -/
def glueDataLevelZeroOrderIso :
    (c.glueDataLevelZero r hGN hGc hRf hRQ hRN).vertices ≃o T.triangulation.ι :=
  ((r.prismLevel 0).verticesMapOrderIso
    (c.glueData r hGN hGc hRf hRQ hRN).strictMono_inl).symm.trans r.prismLevelZeroOrderIso

/-- The order isomorphism `glueDataLevelZeroOrderIso` sends `inl p` to the vertex that
`prismLevelZeroOrderIso` gives for `p`. -/
@[simp]
theorem glueDataLevelZeroOrderIso_verticesMapOrderIso (p : (r.prismLevel 0).vertices) :
    c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN
        ((r.prismLevel 0).verticesMapOrderIso
          (c.glueData r hGN hGc hRf hRQ hRN).strictMono_inl p) =
      r.prismLevelZeroOrderIso p :=
  (OrderIso.trans_apply _ _ _).trans (congrArg _ (OrderIso.symm_apply_apply _ p))

/-- The inverse of `glueDataLevelZeroOrderIso` sends a vertex `v` of `T.triangulation` to the
glued vertex `inl p`, for the vertex `p` of level `0` that `prismLevelZeroOrderIso` sends to
`v`. -/
@[simp]
theorem coe_glueDataLevelZeroOrderIso_symm_apply (v : T.triangulation.ι) :
    ((c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN).symm v :
        (c.glueData r hGN hGc hRf hRQ hRN).triangulation.ι) =
      inl (r.prismLevelZeroOrderIso.symm v).val := by
  simp only [glueDataLevelZeroOrderIso]
  -- The vertices of the prism are those of the left triangulation of `glueData` only up to
  -- unfolding `glueData`, so the lemma is applied by `exact` rather than `rw`.
  exact PreAbstractSimplicialComplex.coe_verticesMapOrderIso_apply _ _ _

/-- **The faces of level `0` of the glued triangulation are those of `T`.** The order isomorphism
`glueDataLevelZeroOrderIso` carries the faces of `glueDataLevelZero`, as a complex on its own
vertices, onto those of `T.triangulation`. -/
theorem map_glueDataLevelZeroOrderIso :
    PreAbstractSimplicialComplex.map
        (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
          (c.glueDataLevelZero r hGN hGc hRf hRQ hRN).toComplexOnVertices)
        (c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN).toEquiv.toEmbedding =
      T.triangulation.K.toPreAbstractSimplicialComplex := by
  set E := (r.prismLevel 0).verticesMapOrderIso (c.glueData r hGN hGc hRf hRQ hRN).strictMono_inl
  have h : (r.prismLevel 0).toComplexOnVertices.toPreAbstractSimplicialComplex.map
        E.toEquiv.toEmbedding =
      (c.glueDataLevelZero r hGN hGc hRf hRQ hRN).toComplexOnVertices.toPreAbstractSimplicialComplex
      := by
    rw [Equiv.coe_toEmbedding]
    exact (r.prismLevel 0).map_verticesMapOrderIso _
  rw [← r.map_prismLevelZeroOrderIso,
    ← PreAbstractSimplicialComplex.map_symm_of_map_eq E.toEquiv h]
  exact (PreAbstractSimplicialComplex.map_map
    (K := AbstractSimplicialComplex.toPreAbstractSimplicialComplex
      (c.glueDataLevelZero r hGN hGc hRf hRQ hRN).toComplexOnVertices)
    ⇑E.toEquiv.symm.toEmbedding ⇑r.prismLevelZeroOrderIso.toEquiv.toEmbedding).symm

/-- **Level `0` of the glued triangulation is `T`.** The piecewise-linear homeomorphism given by
the order isomorphism `glueDataLevelZeroOrderIso`, from the restriction of the triangulation glued
from `glueData` to its subcomplex `glueDataLevelZero` to `T.triangulation`, is the identity of the
boundary of `X`. -/
theorem coe_ofVertexEquiv_glueDataLevelZeroOrderIso :
    ⇑(PLHomeomorph.ofVertexEquiv
        (s := (c.glueData r hGN hGc hRf hRQ hRN).triangulation.restrict
          (c.glueDataLevelZero r hGN hGc hRf hRQ hRN) (c.glueDataLevelZero_le r hGN hGc hRf hRQ hRN)
          X.boundary (c.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero r hGN hGc hRf
            hRQ hRN))
        (t := T.triangulation) (c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN).toEquiv
        (c.map_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN)) = id := by
  set D := c.glueData r hGN hGc hRf hRQ hRN
  -- The order isomorphism realizes the identity, so it gives the identity (`Realizes.eq`).
  refine (PLHomeomorph.realizes_ofVertexEquiv _ _).eq (realizes_iff.mpr fun z => ?_)
  -- The point `z` of the boundary is a point of level `0` of the moved prism.
  set a : range c := ⟨z, c.boundary_subset_range z.property⟩
  have ha : a ∈ (c.prism r).e '' realizationPolyhedron (c.prism r).K (r.prismLevel 0) := by
    rw [c.image_prism_e_realizationPolyhedron_prismLevel_zero]
    exact z.property
  have hz : (id z : X.boundary) = PLHomeomorph.ofVertexEquiv
      (s := (c.prism r).restrict (r.prismLevel 0) (r.prismLevel_le 0) _ rfl)
      (t := T.triangulation) r.prismLevelZeroOrderIso.toEquiv r.map_prismLevelZeroOrderIso
      ⟨a, ha⟩ :=
    Subtype.ext (c.coe_ofVertexEquiv_prismLevelZeroOrderIso_apply r rfl ⟨a, ha⟩).symm
  -- Compare barycentric coordinates in `T.triangulation`, moved to the glued vertices.
  rw [hz, PLHomeomorph.e_symm_ofVertexEquiv_apply_val]
  symm
  set F := c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN
  refine Finsupp.mapDomain_injective (f := fun v => (F.symm v : D.triangulation.ι))
    (Subtype.val_injective.comp F.symm.injective) ?_
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  have h1 : (fun v => (F.symm v : D.triangulation.ι)) ∘ F.toEquiv = Subtype.val := by
    funext q
    simp
  have h2 : (fun v => (F.symm v : D.triangulation.ι)) ∘ r.prismLevelZeroOrderIso.toEquiv =
      fun p : (r.prismLevel 0).vertices => (inl p.val : D.triangulation.ι) := by
    funext p
    rw [Function.comp_apply, coe_glueDataLevelZeroOrderIso_symm_apply, RelIso.coe_fn_toEquiv,
      OrderIso.symm_apply_apply]
    -- The two sides differ only in the implicit arguments of `inl`, through the local `D`.
    rfl
  rw [h1, h2, D.triangulation.restrict_e_symm_val]
  refine (D.triangulation_e_symm_coe_left_val a).trans ?_
  refine (congrArg (Finsupp.mapDomain inl)
    ((c.prism r).restrict_e_symm_val (r.prismLevel_le 0) rfl ⟨a, ha⟩).symm).trans ?_
  exact Finsupp.mapDomain_comp.symm

omit hGN hGc hRf hRQ hRN in
/-- **The collar's prism glues to the rest of the cell.** For every collar `c` and PL
triangulation `T` of the boundary there are data as in `glueData`: a retriangulation `r` of
`T.triangulation`, a map `G` carrying `r.complex` onto `N` and reading level `1` of the collar,
and a finite complex `R` on the coordinates of the rest of the cell restricting to `N` on level
`1`. The identity of `X` is piecewise linear from `X.triangulation` to the glued triangulation.
-/
theorem exists_isPLMap_id_glueData_triangulation (T : X.BoundaryPLTriangulation) :
    ∃ (r : T.triangulation.Retriangulation)
      (G : (T.triangulation.ι → ℝ) → (X.triangulation.ι → ℝ))
      (hG : InjOn G r.complex.space)
      (haffG : ∀ σ ∈ r.complex.faces, ∃ g : (T.triangulation.ι → ℝ) →ᵃ[ℝ]
        (X.triangulation.ι → ℝ), EqOn G g (convexHull ℝ (σ : Set _)))
      (N R : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ))
      (hGN : r.complex.map G hG haffG = N)
      (hGc : ∀ x, G (T.triangulation.coord x) =
        X.triangulation.coord (c (x, Convexity.StdSimplex.single 1)))
      (hRf : R.faces.Finite)
      (hRQ : R.space = X.triangulation.coord ''
        (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ)
      (hRN : R.restrict
        (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)) = N),
      X.triangulation.IsPLMap (c.glueData r hGN hGc hRf hRQ hRN).triangulation id := by
  obtain ⟨P, F, hF, haff, hP, hPf, hFc, hPc⟩ := c.exists_isSubdivision_map_space_eq T
  obtain ⟨N, R, hNf, hN, hRf, hRQ, hRN⟩ :=
    c.exists_isSubdivision_space_eq_restrict_eq T hF haff hP hPf hFc hPc
  obtain ⟨L₁, G, hG, haffG, hL₁f, hL₁, hGc, hGN⟩ :=
    c.exists_isSubdivision_coordComplex_map_eq T hF haff hP hFc hN
  -- The retriangulation with complex `L₁`; `G` reads it as it reads `L₁`.
  let r := Retriangulation.ofIsSubdivision L₁ (hL₁f.2 hNf) hL₁
  obtain ⟨hG', haffG', hGN'⟩ : ∃ (hG' : InjOn G r.complex.space)
      (haffG' : ∀ σ ∈ r.complex.faces, ∃ g : (T.triangulation.ι → ℝ) →ᵃ[ℝ]
        (X.triangulation.ι → ℝ),
          EqOn G g (convexHull ℝ (σ : Set (T.triangulation.ι → ℝ)))),
      r.complex.map G hG' haffG' = N := by
    rw [Retriangulation.ofIsSubdivision_complex]
    exact ⟨hG, haffG, hGN⟩
  exact ⟨r, G, hG', haffG', N, R, hGN', hGc, hRf, hRQ, hRN,
    c.isPLMap_id_glueData_triangulation_symm r hGN' hGc hRf hRQ hRN⟩

end BoundaryCollar

end PLCell

end SymplecticGeometry

end
