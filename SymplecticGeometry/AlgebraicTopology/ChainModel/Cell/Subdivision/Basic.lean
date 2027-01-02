/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.ToPLCell
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.BarycentricSubdivision
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoVertex
import SymplecticGeometry.Topology.PL.Triangulation.Simplicial

/-!
# The barycentric subdivision of a cell

For a cell `X`, the **subdivided cell** `SymplecticGeometry.PLCell.subdivision X` has the
underlying space, strata and dimensions of `X`, and is triangulated by the barycentric
subdivision of the coordinate complex of the triangulation of `X`
(`AbstractSimplicialComplex.coordBarycentricSubdivision`). It is the cell triangulated by a
retriangulation of `X` (`SymplecticGeometry.PLCell.subdivisionRetriangulation`), through
`SymplecticGeometry.PLCell.PLTriangulation.ofRetriangulation` and
`SymplecticGeometry.PLCell.PLTriangulation.toPLCell`, so its pseudomanifold conditions are those
of the stratum subcomplexes of a retriangulation. The identity of the underlying space is an
isomorphism of cells `SymplecticGeometry.PLCell.subdivisionIso X : X ⟶ X.subdivision`.

The vertices of the subdivision are the barycenters of the faces of the triangulation of `X`
(`SymplecticGeometry.PLCell.subdivisionVertexEquiv`), and the **rank** of a vertex
(`SymplecticGeometry.PLCell.subdivisionRank`) is the dimension of its face. A set of vertices is a
simplex of the subdivision exactly when it is nonempty and its faces form a chain under inclusion
(`SymplecticGeometry.PLCell.mem_subdivision_triangulation_K_iff`).

The vertices are ordered by the order dual of Mathlib's `LinearExtension` of inclusion of faces:
a vertex comes before the vertices of the proper faces of its face. This linear extension is
chosen, so it compares two faces that do not contain one another in either order, whatever their
ranks. Along every simplex of the subdivision, whose faces form a chain, the rank is strictly
decreasing (`SymplecticGeometry.PLCell.strictAntiOn_subdivisionRank`): the barycenter of the
largest face of the chain comes first, as in Tau Ceti's `TauCeti.BarycentricSubdivision.vertex`.
So a map into a simplex of the subdivision that carries a strictly decreasing function to the
rank is strictly monotone (`SymplecticGeometry.PLCell.strictMonoOn_of_subdivisionRank_eq`); both
equivalences of vertices below are strictly monotone on simplices for this reason.
Tau Ceti's `AbstractSimplicialComplex.orderedBarycentricSubdivision` orders the vertices by the
linear extension itself, so that there the rank increases along every simplex.

An isomorphism of cells `f : X ⟶ Y` gives the isomorphism
`SymplecticGeometry.PLCell.Iso.subdivision f` of the subdivisions, which is `f` on points. When
an equivalence of vertices `e` realizes `f`, the map `σ ↦ e '' σ` of faces
(`SymplecticGeometry.PLCell.Iso.faceOrderIso`) is an equivalence of the vertices of the
subdivisions (`SymplecticGeometry.PLCell.Iso.subdivisionVertexEquiv`), which realizes
`Iso.subdivision f` (`SymplecticGeometry.PLCell.Iso.e_symm_subdivision_apply_val`). It keeps the
rank of a vertex, so it is strictly monotone on every simplex of the subdivision
(`SymplecticGeometry.PLCell.Iso.strictMonoOn_subdivisionVertexEquiv`). In coordinates it is the
linear map `LinearEquiv.funCongrLeft` along `e`, which carries the barycentric subdivision of `X`
onto that of `Y`
(`AbstractSimplicialComplex.mapAffineEquiv_funCongrLeft_coordBarycentricSubdivision`), so
`Iso.subdivision f` is the piecewise-linear homeomorphism that this map induces
(`SymplecticGeometry.OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_vertexEquivOfMapEq`).

A set of vertices of the subdivision lies in the subcomplex of a stratum `t` exactly when it is a
simplex and the faces of its vertices lie in the subcomplex of `t` of `X`
(`SymplecticGeometry.PLCell.mem_subdivision_subcomplex_iff`). So the vertices of the face at `s` of
the subdivision are the barycenters of the faces of the subcomplex of `s`, and these are the faces
of the triangulation of the face of `X` at `s`: this is the equivalence of vertices
`SymplecticGeometry.PLCell.subdivisionFaceVertexEquiv` from the face of the subdivision to the
subdivision of the face. It keeps the rank, matches the subcomplexes of the strata on both sides,
and so is strictly monotone on every face.

The stratum of a vertex of the subdivision, the barycenter of a face, lies below `t` exactly when
the face lies in the subcomplex of `t`
(`SymplecticGeometry.PLCell.vertexStratum_ofRetriangulation_subdivisionRetriangulation_le_iff`).
Along a simplex of the subdivision the faces form a chain, so the strata of its vertices do too,
and the simplex lies in the subcomplex of the stratum of the barycenter of the largest face: the
PL triangulation of `X` by its subdivision is chain-stratified
(`SymplecticGeometry.PLCell.isChainStratified_subdivision`).

This equivalence, with the identity of the strata, gives the isomorphism of cells
`SymplecticGeometry.PLCell.subdivisionFaceIso` from the face at `s` of the subdivision to the
subdivision of the face (`SymplecticGeometry.PLCell.Iso.ofVertexEquiv`). It is the identity on
points (`SymplecticGeometry.PLCell.subdivisionFaceIso_apply_coe`): restricting coordinates to the
vertices of the face of `X` is linear, and sends the barycenter of a face of the subcomplex of `s`
to the barycenter of the corresponding face of the face of `X`
(`AbstractSimplicialComplex.coordFaceBarycenter_comp_of_val_eq_map`), so a point and its image
have the same barycentric coordinates in the face of `X`. Hence the face at `s` of
`SymplecticGeometry.PLCell.subdivisionIso X`, followed by this isomorphism, is the subdivision
isomorphism of the face (`SymplecticGeometry.PLCell.face_subdivisionIso_comp_subdivisionFaceIso`).

## Main definitions

* `SymplecticGeometry.PLCell.subdivision`: the barycentric subdivision of a cell, with its
  vertices ordered by the order dual of a linear extension of inclusion of faces.
* `SymplecticGeometry.PLCell.subdivisionIso`: the isomorphism of cells, whose map is the identity,
  from a cell to its subdivision.
* `SymplecticGeometry.PLCell.subdivisionVertexEquiv`: the vertices of the subdivision are the
  faces of the triangulation of the cell.
* `SymplecticGeometry.PLCell.subdivisionRank`: the rank of a vertex of the subdivision.
* `SymplecticGeometry.PLCell.Iso.subdivision`: the isomorphism of the subdivisions given by an
  isomorphism of cells.
* `SymplecticGeometry.PLCell.Iso.subdivisionVertexEquiv`: the equivalence of the vertices of the
  subdivisions given by an equivalence of vertices that realizes an isomorphism of cells.
* `SymplecticGeometry.PLCell.subdivisionFaceVertexEquiv`: the vertices of the face of the
  subdivision of a cell are those of the subdivision of the face.
* `SymplecticGeometry.PLCell.subdivisionFaceIso`: the isomorphism of cells from the face of the
  subdivision of a cell to the subdivision of the face, realized by that equivalence of vertices.

## Main results

* `SymplecticGeometry.PLCell.mem_subdivision_triangulation_K_iff`: the simplices of the
  subdivision are the nonempty chains of faces.
* `SymplecticGeometry.PLCell.strictAntiOn_subdivisionRank`: on each simplex of the subdivision,
  the order of the vertices is that of strictly decreasing rank
  (`SymplecticGeometry.PLCell.subdivision_lt_iff_subdivisionRank_lt`).
* `SymplecticGeometry.PLCell.Iso.realizes_subdivision`: `Iso.subdivisionVertexEquiv` realizes
  `Iso.subdivision`, and `SymplecticGeometry.PLCell.Iso.e_symm_subdivision_apply_val` states this
  pointwise.
* `SymplecticGeometry.PLCell.Iso.strictMonoOn_subdivisionVertexEquiv`:
  `Iso.subdivisionVertexEquiv` is strictly monotone on every simplex of the subdivision.
* `SymplecticGeometry.PLCell.mem_subdivision_subcomplex_iff`: the subcomplex of a stratum of the
  subdivision holds the simplices the faces of whose vertices lie in the subcomplex of that stratum
  of the cell.
* `SymplecticGeometry.PLCell.isChainStratified_subdivision`: the PL triangulation of a cell by its
  barycentric subdivision is chain-stratified.
* `SymplecticGeometry.PLCell.map_subdivisionFaceVertexEquiv_mem_subcomplex_iff`: the equivalence
  of vertices of a face of the subdivision matches the subcomplexes of the strata, and
  `SymplecticGeometry.PLCell.strictMonoOn_subdivisionFaceVertexEquiv`: it is strictly monotone on
  every face.
* `SymplecticGeometry.PLCell.subdivisionFaceIso_apply_coe`: the isomorphism from the face of the
  subdivision to the subdivision of the face is the identity on points, and
  `SymplecticGeometry.PLCell.face_subdivisionIso_comp_subdivisionFaceIso`: the face of
  `subdivisionIso X`, followed by it, is `subdivisionIso` of the face.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open AbstractSimplicialComplex CategoryTheory OrderDual TauCeti.SetLike
open Geometry.SimplicialComplex (Vertex)

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u})

/-- The **retriangulation of a cell by the barycentric subdivision**: the barycentric subdivision
of the coordinate complex of the triangulation of `X`, with its vertices ordered by the order dual
of a linear extension of inclusion of their faces. The body is exposed so that its complex, and
so the vertex type of `X.subdivision`, is the barycentric subdivision by definition, the domain of
`SymplecticGeometry.PLCell.subdivisionVertexEquiv`. -/
@[expose]
def subdivisionRetriangulation : X.triangulation.Retriangulation where
  complex := X.triangulation.K.coordBarycentricSubdivision
  finite_faces := X.triangulation.K.finite_faces_coordBarycentricSubdivision
  isSubdivision := by
    classical
    exact X.triangulation.K.isSubdivision_coordBarycentricSubdivision
  linearOrder := LinearOrder.lift'
    (fun v =>
      toDual (toLinearExtension (X.triangulation.K.coordBarycentricSubdivisionVertexEquiv.symm v)))
    -- `toLinearExtension` is the identity of the type synonym `LinearExtension`.
    (toDual.injective.comp
      (X.triangulation.K.coordBarycentricSubdivisionVertexEquiv.symm.injective.comp
        fun _ _ h => h))

@[simp]
theorem subdivisionRetriangulation_complex :
    X.subdivisionRetriangulation.complex = X.triangulation.K.coordBarycentricSubdivision :=
  (rfl)

/-- The **barycentric subdivision of a cell** `X`: the cell with the underlying space, strata and
dimensions of `X`, triangulated by the barycentric subdivision of the coordinate complex of the
triangulation of `X`, with its vertices ordered by the order dual of a linear extension of
inclusion of their faces. Its subcomplexes are the stratum subcomplexes of this retriangulation.
The body is exposed so that the vertex type of its triangulation is that of the retriangulation
by definition. It is `implicit_reducible`, so that `X.subdivision.Idx` is `X.Idx` at the
transparency at which `rw` checks that a term is well typed, and a term such as
`X.subdivision.face s` with `s : X.Idx` can be rewritten; it is not reducible, so `simp` does not
unfold it and its lemmas about the fields of `X.subdivision` still apply. -/
@[expose, implicit_reducible]
def subdivision : PLCell.{u} :=
  (PLTriangulation.ofRetriangulation X.subdivisionRetriangulation).toPLCell

theorem subdivision_def :
    X.subdivision = (PLTriangulation.ofRetriangulation X.subdivisionRetriangulation).toPLCell :=
  (rfl)

/-- The subdivision of a cell is triangulated by the retriangulation by the barycentric
subdivision. -/
theorem subdivision_triangulation :
    X.subdivision.triangulation = X.subdivisionRetriangulation.toOrderedTriangulation :=
  (rfl)

/-- A point of the subdivision of `X` has its stratum in `X`. -/
theorem subdivision_stratum (x : X.subdivision) : X.subdivision.stratum x = X.stratum x :=
  (rfl)

/-- The subcomplex of `s` in the subdivision of a cell is the stratum subcomplex of `s` of the
retriangulation by the barycentric subdivision. -/
theorem subdivision_subcomplex (s : X.subdivision.Idx) :
    X.subdivision.subcomplex s = stratumSubcomplex X.subdivisionRetriangulation s :=
  (rfl)

/-- The strata of the subdivision of `X` have their dimensions in `X`. -/
theorem subdivision_dim (s : X.subdivision.Idx) : X.subdivision.dim s = X.dim s :=
  (rfl)

/-! ### The isomorphism from a cell to its subdivision -/

/-- The **isomorphism of cells** from `X` to its barycentric subdivision, whose map is the
identity of the underlying space. -/
def subdivisionIso : X ⟶ X.subdivision :=
  (PLTriangulation.ofRetriangulation X.subdivisionRetriangulation).isoToPLCell

theorem subdivisionIso_def :
    X.subdivisionIso =
      (PLTriangulation.ofRetriangulation X.subdivisionRetriangulation).isoToPLCell :=
  (rfl)

/-- The isomorphism from a cell to its subdivision maps a point to itself. -/
@[simp]
theorem subdivisionIso_apply (x : X) : X.subdivisionIso x = x :=
  subdivisionIso_def X ▸ PLTriangulation.isoToPLCell_apply _ x

/-- The inverse of the isomorphism from a cell to its subdivision maps a point to itself. -/
@[simp]
theorem inv_subdivisionIso_apply (x : X) :
    -- The domain of the coercion is the carrier of `X`, as in
    -- `PLTriangulation.inv_isoToPLCell_apply`: `simp` sees that of `X.subdivision` as it.
    @DFunLike.coe _ X _ _ (ConcreteCategory.hom (inv X.subdivisionIso)) x = x :=
  subdivisionIso_def X ▸ PLTriangulation.inv_isoToPLCell_apply _ x

/-- The isomorphism from a cell to its subdivision maps the stratum of index `s` to that of index
`s`. -/
@[simp]
theorem subdivisionIso_idxIso : X.subdivisionIso.idxIso = OrderIso.refl X.Idx :=
  subdivisionIso_def X ▸ PLTriangulation.isoToPLCell_idxIso _

/-- The isomorphism from `X` to its subdivision maps the stratum of index `s` to that of index
`s`. -/
theorem subdivisionIso_idxIso_apply (s : X.Idx) : X.subdivisionIso.idxIso s = s :=
  subdivisionIso_def X ▸ PLTriangulation.isoToPLCell_idxIso_apply _ s

/-! ### Vertices and their rank -/

/-- The vertices of the subdivision of a cell `X` are the faces of the triangulating complex of
`X`: a vertex is the barycenter of its face. This is
`AbstractSimplicialComplex.coordBarycentricSubdivisionVertexEquiv`, read on the vertex type of the
triangulation of `X.subdivision`. -/
def subdivisionVertexEquiv : X.subdivision.triangulation.ι ≃ Face X.triangulation.K :=
  -- The vertex type of the triangulation of `X.subdivision` is that of the barycentric
  -- subdivision by definition.
  X.triangulation.K.coordBarycentricSubdivisionVertexEquiv.symm

/-- A vertex of the subdivision of `X` is the barycenter of its face. -/
@[simp]
theorem subdivisionVertexEquiv_symm_apply_val (σ : Face X.triangulation.K) :
    Vertex.val (X.subdivisionVertexEquiv.symm σ) = X.triangulation.K.coordFaceBarycenter σ :=
  -- `X.subdivisionVertexEquiv` is the inverse of this bijection by definition.
  X.triangulation.K.coordBarycentricSubdivisionVertexEquiv_apply_val σ

/-- A vertex of the subdivision of `X`, as a point of the coordinate space, is the barycenter of
its face. -/
@[simp]
theorem coordFaceBarycenter_subdivisionVertexEquiv (v : X.subdivision.triangulation.ι) :
    X.triangulation.K.coordFaceBarycenter (X.subdivisionVertexEquiv v) = Vertex.val v := by
  rw [← subdivisionVertexEquiv_symm_apply_val, Equiv.symm_apply_apply]

/-- The order of the vertices of the subdivision of `X` is the order dual of a linear extension
of inclusion of their faces. -/
theorem subdivision_le_iff {v w : X.subdivision.triangulation.ι} :
    v ≤ w ↔ toLinearExtension (X.subdivisionVertexEquiv w) ≤
      toLinearExtension (X.subdivisionVertexEquiv v) :=
  Iff.rfl

/-- The strict order of the vertices of the subdivision of `X` is the order dual of a linear
extension of inclusion of their faces. -/
theorem subdivision_lt_iff {v w : X.subdivision.triangulation.ι} :
    v < w ↔ toLinearExtension (X.subdivisionVertexEquiv w) <
      toLinearExtension (X.subdivisionVertexEquiv v) :=
  Iff.rfl

/-- A finite set of vertices of the subdivision of a cell `X` is a simplex exactly when it is
nonempty and its faces form a chain under inclusion. -/
theorem mem_subdivision_triangulation_K_iff {σ : Finset X.subdivision.triangulation.ι} :
    σ ∈ X.subdivision.triangulation.K ↔
      σ.Nonempty ∧
        IsChain (· ≤ ·) (X.subdivisionVertexEquiv '' (σ : Set X.subdivision.triangulation.ι)) :=
  -- The complex of the triangulation of `X.subdivision` is the vertex scheme of the barycentric
  -- subdivision, and `X.subdivisionVertexEquiv` the inverse of its bijection, by definition.
  mem_vertexScheme_coordBarycentricSubdivision_iff

/-- The vertices of the subdivision of a cell `X` given by a finite set of faces of the
triangulation of `X` form a simplex exactly when the set is nonempty and a chain under
inclusion. -/
theorem map_subdivisionVertexEquiv_symm_mem_subdivision_triangulation_K_iff
    {ρ : Finset (Face X.triangulation.K)} :
    ρ.map X.subdivisionVertexEquiv.symm.toEmbedding ∈ X.subdivision.triangulation.K ↔
      ρ.Nonempty ∧ IsChain (· ≤ ·) (ρ : Set (Face X.triangulation.K)) := by
  rw [mem_subdivision_triangulation_K_iff, Finset.map_nonempty, Finset.coe_map,
    Equiv.coe_toEmbedding, Equiv.image_symm_image]

/-- The **rank** of a vertex of the subdivision of a cell `X`: the dimension of the face of the
triangulation of `X` whose barycenter it is. -/
def subdivisionRank (v : X.subdivision.triangulation.ι) : ℕ :=
  (X.subdivisionVertexEquiv v).val.card - 1

theorem subdivisionRank_def (v : X.subdivision.triangulation.ι) :
    X.subdivisionRank v = (X.subdivisionVertexEquiv v).val.card - 1 :=
  (rfl)

/-- The rank of the vertex of the subdivision of `X` given by a face is the dimension of the
face. -/
@[simp]
theorem subdivisionRank_symm_apply (σ : Face X.triangulation.K) :
    X.subdivisionRank (X.subdivisionVertexEquiv.symm σ) = σ.val.card - 1 := by
  rw [subdivisionRank_def, Equiv.apply_symm_apply]

/-- **The faces of the vertices of a simplex of the subdivision strictly decrease.** On every
simplex of the triangulation of the subdivision of a cell, the face whose barycenter a vertex is
strictly decreases along the order of the vertices. -/
theorem strictAntiOn_subdivisionVertexEquiv {σ : Finset X.subdivision.triangulation.ι}
    (hσ : σ ∈ X.subdivision.triangulation.K) : StrictAntiOn X.subdivisionVertexEquiv σ := by
  intro v hv w hw hvw
  have hch := (X.mem_subdivision_triangulation_K_iff.mp hσ).2
  have hne : X.subdivisionVertexEquiv v ≠ X.subdivisionVertexEquiv w :=
    X.subdivisionVertexEquiv.injective.ne hvw.ne
  rcases hch ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ hne with hle | hle
  · exact absurd (toLinearExtension.monotone hle) (not_le.mpr (X.subdivision_lt_iff.mp hvw))
  · exact lt_of_le_of_ne hle hne.symm

/-- **The vertices of a simplex of the subdivision are ordered by decreasing rank.** On every
simplex of the triangulation of the subdivision of a cell, the rank of the vertices is strictly
decreasing. -/
theorem strictAntiOn_subdivisionRank {σ : Finset X.subdivision.triangulation.ι}
    (hσ : σ ∈ X.subdivision.triangulation.K) : StrictAntiOn X.subdivisionRank σ := by
  intro v hv w hw hvw
  have hcard := Finset.card_strictMono
    (face_lt_iff.mp (X.strictAntiOn_subdivisionVertexEquiv hσ hv hw hvw))
  have hpos := (X.triangulation.K.isRelLowerSet_faces
    (X.subdivisionVertexEquiv w).property).1.card_pos
  rw [subdivisionRank_def, subdivisionRank_def]
  omega

/-- On a simplex of the triangulation of the subdivision of a cell, a vertex comes before another
exactly when its rank is larger. -/
theorem subdivision_lt_iff_subdivisionRank_lt {σ : Finset X.subdivision.triangulation.ι}
    (hσ : σ ∈ X.subdivision.triangulation.K) {v w : X.subdivision.triangulation.ι} (hv : v ∈ σ)
    (hw : w ∈ σ) : v < w ↔ X.subdivisionRank w < X.subdivisionRank v :=
  ((X.strictAntiOn_subdivisionRank hσ).lt_iff_gt hw hv).symm

/-- **A map into the subdivision that keeps a rank is strictly monotone.** Let `φ` map a set `s`
of a preorder into a simplex `τ` of the subdivision of a cell `X`, and let `r` be strictly
decreasing on `s` with `X.subdivisionRank (φ v) = r v` on `s`. Then `φ` is strictly monotone on
`s`, since on `τ` the vertices are ordered by decreasing rank. -/
theorem strictMonoOn_of_subdivisionRank_eq {α : Type*} [Preorder α] {s : Set α} {r : α → ℕ}
    (hr : StrictAntiOn r s) {φ : α → X.subdivision.triangulation.ι}
    (hφ : ∀ v ∈ s, X.subdivisionRank (φ v) = r v) {τ : Finset X.subdivision.triangulation.ι}
    (hτ : τ ∈ X.subdivision.triangulation.K) (hsτ : Set.MapsTo φ s τ) : StrictMonoOn φ s :=
  fun v hv w hw hvw => by
    rw [X.subdivision_lt_iff_subdivisionRank_lt hτ (hsτ hv) (hsτ hw), hφ v hv, hφ w hw]
    exact hr hv hw hvw

/-! ### Isomorphisms of the subdivisions -/

namespace Iso

variable {X} {Y : PLCell.{u}} (f : X ⟶ Y)

/-- The **isomorphism of the subdivisions** given by an isomorphism of cells `f : X ⟶ Y`: `f`
read through the isomorphisms `subdivisionIso` of `X` and `Y` with their subdivisions, so that it
maps a point to its image under `f`
(`SymplecticGeometry.PLCell.Iso.subdivision_apply_subdivisionIso`). -/
def subdivision : X.subdivision ⟶ Y.subdivision :=
  inv X.subdivisionIso ≫ f ≫ Y.subdivisionIso

theorem subdivision_def : subdivision f = inv X.subdivisionIso ≫ f ≫ Y.subdivisionIso :=
  (rfl)

/-- The isomorphism of the subdivisions given by `f` is `f` read through the isomorphisms
`subdivisionIso`. -/
@[reassoc]
theorem subdivisionIso_comp_subdivision :
    X.subdivisionIso ≫ subdivision f = f ≫ Y.subdivisionIso := by
  rw [subdivision_def, IsIso.hom_inv_id_assoc]

/-- The isomorphism of the subdivisions given by `f` maps a point to its image under `f`, read
through the isomorphisms `subdivisionIso`, which are the identity on points. -/
theorem subdivision_apply_subdivisionIso (x : X) :
    subdivision f (X.subdivisionIso x) = Y.subdivisionIso (f x) := by
  rw [← ConcreteCategory.comp_apply, subdivisionIso_comp_subdivision, ConcreteCategory.comp_apply]

/-- The isomorphism of the subdivisions given by `f` maps a point to its image under `f`. -/
@[simp]
theorem subdivision_apply (x : X) :
    -- The point is taken in the carrier of `X` and the coercion in that of `X.subdivision`, the
    -- form that `simp` meets after `subdivisionIso_apply`, so that it matches there.
    @DFunLike.coe _ X.subdivision _ _ (ConcreteCategory.hom (subdivision f)) x = f x := by
  have h := subdivision_apply_subdivisionIso f x
  rwa [subdivisionIso_apply, subdivisionIso_apply] at h

/-- The isomorphism of the subdivisions given by `f` maps a point of the subdivision to its image
under `f`. -/
theorem subdivision_apply_of_subdivision (x : X.subdivision) :
    -- The point is in the carrier of `X.subdivision`, the type that `subdivision f` takes, and
    -- the coercion on the right is pinned to the carrier of `X`, as in `inv_subdivisionIso_apply`,
    -- so that `rw` matches it where it does not match `subdivision_apply`. It is not `@[simp]`:
    -- `simp` already rewrites its left side by `subdivision_apply`.
    subdivision f x = @DFunLike.coe _ X _ _ (ConcreteCategory.hom f) x :=
  subdivision_apply f x

/-- The identity of a cell gives the identity of its subdivision. -/
@[simp]
theorem subdivision_id : subdivision (𝟙 X) = 𝟙 X.subdivision := by
  simp [subdivision_def]

/-- The isomorphism of the subdivisions given by a composite is the composite of those given by
its factors. -/
@[reassoc]
theorem subdivision_comp {Z : PLCell.{u}} (g : Y ⟶ Z) :
    subdivision (f ≫ g) = subdivision f ≫ subdivision g := by
  simp [subdivision_def]

section VertexEquiv

variable (e : X.triangulation.ι ≃ Y.triangulation.ι)
  (he : X.triangulation.Realizes Y.triangulation e f)

/-- The **equivalence of the vertices of the subdivisions** given by an equivalence of vertices
`e` that realizes an isomorphism of cells `f`: the vertex of the subdivision of `X` at the
barycenter of a face `σ` goes to the vertex of the subdivision of `Y` at the barycenter of
`e '' σ` (`SymplecticGeometry.PLCell.Iso.faceOrderIso`). -/
def subdivisionVertexEquiv : X.subdivision.triangulation.ι ≃ Y.subdivision.triangulation.ι :=
  X.subdivisionVertexEquiv.trans
    ((faceOrderIso f e he).toEquiv.trans Y.subdivisionVertexEquiv.symm)

/-- The face of the image of a vertex under `subdivisionVertexEquiv f e he` is the image of its
face under `faceOrderIso f e he`. -/
@[simp]
theorem subdivisionVertexEquiv_subdivisionVertexEquiv (v : X.subdivision.triangulation.ι) :
    Y.subdivisionVertexEquiv (subdivisionVertexEquiv f e he v) =
      faceOrderIso f e he (X.subdivisionVertexEquiv v) := by
  simp [subdivisionVertexEquiv]

/-- The equivalence `subdivisionVertexEquiv f e he` keeps the rank of a vertex. -/
@[simp]
theorem subdivisionRank_subdivisionVertexEquiv (v : X.subdivision.triangulation.ι) :
    Y.subdivisionRank (subdivisionVertexEquiv f e he v) = X.subdivisionRank v := by
  rw [subdivisionRank_def, subdivisionRank_def, subdivisionVertexEquiv_subdivisionVertexEquiv,
    card_faceOrderIso_apply_val]

/-- In coordinates, the equivalence `subdivisionVertexEquiv f e he` is the linear map
`LinearEquiv.funCongrLeft` along `e`: the barycenter of a face `σ` goes to that of `e '' σ`. -/
theorem subdivisionVertexEquiv_apply_val (v : X.subdivision.triangulation.ι) :
    Vertex.val (subdivisionVertexEquiv f e he v) =
      LinearEquiv.funCongrLeft ℝ ℝ e.symm (Vertex.val v) := by
  classical
  rw [← coordFaceBarycenter_subdivisionVertexEquiv, subdivisionVertexEquiv_subdivisionVertexEquiv,
    faceOrderIso_def, ← funCongrLeft_coordFaceBarycenter,
    coordFaceBarycenter_subdivisionVertexEquiv]

/-- If an equivalence of vertices `e` realizes an isomorphism of cells `f`, the barycentric
coordinates of the image under `subdivision f` of a point of the subdivision of `X` are those of the
point, pushed forward along `subdivisionVertexEquiv f e he`. This is the pointwise form of
`realizes_subdivision`. -/
theorem e_symm_subdivision_apply_val (x : X.subdivision) :
    (Y.subdivision.triangulation.e.symm (subdivision f x)).val =
      Finsupp.mapDomain (subdivisionVertexEquiv f e he)
        (X.subdivision.triangulation.e.symm x).val := by
  classical
  set Φ := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have h := (Geometry.SimplicialComplex.map_eq_mapAffineEquiv (e := Φ.toAffineEquiv)
    (hf := Φ.toAffineEquiv.injective.injOn)
    (haff := fun _ _ => ⟨Φ.toAffineEquiv.toAffineMap, fun _ _ => rfl⟩)).trans
    (mapAffineEquiv_funCongrLeft_coordBarycentricSubdivision (map_triangulation_K_eq f e he))
  have hf : ∀ x, Φ.toAffineEquiv (X.triangulation.coord x) = Y.triangulation.coord (f x) :=
    fun x => by
      ext w
      rw [LinearEquiv.coe_toAffineEquiv, LinearEquiv.funCongrLeft_apply,
        OrderedTriangulation.coord_apply, OrderedTriangulation.coord_apply,
        OrderedTriangulation.realizes_iff.mp he, Finsupp.mapDomain_equiv_apply]
      rfl
  have hc := OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_vertexEquivOfMapEq
    (r := X.subdivisionRetriangulation) (r' := Y.subdivisionRetriangulation) h hf
  have hv := OrderedTriangulation.PLHomeomorph.e_symm_ofVertexEquiv_apply_val
    (s := X.subdivisionRetriangulation.toOrderedTriangulation)
    (t := Y.subdivisionRetriangulation.toOrderedTriangulation)
    (OrderedTriangulation.Retriangulation.vertexEquivOfMapEq h)
    (OrderedTriangulation.Retriangulation.map_vertexEquivOfMapEq h) x
  rw [hc] at hv
  have hg : ⇑(subdivisionVertexEquiv f e he) =
      OrderedTriangulation.Retriangulation.vertexEquivOfMapEq h := funext fun v =>
    Vertex.ext ((subdivisionVertexEquiv_apply_val f e he v).trans
      (OrderedTriangulation.Retriangulation.vertexEquivOfMapEq_apply_val h v).symm)
  rw [subdivision_apply_of_subdivision, hg]
  exact hv

/-- **The isomorphism of the subdivisions is realized by the equivalence of their vertices.** If
an equivalence of vertices `e` realizes an isomorphism of cells `f`, the equivalence
`subdivisionVertexEquiv f e he` realizes `subdivision f`. -/
theorem realizes_subdivision :
    X.subdivision.triangulation.Realizes Y.subdivision.triangulation
      (subdivisionVertexEquiv f e he) (subdivision f) :=
  OrderedTriangulation.realizes_iff.mpr (e_symm_subdivision_apply_val f e he)

/-- The equivalence `subdivisionVertexEquiv f e he` maps a set of vertices of the subdivision of
`X` to a simplex of the subdivision of `Y` exactly when the set is a simplex. -/
theorem map_subdivisionVertexEquiv_mem_subdivision_triangulation_K_iff
    {σ : Finset X.subdivision.triangulation.ι} :
    σ.map (subdivisionVertexEquiv f e he).toEmbedding ∈
        Y.subdivision.triangulation.K.toPreAbstractSimplicialComplex ↔
      σ ∈ X.subdivision.triangulation.K.toPreAbstractSimplicialComplex :=
  map_mem_triangulation_K_iff (subdivision f) (realizes_subdivision f e he)

/-- **The equivalence of the vertices of the subdivisions is strictly monotone on faces.** On
every simplex of the subdivision of `X`, the equivalence `subdivisionVertexEquiv f e he` is
strictly monotone: it keeps the rank, and on a simplex the order is that of decreasing rank. -/
theorem strictMonoOn_subdivisionVertexEquiv {σ : Finset X.subdivision.triangulation.ι}
    (hσ : σ ∈ X.subdivision.triangulation.K) :
    StrictMonoOn (subdivisionVertexEquiv f e he) σ :=
  Y.strictMonoOn_of_subdivisionRank_eq (X.strictAntiOn_subdivisionRank hσ)
    (fun v _ => subdivisionRank_subdivisionVertexEquiv f e he v)
    ((map_subdivisionVertexEquiv_mem_subdivision_triangulation_K_iff f e he).mpr hσ)
    fun _ hv => Finset.mem_map_of_mem (subdivisionVertexEquiv f e he).toEmbedding hv

end VertexEquiv

end Iso

/-! ### The subcomplexes of the subdivision -/

/-- A finite set of vertices of the subdivision of a cell `X` lies in the subcomplex of a stratum
`t` exactly when it is a simplex of the subdivision whose vertices are the barycenters of faces of
the subcomplex of `t` in `X`. -/
theorem mem_subdivision_subcomplex_iff {t : X.Idx}
    {σ : Finset X.subdivision.triangulation.ι} :
    σ ∈ X.subdivision.subcomplex t ↔ σ ∈ X.subdivision.triangulation.K ∧
      ∀ v ∈ σ, (X.subdivisionVertexEquiv v).val ∈ X.subcomplex t := by
  classical
  -- The subcomplex of `t` of `X.subdivision` is the stratum subcomplex of `t` of the
  -- retriangulation, and its complex the vertex scheme of the barycentric subdivision, by
  -- definition.
  refine (mem_stratumSubcomplex_iff (r := X.subdivisionRetriangulation) (s := t)
    (σ := σ)).trans ?_
  rw [stratumComplex_def]
  refine and_congr (Vertex.mem_vertexScheme_iff (σ := σ)).symm Iff.rfl |>.trans
    (and_congr_right fun hσ => ?_)
  obtain ⟨-, hch⟩ := X.mem_subdivision_triangulation_K_iff.mp hσ
  have himg : ((σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Finset _) :
      Set (X.triangulation.ι → ℝ)) = X.triangulation.K.coordFaceBarycenter ''
        ((σ.image X.subdivisionVertexEquiv : Finset _) : Set (Face X.triangulation.K)) := by
    refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      exact ⟨_, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv),
        X.coordFaceBarycenter_subdivisionVertexEquiv v⟩
    · rintro ⟨_, hρ, rfl⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hρ)
      exact Finset.mem_map.mpr ⟨v, hv, (X.coordFaceBarycenter_subdivisionVertexEquiv v).symm⟩
  rw [himg, convexHull_image_coordFaceBarycenter_subset_space_coordSubcomplex_iff
    (by rwa [Finset.coe_image]), Finset.forall_mem_image]

/-- A vertex of the subdivision of a cell `X` is a vertex of the subcomplex of a stratum `t`
exactly when its face is a face of the subcomplex of `t` in `X`. -/
theorem mem_vertices_subdivision_subcomplex_iff {t : X.Idx}
    {v : X.subdivision.triangulation.ι} :
    v ∈ (X.subdivision.subcomplex t).vertices ↔
      (X.subdivisionVertexEquiv v).val ∈ X.subcomplex t := by
  rw [PreAbstractSimplicialComplex.mem_vertices, mem_subdivision_subcomplex_iff,
    mem_subdivision_triangulation_K_iff, Finset.coe_singleton, Set.image_singleton]
  simp [IsChain.singleton]

/-! ### The subdivision is chain-stratified -/

/-- In the PL triangulation of a cell `X` by its barycentric subdivision, the stratum of a vertex
lies below `t` exactly when its face, of which it is the barycenter, lies in the subcomplex of `t`
in `X`. -/
theorem vertexStratum_ofRetriangulation_subdivisionRetriangulation_le_iff
    {v : X.subdivision.triangulation.ι} {t : X.Idx} :
    (PLTriangulation.ofRetriangulation X.subdivisionRetriangulation).vertexStratum v ≤ t ↔
      (X.subdivisionVertexEquiv v).val ∈ X.subcomplex t := by
  rw [OrderedTriangulation.StratifiedPLTriangulation.vertexStratum_le_iff,
    PLTriangulation.ofRetriangulation_subcomplex, ← subdivision_subcomplex,
    ← PreAbstractSimplicialComplex.mem_vertices, mem_vertices_subdivision_subcomplex_iff]

/-- **The barycentric subdivision of a cell is chain-stratified.** The PL triangulation of a cell
`X` by the barycentric subdivision of its triangulation is chain-stratified: the faces of the
vertices of a simplex of the subdivision form a chain, so their strata do too, and the simplex lies
in the subcomplex of the stratum of the vertex whose face is the largest. -/
theorem isChainStratified_subdivision :
    (PLTriangulation.ofRetriangulation X.subdivisionRetriangulation).IsChainStratified := by
  set T := PLTriangulation.ofRetriangulation X.subdivisionRetriangulation
  -- The face of each vertex lies in the subcomplex of the stratum of that vertex.
  have hmem (w : X.subdivision.triangulation.ι) :
      (X.subdivisionVertexEquiv w).val ∈ X.subcomplex (T.vertexStratum w) :=
    X.vertexStratum_ofRetriangulation_subdivisionRetriangulation_le_iff.mp le_rfl
  have hle {v w : X.subdivision.triangulation.ι}
      (hvw : X.subdivisionVertexEquiv v ≤ X.subdivisionVertexEquiv w) :
      (X.subdivisionVertexEquiv v).val ∈ X.subcomplex (T.vertexStratum w) :=
    ((X.subcomplex _).isRelLowerSet_faces (hmem w)).2 hvw
      (X.triangulation.K.isRelLowerSet_faces (X.subdivisionVertexEquiv v).property).1
  rw [OrderedTriangulation.StratifiedPLTriangulation.isChainStratified_iff_exists_mem_subcomplex]
  intro σ hσ
  have hanti := (X.strictAntiOn_subdivisionVertexEquiv hσ).antitoneOn
  have hne := (X.mem_subdivision_triangulation_K_iff.mp hσ).1
  refine ⟨σ.min' hne, σ.min'_mem hne, ?_⟩
  rw [PLTriangulation.ofRetriangulation_subcomplex, ← subdivision_subcomplex,
    mem_subdivision_subcomplex_iff]
  exact ⟨hσ, fun v hv => hle (hanti (σ.min'_mem hne) hv (σ.min'_le v hv))⟩

/-! ### The vertices of a face of the subdivision -/

section Face

variable (s : X.Idx)

/-- The vertices of the face at `s` of the subdivision of a cell `X` are those of the subdivision
of the face of `X` at `s`. A vertex on the left is the barycenter of a face `σ` of the subcomplex
of `s` in `X`, and goes to the barycenter of `σ` read on the vertices of the face of `X` at `s`
(`SymplecticGeometry.PLCell.faceSubcomplexOrderIso`). -/
def subdivisionFaceVertexEquiv :
    (X.subdivision.face s).triangulation.ι ≃ (X.face s).subdivision.triangulation.ι :=
  -- The vertex type of the face of `X.subdivision` is the subtype of the vertices of the
  -- subcomplex of `s`, by definition.
  ((X.subdivisionVertexEquiv.subtypeEquiv fun _ => X.mem_vertices_subdivision_subcomplex_iff).trans
    (X.faceSubcomplexOrderIso s).symm.toEquiv).trans (X.face s).subdivisionVertexEquiv.symm

variable {X s}

/-- The image of a vertex `v` under `subdivisionFaceVertexEquiv` is the vertex of the subdivision
of the face of `X` at `s` whose face, read on the vertices of `X` along `faceSubcomplexOrderIso`,
is the face of `v` as a vertex of the subdivision of `X`. -/
theorem subdivisionFaceVertexEquiv_apply (v : (X.subdivision.face s).triangulation.ι) :
    X.subdivisionFaceVertexEquiv s v = (X.face s).subdivisionVertexEquiv.symm
      ((X.faceSubcomplexOrderIso s).symm
        ⟨X.subdivisionVertexEquiv v.val,
          X.mem_vertices_subdivision_subcomplex_iff.mp v.property⟩) :=
  -- The vertex type of the face of `X.subdivision` is a subtype by definition, and `v.val` is
  -- `X.subdivision.faceVertexEmb s v` (`faceVertexEmb_apply`), whose body is not exposed.
  (rfl)

/-- The face of the image of a vertex under `subdivisionFaceVertexEquiv`, read on the vertices of
`X` along `faceSubcomplexOrderIso`, is the face of the vertex. -/
theorem faceSubcomplexOrderIso_subdivisionVertexEquiv_subdivisionFaceVertexEquiv
    (v : (X.subdivision.face s).triangulation.ι) :
    (X.faceSubcomplexOrderIso s
        ((X.face s).subdivisionVertexEquiv (X.subdivisionFaceVertexEquiv s v))).val =
      X.subdivisionVertexEquiv (X.subdivision.faceVertexEmb s v) := by
  rw [subdivisionFaceVertexEquiv_apply, Equiv.apply_symm_apply, OrderIso.apply_symm_apply,
    faceVertexEmb_apply]

/-- The face of the image of a vertex under `subdivisionFaceVertexEquiv`, read on the vertices of
`X`, is the face of the vertex. -/
@[simp]
theorem map_subdivisionVertexEquiv_subdivisionFaceVertexEquiv
    (v : (X.subdivision.face s).triangulation.ι) :
    ((X.face s).subdivisionVertexEquiv (X.subdivisionFaceVertexEquiv s v)).val.map
        (X.faceVertexEmb s) =
      (X.subdivisionVertexEquiv (X.subdivision.faceVertexEmb s v)).val := by
  rw [← coe_coe_faceSubcomplexOrderIso_apply,
    faceSubcomplexOrderIso_subdivisionVertexEquiv_subdivisionFaceVertexEquiv]

/-- The vertex `subdivisionFaceVertexEquiv s v`, as a point of the coordinate space of the face of
`X` at `s`, is the vertex `v` of the subdivision of `X`, with its coordinates restricted to the
vertices of the face. -/
theorem subdivisionFaceVertexEquiv_apply_val (v : (X.subdivision.face s).triangulation.ι) :
    Vertex.val (X.subdivisionFaceVertexEquiv s v) =
      Vertex.val (X.subdivision.faceVertexEmb s v) ∘ X.faceVertexEmb s := by
  rw [← coordFaceBarycenter_subdivisionVertexEquiv,
    ← coordFaceBarycenter_subdivisionVertexEquiv]
  exact (coordFaceBarycenter_comp_of_val_eq_map _
    (map_subdivisionVertexEquiv_subdivisionFaceVertexEquiv v).symm).symm

/-- The equivalence `subdivisionFaceVertexEquiv` keeps the rank of a vertex. -/
@[simp]
theorem subdivisionRank_subdivisionFaceVertexEquiv
    (v : (X.subdivision.face s).triangulation.ι) :
    (X.face s).subdivisionRank (X.subdivisionFaceVertexEquiv s v) =
      X.subdivisionRank (X.subdivision.faceVertexEmb s v) := by
  rw [subdivisionRank_def, subdivisionRank_def, ← Finset.card_map (X.faceVertexEmb s),
    map_subdivisionVertexEquiv_subdivisionFaceVertexEquiv]

/-- The equivalence `subdivisionFaceVertexEquiv` maps a finite set of vertices into the subcomplex
of a stratum `t` of the subdivision of the face of `X` at `s` exactly when the set lies in the
subcomplex of `t` of the face of the subdivision of `X` at `s`. -/
theorem map_subdivisionFaceVertexEquiv_mem_subcomplex_iff
    (t : (X.face s).Idx) (σ : Finset (X.subdivision.face s).triangulation.ι) :
    σ.map (X.subdivisionFaceVertexEquiv s).toEmbedding ∈ (X.face s).subdivision.subcomplex t ↔
      σ ∈ (X.subdivision.face s).subcomplex t := by
  -- Read on the faces of `X`, both sides say that the faces of the vertices of `σ` form a
  -- nonempty chain of faces of the subcomplex of `t` in `X`.
  let φ : Face (X.face s).triangulation.K ↪o Face X.triangulation.K :=
    (X.faceSubcomplexOrderIso s).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have himg : X.subdivisionVertexEquiv ''
      ((σ.map (X.subdivision.faceVertexEmb s) : Finset _) : Set X.subdivision.triangulation.ι) =
      φ '' ((X.face s).subdivisionVertexEquiv ''
        ((σ.map (X.subdivisionFaceVertexEquiv s).toEmbedding : Finset _) :
          Set (X.face s).subdivision.triangulation.ι)) := by
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, ← Set.image_comp]
    exact Set.image_congr fun v _ =>
      (faceSubcomplexOrderIso_subdivisionVertexEquiv_subdivisionFaceVertexEquiv v).symm
  refine ((X.face s).mem_subdivision_subcomplex_iff (t := t)).trans (Iff.trans ?_
    ((mem_face_subcomplex_iff (X := X.subdivision) (s := s) t σ).trans
      (X.mem_subdivision_subcomplex_iff (t := t.val))).symm)
  rw [mem_subdivision_triangulation_K_iff, mem_subdivision_triangulation_K_iff, himg,
    IsChain.image_embedding_iff, Finset.map_nonempty, Finset.map_nonempty]
  refine and_congr_right fun _ => ?_
  simp only [Finset.forall_mem_map, Equiv.coe_toEmbedding, mem_face_subcomplex_iff,
    map_subdivisionVertexEquiv_subdivisionFaceVertexEquiv]

/-- The equivalence `subdivisionFaceVertexEquiv` is strictly monotone on every face of the
triangulation of the face of the subdivision of `X` at `s`: on both sides the vertices of a face
are ordered by decreasing rank, which the equivalence keeps. -/
theorem strictMonoOn_subdivisionFaceVertexEquiv
    {σ : Finset (X.subdivision.face s).triangulation.ι}
    (hσ : σ ∈ (X.subdivision.face s).triangulation.K) :
    StrictMonoOn (X.subdivisionFaceVertexEquiv s) σ := by
  have hσ' : σ.map (X.subdivision.faceVertexEmb s) ∈ X.subdivision.triangulation.K :=
    X.subdivision.subcomplex_le s ((mem_face_triangulation_K_iff _).mp hσ)
  have hτ : σ.map (X.subdivisionFaceVertexEquiv s).toEmbedding ∈
      (X.face s).subdivision.triangulation.K :=
    (X.face s).subdivision.subcomplex_le _ ((map_subdivisionFaceVertexEquiv_mem_subcomplex_iff ⊤
      σ).mpr ((X.subdivision.face s).subcomplex_top.ge hσ))
  exact (X.face s).strictMonoOn_of_subdivisionRank_eq
    ((X.strictAntiOn_subdivisionRank hσ').comp_strictMonoOn
      (X.subdivision.strictMono_faceVertexEmb.strictMonoOn _)
      fun _ hv => Finset.mem_map_of_mem (X.subdivision.faceVertexEmb s) hv)
    (fun v _ => subdivisionRank_subdivisionFaceVertexEquiv v) hτ
    fun _ hv => Finset.mem_map_of_mem (X.subdivisionFaceVertexEquiv s).toEmbedding hv

/-! ### The face of the subdivision is the subdivision of the face -/

variable (X s)

/-- The **isomorphism of cells from the face at `s` of the subdivision of `X` to the subdivision
of the face of `X` at `s`**, given by the equivalence of vertices `subdivisionFaceVertexEquiv s`
and the identity of the strata: in barycentric coordinates it pushes the weights forward along
that equivalence (`SymplecticGeometry.PLCell.e_symm_subdivisionFaceIso_apply_val`). Its map of
points is the identity of the closed stratum of `s`
(`SymplecticGeometry.PLCell.subdivisionFaceIso_apply_coe`). -/
def subdivisionFaceIso : X.subdivision.face s ⟶ (X.face s).subdivision :=
  Iso.ofVertexEquiv (X.subdivisionFaceVertexEquiv s) (OrderIso.refl (X.face s).Idx)
    -- The strata of both cells are `Iic s`; `X` and `s` are given, since `s : X.Idx` also has
    -- the type `X.subdivision.Idx`, and unification would otherwise take `X.subdivision` for `X`.
    (fun t σ => map_subdivisionFaceVertexEquiv_mem_subcomplex_iff (X := X) (s := s) t σ)

theorem subdivisionFaceIso_def :
    X.subdivisionFaceIso s =
      Iso.ofVertexEquiv (X.subdivisionFaceVertexEquiv s) (OrderIso.refl (X.face s).Idx)
        (fun t σ => map_subdivisionFaceVertexEquiv_mem_subcomplex_iff (X := X) (s := s) t σ) :=
  (rfl)

/-- The isomorphism `subdivisionFaceIso X s` maps the stratum of index `t` to that of index
`t`. -/
@[simp]
theorem subdivisionFaceIso_idxIso :
    (X.subdivisionFaceIso s).idxIso = OrderIso.refl (X.face s).Idx :=
  Iso.ofVertexEquiv_idxIso _ _ _

variable {X s}

/-- The isomorphism `subdivisionFaceIso X s` pushes barycentric coordinates forward along the
equivalence of vertices `subdivisionFaceVertexEquiv s`. This is the pointwise form of
`SymplecticGeometry.PLCell.realizes_subdivisionFaceIso`. -/
theorem e_symm_subdivisionFaceIso_apply_val (x : X.subdivision.face s) :
    ((X.face s).subdivision.triangulation.e.symm (X.subdivisionFaceIso s x)).val =
      Finsupp.mapDomain (X.subdivisionFaceVertexEquiv s)
        ((X.subdivision.face s).triangulation.e.symm x).val :=
  Iso.e_symm_ofVertexEquiv_apply_val (X := X.subdivision.face s) (Y := (X.face s).subdivision)
    _ _ _ x

/-- **The isomorphism from the face of the subdivision to the subdivision of the face is realized
by the equivalence of their vertices** `subdivisionFaceVertexEquiv s`. -/
theorem realizes_subdivisionFaceIso :
    (X.subdivision.face s).triangulation.Realizes (X.face s).subdivision.triangulation
      (X.subdivisionFaceVertexEquiv s) (X.subdivisionFaceIso s) :=
  OrderedTriangulation.realizes_iff.mpr e_symm_subdivisionFaceIso_apply_val

/-- **The isomorphism from the face of the subdivision to the subdivision of the face is the
identity on points.** Its coordinates in the subdivision of the face are those of the point in the
subdivision of `X`, restricted to the vertices of the face, so the two points have the same
barycentric coordinates in the face of `X`. -/
@[simp]
theorem subdivisionFaceIso_apply_coe (x : X.subdivision.face s) :
    (X.subdivisionFaceIso s x : X.face s).val = x.val := by
  let x' : X.face s := ⟨x.val, x.property⟩
  suffices h : (X.subdivisionFaceIso s x : X.face s) = x' from congrArg Subtype.val h
  apply (X.face s).triangulation.coord_injective
  -- Restriction of coordinates to the vertices of the face of `X` at `s`.
  let R := LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s)
  let c := ((X.subdivision.face s).triangulation.e.symm x).val
  have hv : Vertex.val ∘ X.subdivisionFaceVertexEquiv s =
      R ∘ Vertex.val ∘ X.subdivision.faceVertexEmb s :=
    funext subdivisionFaceVertexEquiv_apply_val
  -- The steps are equalities of terms, not `rw`: the face of `X.subdivision` is taken at
  -- `s : X.Idx`, which `rw` does not see as `X.subdivision.Idx`.
  calc (X.face s).triangulation.coord (X.subdivisionFaceIso s x)
      = Finsupp.linearCombination ℝ Vertex.val
          (Finsupp.mapDomain (X.subdivisionFaceVertexEquiv s) c) :=
        ((X.face s).subdivisionRetriangulation.coord_eq_linearCombination _).trans
          (congrArg _ (e_symm_subdivisionFaceIso_apply_val x))
    _ = Finsupp.linearCombination ℝ (R ∘ Vertex.val ∘ X.subdivision.faceVertexEmb s) c :=
        (Finsupp.linearCombination_mapDomain _ _ _).trans
          (congrArg (Finsupp.linearCombination ℝ · c) hv)
    _ = R (Finsupp.linearCombination ℝ Vertex.val
          (Finsupp.mapDomain (X.subdivision.faceVertexEmb s) c)) :=
        (Finsupp.apply_linearCombination _ _ _ _).symm.trans
          (congrArg R (Finsupp.linearCombination_mapDomain _ _ _).symm)
    _ = R (X.triangulation.coord x.val) :=
        congrArg R ((congrArg _ (face_e_symm_val (X := X.subdivision) x)).trans
          (X.subdivisionRetriangulation.coord_eq_linearCombination x.val).symm)
    _ = (X.face s).triangulation.coord x' := (face_coord x').symm

variable (X s)

/-- **The face of the subdivision isomorphism, followed by `subdivisionFaceIso`, is the
subdivision isomorphism of the face.** The isomorphism `eqToHom` between them identifies the face
of `X.subdivision` at `X.subdivisionIso.idxIso s` with the face at `s`. -/
theorem face_subdivisionIso_comp_subdivisionFaceIso :
    Iso.face X.subdivisionIso s ≫
        eqToHom (congrArg X.subdivision.face (subdivisionIso_idxIso_apply X s)) ≫
          X.subdivisionFaceIso s =
      (X.face s).subdivisionIso :=
  ConcreteCategory.hom_ext _ _ fun x => by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact Subtype.ext <| (subdivisionFaceIso_apply_coe _).trans <|
      (eqToHom_face_apply_coe (subdivisionIso_idxIso_apply X s) _).trans <|
        (Iso.face_apply_coe _ _ x).trans <| (subdivisionIso_apply X x.val).trans
          (congrArg Subtype.val (subdivisionIso_apply (X.face s) x)).symm

end Face

end PLCell

end SymplecticGeometry

end
