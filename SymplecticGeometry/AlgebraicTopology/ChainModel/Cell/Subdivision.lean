/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.ToPLCell
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.BarycentricSubdivision
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoVertex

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
Tau Ceti's `AbstractSimplicialComplex.orderedBarycentricSubdivision` orders the vertices by the
linear extension itself, so that there the rank increases along every simplex.

A set of vertices of the subdivision lies in the subcomplex of a stratum `t` exactly when it is a
simplex and the faces of its vertices lie in the subcomplex of `t` of `X`
(`SymplecticGeometry.PLCell.mem_subdivision_subcomplex_iff`). So the vertices of the face at `s` of
the subdivision are the barycenters of the faces of the subcomplex of `s`, and these are the faces
of the triangulation of the face of `X` at `s`: this is the equivalence of vertices
`SymplecticGeometry.PLCell.subdivisionFaceVertexEquiv` from the face of the subdivision to the
subdivision of the face. It keeps the rank, matches the subcomplexes of the strata on both sides,
and so is strictly monotone on every face.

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
* `SymplecticGeometry.PLCell.mem_subdivision_subcomplex_iff`: the subcomplex of a stratum of the
  subdivision holds the simplices the faces of whose vertices lie in the subcomplex of that stratum
  of the cell.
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
by definition. -/
@[expose]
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

/-- The barycentric coordinates of a point `x` of a cell `X` are the combination of the vertices
of the subdivision of `X`, as points of the coordinate space of `X`, with the barycentric
coordinates of `x` in the subdivision. -/
theorem coord_eq_linearCombination_subdivision (x : X) :
    X.triangulation.coord x =
      Finsupp.linearCombination ℝ Vertex.val (X.subdivision.triangulation.e.symm x).val := by
  conv_lhs => rw [← X.subdivision.triangulation.e.apply_symm_apply x]
  exact (X.subdivisionRetriangulation.coord_toOrderedTriangulation_e_apply _).trans
    (Vertex.realizationToAmbient_realizationHomeomorph _ _)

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

/-- **The vertices of a simplex of the subdivision are ordered by decreasing rank.** On every
simplex of the triangulation of the subdivision of a cell, the rank of the vertices is strictly
decreasing. -/
theorem strictAntiOn_subdivisionRank {σ : Finset X.subdivision.triangulation.ι}
    (hσ : σ ∈ X.subdivision.triangulation.K) : StrictAntiOn X.subdivisionRank σ := by
  intro v hv w hw hvw
  have hch := (X.mem_subdivision_triangulation_K_iff.mp hσ).2
  have hne : X.subdivisionVertexEquiv v ≠ X.subdivisionVertexEquiv w :=
    X.subdivisionVertexEquiv.injective.ne hvw.ne
  have hlt := X.subdivision_lt_iff.mp hvw
  rcases hch ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ hne with hle | hle
  · exact absurd (toLinearExtension.monotone hle) (not_le.mpr hlt)
  · have hcard := Finset.card_strictMono (face_lt_iff.mp (lt_of_le_of_ne hle hne.symm))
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

/-- The face of the image of a vertex under `subdivisionFaceVertexEquiv`, read on the vertices of
`X` along `faceSubcomplexOrderIso`, is the face of the vertex. -/
theorem faceSubcomplexOrderIso_subdivisionVertexEquiv_subdivisionFaceVertexEquiv
    (v : (X.subdivision.face s).triangulation.ι) :
    (X.faceSubcomplexOrderIso s
        ((X.face s).subdivisionVertexEquiv (X.subdivisionFaceVertexEquiv s v))).val =
      X.subdivisionVertexEquiv (X.subdivision.faceVertexEmb s v) := by
  -- `rw` finds no motive here: the face of `X.subdivision` is taken at `s : X.Idx`, which is
  -- `X.subdivision.Idx` only up to unfolding.
  erw [subdivisionFaceVertexEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
    RelIso.coe_fn_toEquiv, OrderIso.apply_symm_apply]
  exact congrArg X.subdivisionVertexEquiv (faceVertexEmb_apply v).symm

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
  intro v hv w hw hvw
  refine ((X.face s).subdivision_lt_iff_subdivisionRank_lt hτ
    (Finset.mem_map_of_mem (X.subdivisionFaceVertexEquiv s).toEmbedding hv)
    (Finset.mem_map_of_mem (X.subdivisionFaceVertexEquiv s).toEmbedding hw)).mpr ?_
  exact (subdivisionRank_subdivisionFaceVertexEquiv w).trans_lt
    (((X.subdivision_lt_iff_subdivisionRank_lt hσ' (Finset.mem_map_of_mem _ hv)
      (Finset.mem_map_of_mem _ hw)).mp (X.subdivision.strictMono_faceVertexEmb hvw)).trans_eq
      (subdivisionRank_subdivisionFaceVertexEquiv v).symm)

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

/-- The isomorphism `subdivisionFaceIso X s` maps the stratum of index `t` to that of index
`t`. -/
@[simp]
theorem subdivisionFaceIso_idxIso :
    (X.subdivisionFaceIso s).idxIso = OrderIso.refl (X.face s).Idx :=
  Iso.ofVertexEquiv_idxIso _ _ _

variable {X s}

/-- The isomorphism `subdivisionFaceIso X s` is realized by the equivalence of vertices
`subdivisionFaceVertexEquiv s`: it pushes barycentric coordinates forward along it. -/
theorem e_symm_subdivisionFaceIso_apply_val (x : X.subdivision.face s) :
    ((X.face s).subdivision.triangulation.e.symm (X.subdivisionFaceIso s x)).val =
      Finsupp.mapDomain (X.subdivisionFaceVertexEquiv s)
        ((X.subdivision.face s).triangulation.e.symm x).val :=
  Iso.e_symm_ofVertexEquiv_apply_val (X := X.subdivision.face s) (Y := (X.face s).subdivision)
    _ _ _ x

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
        (coord_eq_linearCombination_subdivision (X.face s) _).trans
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
          (coord_eq_linearCombination_subdivision X x.val).symm)
    _ = (X.face s).triangulation.coord x' := (face_coord x').symm

variable (X s)

/-- The isomorphism from `X` to its subdivision maps the stratum of index `s` to that of index
`s`. -/
theorem subdivisionIso_idxIso_apply : X.subdivisionIso.idxIso s = s := by
  rw [subdivisionIso_idxIso]
  -- `OrderIso.refl_apply` does not apply: `X.subdivision.Idx` is `X.Idx` only up to unfolding.
  rfl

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
