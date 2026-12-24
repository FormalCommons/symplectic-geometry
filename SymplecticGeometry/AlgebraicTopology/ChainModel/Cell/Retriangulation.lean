/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import SymplecticGeometry.Topology.PL.Triangulation.Retriangulation
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.LinearAlgebra.ExtendByZero
public import Mathlib.LinearAlgebra.Pi
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Restrict
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Geometric
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.IsPseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.Map

/-!
# Retriangulations of a cell compatible with its strata

A retriangulation `r` of the triangulation of a cell `X`
(`SymplecticGeometry.OrderedTriangulation.Retriangulation`) is a finite subdivision of the
coordinate complex of `X.triangulation.K`, a geometric complex in the coordinate space
`X.triangulation.ι → ℝ`. In these coordinates the closed stratum of `s` is the underlying space of
the **stratum complex** `SymplecticGeometry.PLCell.stratumComplex X s`: the coordinate subcomplex
(`AbstractSimplicialComplex.coordSubcomplex`) spanned by the subcomplex of `s`, whose points are
the barycentric coordinate vectors supported on a face of that subcomplex.

The retriangulation `r` is **compatible with the strata** (`SymplecticGeometry.PLCell.IsCompatible`)
when, for every stratum `s`, the simplices of `r` whose closed simplices lie in the closed stratum
of `s` subdivide the stratum complex of `s`; in particular each closed stratum is a union of
closed simplices of `r`. These are the triangulations of cells that the proof of Pardon's
Lemma 8.7.7 uses to build fundamental chains. Nothing here is specific to circle actions.

The trivial retriangulation is compatible, compatibility passes to subdivisions (by Tau Ceti's
`Geometry.SimplicialComplex.IsSubdivision.restrictConvexHull`), and so a compatible
retriangulation and any other have a compatible common refinement
(`SymplecticGeometry.OrderedTriangulation.Retriangulation.exists_isSubdivision_isSubdivision`).
Since every retriangulation subdivides the trivial one, every retriangulation is in fact
compatible (`SymplecticGeometry.PLCell.isCompatible`).

The ordered triangulation that `r` gives has as vertex type the vertices of `r` as a type of their
own (`SymplecticGeometry.OrderedTriangulation.Retriangulation.Vertex`), which carries only the
order of `r` and not the pointwise order of the coordinate space. On it, the simplices of `r`
lying in the closed stratum of `s` form the **stratum subcomplex**
`SymplecticGeometry.PLCell.stratumSubcomplex r s` of the vertex scheme on the vertices of `r`. It
grows with `s` and is the whole vertex scheme at `⊤`. When `r` is compatible, its polyhedron in
the realization of the vertex scheme is the set of points that Tau Ceti's comparison map
`Geometry.SimplicialComplex.realizationToAmbient` sends into the stratum complex of `s`, read
through the relabelling of the realizations
`SymplecticGeometry.OrderedTriangulation.Retriangulation.Vertex.realizationHomeomorph`.
It is then also a pseudomanifold of dimension `X.dim s`, for the order of `r`: the
pseudomanifold conditions on the subcomplex of `s` pass to the vertex scheme of the stratum
complex, which relabels it, then to the vertex scheme of its subdivision by the simplices of `r`
(`Geometry.SimplicialComplex.IsSubdivision.isPseudomanifold_vertexScheme`), and finally to the
vertices of `r`, first as a subtype and then as a type of their own
(`PreAbstractSimplicialComplex.isPseudomanifold_map_iff`). The two transfers that do not
subdivide compare two complexes with the same image in a common type, by
`PreAbstractSimplicialComplex.isPseudomanifold_iff_of_map_eq_map`.

The stratum complex of `s` is pure of dimension `X.dim s`, and its boundary subcomplex as a
pseudomanifold of that dimension is spanned by the simplices of the stratum complexes below `s`:
the subcomplex of `s` has this property by the axioms of a cell, and relabeling vertices by
`v ↦ Pi.single v 1` keeps it. For a compatible `r`, the stratum subcomplex at `s` comes from a
finite subdivision of the stratum complex of `s`, so by
`Geometry.SimplicialComplex.IsSubdivision.mem_pseudomanifoldBoundary_iff` a face lies in its
boundary subcomplex exactly when its closed simplex lies in the union of the closed strata below
`s`. Each of these is a union of closed simplices of `r`, and the closed simplex containing the
centroid of the face contains the whole face, so the face then lies in the stratum subcomplex of
one stratum below `s`.

These are the axioms of a cell: a compatible retriangulation `r` triangulates a cell
(`SymplecticGeometry.PLCell.IsCompatible.toPLCell`) with the underlying space, strata and
dimensions of `X`, the ordered triangulation that `r` gives, and the stratum subcomplexes of `r`.
The identity of the underlying space is an isomorphism of cells from `X` to it
(`SymplecticGeometry.PLCell.IsCompatible.isoToPLCell`), since it is piecewise linear in both
directions.

The face of `X` at `s` has its own coordinate space `(X.face s).triangulation.ι → ℝ`, indexed by
the vertices of the subcomplex of `s`. Restricting coordinates along the inclusion of these
vertices (`LinearMap.funLeft` along `SymplecticGeometry.PLCell.faceVertexEmb`) is injective on
the stratum complex of `s`, with extension by zero (`Function.ExtendByZero.linearMap`) as left
inverse there, and carries the stratum complexes of `X` below `s` to those of the face. The
**complex induced on the face** (`SymplecticGeometry.PLCell.faceComplex`) is the image, under
Tau Ceti's `Geometry.SimplicialComplex.map`, of the simplices of `r` lying in the closed stratum
of `s`. Extended by zero (`SymplecticGeometry.PLCell.mapExtendByZero`) it gives these simplices
back, so that faces can be compared inside the coordinates of `X`. When `r` is compatible,
Tau Ceti's `Geometry.SimplicialComplex.IsSubdivision.map` makes it a retriangulation of the face
(`SymplecticGeometry.PLCell.IsCompatible.faceRetriangulation`), whose vertices are ordered as
their extensions by zero are ordered in `r`, and which is compatible with the strata of the face.

Conversely, take compatible retriangulations of the codimension-one faces, carried into the
coordinates of `X` by extension by zero, that agree on their overlaps: the simplices of each whose
closed simplices lie in the closed stratum of another are simplices of that other. Their complexes
are the complexes induced by one compatible retriangulation of `X`
(`SymplecticGeometry.PLCell.exists_isCompatible_faceComplex_eq`); their vertex orders need not be
those it induces. The retriangulation is obtained from
`OrderedTriangulation.Retriangulation.exists_isSubdivision_forall_restrictConvexHull_eq`
applied to the trivial retriangulation; every stratum other than `⊤` lies below a
codimension-one one, since there are finitely many strata.

## Main definitions

* `SymplecticGeometry.PLCell.stratumComplex`: the closed stratum of `s` as a subcomplex of the
  coordinate complex.
* `SymplecticGeometry.PLCell.IsCompatible`: a retriangulation compatible with the strata.
* `SymplecticGeometry.PLCell.stratumSubcomplex`: the simplices of a retriangulation lying in a
  closed stratum, as a subcomplex of its vertex scheme.
* `SymplecticGeometry.PLCell.IsCompatible.toPLCell`: the cell triangulated by a compatible
  retriangulation.
* `SymplecticGeometry.PLCell.IsCompatible.isoToPLCell`: the isomorphism of cells, whose map is the
  identity, from a cell to the cell triangulated by a compatible retriangulation.
* `SymplecticGeometry.PLCell.faceComplex`: the complex induced by a retriangulation on a face,
  in the coordinates of the face.
* `SymplecticGeometry.PLCell.mapExtendByZero`: a complex on a face, carried into the coordinates
  of the cell by extension by zero.
* `SymplecticGeometry.PLCell.IsCompatible.faceRetriangulation`: the retriangulation induced on a
  face by a compatible retriangulation.

## Main results

* `SymplecticGeometry.PLCell.coe_e_symm_mem_space_stratumComplex_iff`: a point of the cell lies
  in the closed stratum of `s` exactly when its barycentric coordinate vector lies in the stratum
  complex of `s`.
* `SymplecticGeometry.PLCell.space_stratumComplex_eq_image_preimage_Iic`: the underlying space of
  the stratum complex of `s` is the closed stratum of `s` in barycentric coordinates.
* `SymplecticGeometry.PLCell.isCompatible_default`: the trivial retriangulation is compatible.
* `SymplecticGeometry.PLCell.IsCompatible.of_isSubdivision`: a subdivision of a compatible
  retriangulation is compatible.
* `SymplecticGeometry.PLCell.isCompatible`: every retriangulation is compatible, being a
  subdivision of the trivial one.
* `SymplecticGeometry.PLCell.IsCompatible.exists_isSubdivision_isSubdivision`: a compatible
  retriangulation and any other have a compatible common refinement.
* `SymplecticGeometry.PLCell.IsCompatible.mem_realizationPolyhedron_stratumSubcomplex_iff`: for a
  compatible retriangulation, a point of the realization of its vertex scheme lies in the
  polyhedron of the stratum subcomplex of `s` exactly when its image in the coordinate space lies
  in the stratum complex of `s`.
* `SymplecticGeometry.PLCell.IsCompatible.isPseudomanifold_stratumSubcomplex`: for a compatible
  retriangulation, the stratum subcomplex of `s` is a pseudomanifold of dimension `X.dim s`.
* `SymplecticGeometry.PLCell.singleton_mem_stratumSubcomplex`: if `{v}` is a face of the
  subcomplex of `s`, the vertex of a retriangulation at `Pi.single v 1` is a face of its stratum
  subcomplex at `s`.
* `SymplecticGeometry.PLCell.mem_pseudomanifoldBoundary_stratumComplex_iff`: the boundary
  subcomplex of the stratum complex of `s` is the union of the stratum complexes below `s`.
* `SymplecticGeometry.PLCell.IsCompatible.mem_pseudomanifoldBoundary_stratumSubcomplex_iff`: for
  a compatible retriangulation, the boundary subcomplex of the stratum subcomplex of `s` is the
  union of the stratum subcomplexes below `s`.
* `SymplecticGeometry.PLCell.face_stratumComplex`: the stratum complexes of a face are the images
  of those of the cell.
* `SymplecticGeometry.PLCell.mapExtendByZero_faceComplex`: extended by zero, the complex induced
  on a face is the set of simplices of the retriangulation lying in the closed stratum.
* `SymplecticGeometry.PLCell.IsCompatible.isCompatible_faceRetriangulation`: the retriangulation
  induced on a face is compatible with the strata of the face.
* `SymplecticGeometry.PLCell.mapExtendByZero_face_stratumComplex`: extended by zero, the stratum
  complexes of a face are those of the cell.
* `SymplecticGeometry.PLCell.mapExtendByZero_face_coordComplex` and
  `SymplecticGeometry.PLCell.mapExtendByZero_isSubdivision`: extended by zero, the coordinate
  complex of the face at `s` is the stratum complex of `s`, and a retriangulation of the face
  subdivides it.
* `SymplecticGeometry.PLCell.IsCompatible.mapExtendByZero_restrictConvexHull_isSubdivision`: a
  compatible retriangulation of a face, extended by zero, restricts on the closed stratum of each
  stratum of the face to a subdivision of its stratum complex in the cell.
* `SymplecticGeometry.PLCell.exists_isCompatible_faceComplex_eq`: compatible retriangulations of
  the codimension-one faces that agree on their overlaps have as complexes those induced by one
  compatible retriangulation of the cell.
* `SymplecticGeometry.PLCell.faceComplex_default` and
  `SymplecticGeometry.PLCell.mapExtendByZero_faceComplex_top`: the trivial retriangulation
  induces the trivial ones, and at the greatest stratum the induced complex is that of `r`.

## Implementation notes

Compatibility keeps the simplices of `r` whose closed simplices lie in the closed stratum
(`Geometry.SimplicialComplex.restrictConvexHull`), not those whose vertices do
(`Geometry.SimplicialComplex.restrict`). A closed stratum need not be convex, and the second
choice does not pass to subdivisions: if a triangle of `r` meets a closed stratum in two of its
edges, a subdivision of `r` may have the segment joining the midpoints of these edges as a
simplex, whose vertices lie in the stratum and whose interior does not.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open CategoryTheory Set

namespace SymplecticGeometry

namespace PLCell

open OrderedTriangulation.Retriangulation (Vertex)

universe u

variable (X : PLCell.{u})

/-! ### The stratum complexes -/

/-- The **stratum complex** of a cell `X` at a stratum `s`: the subcomplex of the coordinate
complex of `X.triangulation.K`, in `X.triangulation.ι → ℝ`, spanned by the faces of the
subcomplex of `s`. Its underlying space is the closed stratum of `s` in barycentric coordinates
(`PLCell.space_stratumComplex_eq_image_preimage_Iic`). -/
noncomputable def stratumComplex (s : X.Idx) :
    Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ) :=
  X.triangulation.K.coordSubcomplex (X.subcomplex s)

variable {X}

theorem stratumComplex_def (s : X.Idx) :
    X.stratumComplex s = X.triangulation.K.coordSubcomplex (X.subcomplex s) :=
  (rfl)

/-- The simplices of the stratum complex of `s` are the images of the faces of the subcomplex of
`s` under `v ↦ Pi.single v 1`. -/
@[simp]
theorem mem_stratumComplex_faces {s : X.Idx} {t : Finset (X.triangulation.ι → ℝ)} :
    t ∈ (X.stratumComplex s).faces ↔
      ∃ σ ∈ X.subcomplex s, (fun v => Pi.single v (1 : ℝ)) '' (σ : Set X.triangulation.ι) = t := by
  rw [stratumComplex_def, AbstractSimplicialComplex.mem_coordSubcomplex_faces]
  exact ⟨fun ⟨σ, hσ, _, hσt⟩ => ⟨σ, hσ, hσt⟩,
    fun ⟨σ, hσ, hσt⟩ => ⟨σ, hσ, X.subcomplex_le s hσ, hσt⟩⟩

/-- The faces of the stratum complex of `s` are the images of the faces of the subcomplex of `s`
under `v ↦ Pi.single v 1`. -/
theorem toPreAbstractSimplicialComplex_stratumComplex [DecidableEq (X.triangulation.ι → ℝ)]
    (s : X.Idx) :
    (X.stratumComplex s).toPreAbstractSimplicialComplex =
      (X.subcomplex s).map fun v => Pi.single v (1 : ℝ) := by
  rw [stratumComplex_def,
    AbstractSimplicialComplex.toPreAbstractSimplicialComplex_coordSubcomplex_of_le
      (X.subcomplex_le s)]

/-- The stratum complex of `s` is a subcomplex of the coordinate complex. -/
theorem stratumComplex_le (s : X.Idx) : X.stratumComplex s ≤ X.triangulation.K.coordComplex :=
  AbstractSimplicialComplex.coordSubcomplex_le _

/-- The stratum complex of `s` has finitely many simplices. -/
theorem finite_faces_stratumComplex (s : X.Idx) : (X.stratumComplex s).faces.Finite :=
  (AbstractSimplicialComplex.finite_faces_coordComplex (K := X.triangulation.K)).subset
    (stratumComplex_le s)

/-- The stratum complexes are monotone in the stratum. -/
theorem stratumComplex_mono {s t : X.Idx} (hst : s ≤ t) :
    X.stratumComplex s ≤ X.stratumComplex t :=
  AbstractSimplicialComplex.coordSubcomplex_mono (X.subcomplex_mono hst)

/-- The stratum complex of the greatest stratum is the coordinate complex. -/
@[simp]
theorem stratumComplex_top : X.stratumComplex ⊤ = X.triangulation.K.coordComplex :=
  AbstractSimplicialComplex.coordSubcomplex_eq_coordComplex X.subcomplex_top.ge

/-- The underlying space of the stratum complex of `s` is the set of barycentric coordinate
vectors of the polyhedron of the subcomplex of `s`. -/
theorem space_stratumComplex (s : X.Idx) :
    (X.stratumComplex s).space =
      (fun y : AbstractSimplicialComplex.Realization X.triangulation.K =>
        (y.val : X.triangulation.ι → ℝ)) ''
        X.triangulation.K.realizationPolyhedron (X.subcomplex s) :=
  AbstractSimplicialComplex.space_coordSubcomplex _

/-- A point of a cell lies in the closed stratum of `s` exactly when its barycentric coordinate
vector lies in the stratum complex of `s`. -/
theorem coe_e_symm_mem_space_stratumComplex_iff (x : X) (s : X.Idx) :
    ⇑(X.triangulation.e.symm x).val ∈ (X.stratumComplex s).space ↔ X.stratum x ≤ s :=
  (AbstractSimplicialComplex.coe_mem_space_coordSubcomplex_iff _).trans (X.stratum_le_iff x s).symm

/-- The underlying space of the stratum complex of `s` is the closed stratum of `s` in barycentric
coordinates. -/
theorem space_stratumComplex_eq_image_preimage_Iic (s : X.Idx) :
    (X.stratumComplex s).space =
      (fun x => ⇑(X.triangulation.e.symm x).val) '' (X.stratum ⁻¹' Iic s) := by
  rw [space_stratumComplex, preimage_Iic, image_image]
  simp only [Homeomorph.symm_apply_apply]

/-- The stratum complex of `s` is pure of dimension `X.dim s`: each of its simplices lies in one
with `X.dim s + 1` vertices. -/
theorem isPure_stratumComplex (s : X.Idx) : (X.stratumComplex s).IsPure (X.dim s) := by
  classical
  rw [toPreAbstractSimplicialComplex_stratumComplex,
    PreAbstractSimplicialComplex.isPure_map_iff _ (Pi.linearIndependent_single_one _ ℝ).injective]
  exact (X.isPseudomanifold s).isPure

/-- A simplex of the stratum complex of `s` lies in its boundary subcomplex, as a pseudomanifold
of dimension `X.dim s`, exactly when it is a simplex of the stratum complex of a stratum
below `s`. -/
theorem mem_pseudomanifoldBoundary_stratumComplex_iff {s : X.Idx}
    {ρ : Finset (X.triangulation.ι → ℝ)} :
    ρ ∈ (X.stratumComplex s).pseudomanifoldBoundary (X.dim s) ↔
      ∃ t < s, ρ ∈ (X.stratumComplex t).faces := by
  classical
  rw [toPreAbstractSimplicialComplex_stratumComplex,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_map
      (Pi.linearIndependent_single_one _ ℝ).injective,
    PreAbstractSimplicialComplex.mem_map_iff]
  simp only [X.mem_pseudomanifoldBoundary_iff, mem_stratumComplex_faces, ← Finset.coe_image,
    Finset.coe_inj]
  exact ⟨fun ⟨σ, ⟨t, hts, hσ⟩, hσρ⟩ => ⟨t, hts, σ, hσ, hσρ⟩,
    fun ⟨t, hts, σ, hσ, hσρ⟩ => ⟨σ, ⟨t, hts, hσ⟩, hσρ⟩⟩

/-- Taken together, the convex hulls of the faces in the boundary subcomplex of the stratum complex
of `s`, as a pseudomanifold of dimension `X.dim s`, cover exactly the closed strata below `s`, in
barycentric coordinates. -/
theorem biUnion_pseudomanifoldBoundary_stratumComplex (s : X.Idx) :
    ⋃ ρ ∈ (X.stratumComplex s).pseudomanifoldBoundary (X.dim s),
        convexHull ℝ (ρ : Set (X.triangulation.ι → ℝ)) =
      ⋃ t < s, (X.stratumComplex t).space := by
  ext x
  simp only [mem_iUnion, mem_pseudomanifoldBoundary_stratumComplex_iff,
    Geometry.SimplicialComplex.mem_space_iff, exists_prop]
  exact ⟨fun ⟨ρ, ⟨t, hts, hρ⟩, hx⟩ => ⟨t, hts, ρ, hρ, hx⟩,
    fun ⟨t, hts, ρ, hρ, hx⟩ => ⟨ρ, ⟨t, hts, hρ⟩, hx⟩⟩

/-! ### Compatible retriangulations -/

variable (X) in
/-- A retriangulation `r` of the triangulation of a cell `X` is **compatible with the strata**
when, for every stratum `s`, the simplices of `r` whose closed simplices lie in the closed
stratum of `s` subdivide the stratum complex of `s`. Then each closed stratum is a union of
closed simplices of `r`. -/
def IsCompatible (r : X.triangulation.Retriangulation) : Prop :=
  ∀ s, (r.complex.restrictConvexHull (X.stratumComplex s).space).IsSubdivision (X.stratumComplex s)

theorem isCompatible_iff (r : X.triangulation.Retriangulation) :
    X.IsCompatible r ↔ ∀ s,
      (r.complex.restrictConvexHull (X.stratumComplex s).space).IsSubdivision
        (X.stratumComplex s) :=
  Iff.rfl

/-- The trivial retriangulation, the coordinate complex itself, is compatible with the strata. -/
theorem isCompatible_default : X.IsCompatible default := fun s => by
  rw [OrderedTriangulation.Retriangulation.default_complex]
  exact (Geometry.SimplicialComplex.IsSubdivision.refl _).restrictConvexHull
    (stratumComplex_le s)

/-- For the trivial retriangulation, the complex of the simplices in the closed stratum of `s` is
the stratum complex of `s`. -/
theorem default_complex_restrictConvexHull_space_stratumComplex (s : X.Idx) :
    (default : X.triangulation.Retriangulation).complex.restrictConvexHull
      (X.stratumComplex s).space = X.stratumComplex s := by
  rw [OrderedTriangulation.Retriangulation.default_complex]
  -- The lemma is stated in normed spaces, and the coordinate space is normed with the sup norm,
  -- which needs a `Fintype` instance.
  have := Fintype.ofFinite X.triangulation.ι
  exact Geometry.SimplicialComplex.restrictConvexHull_space_of_le (stratumComplex_le s)

/-- A retriangulation that subdivides a retriangulation compatible with the strata is compatible
with the strata. -/
theorem IsCompatible.of_isSubdivision {r r' : X.triangulation.Retriangulation}
    (hr : X.IsCompatible r) (h : r'.complex.IsSubdivision r.complex) : X.IsCompatible r' :=
  fun s => by
    have hA := (h.restrictConvexHull (A := r.complex.restrictConvexHull (X.stratumComplex s).space)
      Geometry.SimplicialComplex.restrictConvexHull_le)
    rw [(hr s).space_eq] at hA
    exact hA.trans (hr s)

/-- Every retriangulation of the triangulation of a cell is compatible with the strata: it
subdivides the trivial retriangulation, which is compatible. -/
theorem isCompatible (r : X.triangulation.Retriangulation) : X.IsCompatible r :=
  isCompatible_default.of_isSubdivision <| by
    rw [OrderedTriangulation.Retriangulation.default_complex]
    exact r.isSubdivision

/-- A retriangulation compatible with the strata and any other retriangulation have a common
subdivision which is a retriangulation compatible with the strata. In particular, so do two
compatible retriangulations. -/
theorem IsCompatible.exists_isSubdivision_isSubdivision {r₁ : X.triangulation.Retriangulation}
    (h₁ : X.IsCompatible r₁) (r₂ : X.triangulation.Retriangulation) :
    ∃ r : X.triangulation.Retriangulation, X.IsCompatible r ∧
      r.complex.IsSubdivision r₁.complex ∧ r.complex.IsSubdivision r₂.complex := by
  obtain ⟨r, hr₁, hr₂⟩ := r₁.exists_isSubdivision_isSubdivision r₂
  exact ⟨r, h₁.of_isSubdivision hr₁, hr₁, hr₂⟩

/-! ### The stratum subcomplexes of a retriangulation -/

/-- The **stratum subcomplex** of a retriangulation `r` of the triangulation of a cell `X` at a
stratum `s`: the subcomplex of the vertex scheme on the vertices of `r` (`Vertex r.complex`)
whose faces are the simplices of `r` whose closed simplices lie in the closed stratum of `s`
(`SymplecticGeometry.PLCell.mem_stratumSubcomplex_iff`). It is the restriction of these
simplices to the subtype `r.complex.vertices`, relabelled along `Vertex.equivVertices`. -/
noncomputable def stratumSubcomplex (r : X.triangulation.Retriangulation) (s : X.Idx) :
    PreAbstractSimplicialComplex (Vertex r.complex) :=
  open Classical in
  (PreAbstractSimplicialComplex.restrict
    (r.complex.restrictConvexHull (X.stratumComplex s).space).toPreAbstractSimplicialComplex
    r.complex.vertices).map (Vertex.equivVertices r.complex).symm

theorem stratumSubcomplex_def (r : X.triangulation.Retriangulation) (s : X.Idx)
    [DecidableEq (Vertex r.complex)] :
    stratumSubcomplex r s = (PreAbstractSimplicialComplex.restrict
      (r.complex.restrictConvexHull (X.stratumComplex s).space).toPreAbstractSimplicialComplex
      r.complex.vertices).map (Vertex.equivVertices r.complex).symm := by
  -- The definition relabels with classical decidable equality; any other instance gives the
  -- same family of faces.
  simp only [stratumSubcomplex]
  congr!

/-- The vertices of the simplices of `r` whose closed simplices lie in the closed stratum of `s`
are vertices of `r`. -/
theorem vertices_restrictConvexHull_stratumComplex_subset (r : X.triangulation.Retriangulation)
    (s : X.Idx) :
    PreAbstractSimplicialComplex.vertices
        (r.complex.restrictConvexHull (X.stratumComplex s).space).toPreAbstractSimplicialComplex ⊆
      r.complex.vertices := fun _ hv =>
  Geometry.SimplicialComplex.vertices_mono Geometry.SimplicialComplex.restrictConvexHull_le
    (Geometry.SimplicialComplex.mem_vertices.2 (PreAbstractSimplicialComplex.mem_vertices.1 hv))

/-- A finite set of vertices of `r` is a face of the stratum subcomplex of `r` at `s` exactly when,
as a finite set of points, it is a simplex of `r` whose closed simplex lies in the closed stratum
of `s`. -/
@[simp]
theorem mem_stratumSubcomplex_iff {r : X.triangulation.Retriangulation} {s : X.Idx}
    {σ : Finset (Vertex r.complex)} :
    σ ∈ stratumSubcomplex r s ↔
      σ.map ⟨Vertex.val, Vertex.val_injective⟩ ∈ r.complex.faces ∧
        convexHull ℝ (σ.map ⟨Vertex.val, Vertex.val_injective⟩ :
          Set (X.triangulation.ι → ℝ)) ⊆ (X.stratumComplex s).space := by
  classical
  rw [stratumSubcomplex_def, PreAbstractSimplicialComplex.mem_map_equiv_symm_iff,
    PreAbstractSimplicialComplex.mem_restrict_iff_map, Finset.map_map,
    Vertex.equivVertices_toEmbedding_trans_subtype, ← PreAbstractSimplicialComplex.mem_faces,
    Geometry.SimplicialComplex.mem_restrictConvexHull_faces]

/-- The stratum subcomplexes of `r` are subcomplexes of the vertex scheme on the vertices of `r`,
the complex of the ordered triangulation that `r` gives. -/
theorem stratumSubcomplex_le (r : X.triangulation.Retriangulation) (s : X.Idx) :
    stratumSubcomplex r s ≤ (Vertex.vertexScheme r.complex).toPreAbstractSimplicialComplex :=
  fun _ hσ => AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.2 <|
    Vertex.mem_vertexScheme_iff.2 (mem_stratumSubcomplex_iff.1 hσ).1

/-- The stratum subcomplexes of `r` are monotone in the stratum. -/
theorem stratumSubcomplex_mono (r : X.triangulation.Retriangulation) {s t : X.Idx}
    (hst : s ≤ t) : stratumSubcomplex r s ≤ stratumSubcomplex r t := fun _ hσ => by
  obtain ⟨hσr, hσs⟩ := mem_stratumSubcomplex_iff.1 hσ
  exact mem_stratumSubcomplex_iff.2
    ⟨hσr, hσs.trans (Geometry.SimplicialComplex.space_mono (stratumComplex_mono hst))⟩

/-- The stratum subcomplex of `r` at the greatest stratum is the vertex scheme on the vertices of
`r`. -/
@[simp]
theorem stratumSubcomplex_top (r : X.triangulation.Retriangulation) :
    stratumSubcomplex r ⊤ = (Vertex.vertexScheme r.complex).toPreAbstractSimplicialComplex := by
  classical
  rw [stratumSubcomplex_def, stratumComplex_top,
    Geometry.SimplicialComplex.restrictConvexHull_eq_self.2 r.space_complex.le,
    ← Geometry.SimplicialComplex.vertexScheme_toPreAbstractSimplicialComplex,
    Vertex.vertexScheme_toPreAbstractSimplicialComplex]

/-- For a retriangulation `r` compatible with the strata, a point of the realization of the vertex
scheme on the vertices of `r` lies in the polyhedron of the stratum subcomplex of `r` at `s`
exactly when its image in the coordinate space, through the realization of Tau Ceti's vertex
scheme of `r.complex` (`Vertex.realizationHomeomorph`), lies in the stratum complex of `s`, that
is, in the closed stratum of `s` in barycentric coordinates. -/
theorem IsCompatible.mem_realizationPolyhedron_stratumSubcomplex_iff
    {r : X.triangulation.Retriangulation} (hr : X.IsCompatible r) (s : X.Idx)
    (y : AbstractSimplicialComplex.Realization (Vertex.vertexScheme r.complex)) :
    y ∈ AbstractSimplicialComplex.realizationPolyhedron (Vertex.vertexScheme r.complex)
        (stratumSubcomplex r s) ↔
      r.complex.realizationToAmbient (Vertex.realizationHomeomorph r.complex y) ∈
        (X.stratumComplex s).space := by
  classical
  have hf : Function.Injective (Vertex.toVertexScheme r.complex) := by
    rw [Vertex.coe_toVertexScheme]
    exact (Vertex.equivVertices r.complex).injective
  rw [← (Vertex.toVertexScheme r.complex).realizationMap_mem_realizationPolyhedron_map_iff hf,
    ← Vertex.realizationHomeomorph_apply, stratumSubcomplex_def,
    PreAbstractSimplicialComplex.map_map, Vertex.coe_toVertexScheme, Equiv.self_comp_symm,
    PreAbstractSimplicialComplex.map_id,
    Geometry.SimplicialComplex.mem_realizationPolyhedron_restrict_iff
      Geometry.SimplicialComplex.restrictConvexHull_le, (hr s).space_eq]

/-- **The stratum subcomplexes are pseudomanifolds.** For a retriangulation `r` compatible with
the strata, the stratum subcomplex of `r` at `s`, on the vertices of `r` with the order that `r`
gives them, is a pseudomanifold of dimension `X.dim s`, the dimension of the stratum. -/
theorem IsCompatible.isPseudomanifold_stratumSubcomplex {r : X.triangulation.Retriangulation}
    (hr : X.IsCompatible r) (s : X.Idx) : (stratumSubcomplex r s).IsPseudomanifold (X.dim s) := by
  classical
  -- The coordinate space is normed with the sup norm, which needs a `Fintype` instance.
  have := Fintype.ofFinite X.triangulation.ι
  -- The pseudomanifold conditions on the vertex schemes below, and on the subtype of the vertices
  -- of `r`, hold for any linear orders.
  let : LinearOrder r.complex.vertices := IsWellOrder.linearOrder WellOrderingRel
  let : LinearOrder (X.stratumComplex s).vertices := IsWellOrder.linearOrder WellOrderingRel
  let : LinearOrder (r.complex.restrictConvexHull (X.stratumComplex s).space).vertices :=
    IsWellOrder.linearOrder WellOrderingRel
  rw [stratumSubcomplex_def, PreAbstractSimplicialComplex.isPseudomanifold_map_iff
    (Vertex.equivVertices r.complex).symm.injective]
  have hK := (PreAbstractSimplicialComplex.isPseudomanifold_iff_of_map_eq_map
    (Pi.single_left_injective (one_ne_zero (α := ℝ))) Subtype.val_injective
    ((toPreAbstractSimplicialComplex_stratumComplex s).symm.trans
      (Geometry.SimplicialComplex.map_val_vertexScheme _).symm)).1 (X.isPseudomanifold s)
  have hL := (hr s).isPseudomanifold_vertexScheme
    (r.finite_faces.subset Geometry.SimplicialComplex.restrictConvexHull_le) hK
  exact (PreAbstractSimplicialComplex.isPseudomanifold_iff_of_map_eq_map Subtype.val_injective
    Subtype.val_injective ((Geometry.SimplicialComplex.map_val_vertexScheme _).trans
      (PreAbstractSimplicialComplex.map_val_restrict_of_vertices_subset
        (vertices_restrictConvexHull_stratumComplex_subset r s)).symm)).1 hL

/-- For a retriangulation `r` compatible with the strata, a finite set of vertices of `r` lies in
the boundary subcomplex of the stratum subcomplex of `r` at `s`, as a pseudomanifold of dimension
`X.dim s`, exactly when it is a face of the stratum subcomplex of `r` at some stratum `t < s`. -/
theorem IsCompatible.mem_pseudomanifoldBoundary_stratumSubcomplex_iff
    {r : X.triangulation.Retriangulation} (hr : X.IsCompatible r) (s : X.Idx)
    {σ : Finset (Vertex r.complex)} :
    σ ∈ (stratumSubcomplex r s).pseudomanifoldBoundary (X.dim s) ↔
      ∃ t < s, σ ∈ stratumSubcomplex r t := by
  classical
  -- The results on subdivisions of pure complexes are stated in normed spaces.
  have := Fintype.ofFinite X.triangulation.ι
  set L := r.complex.restrictConvexHull (X.stratumComplex s).space
  have hLf := Geometry.SimplicialComplex.locallyFinite_convexHull_of_finite
    (r.finite_faces.subset fun _ h => Geometry.SimplicialComplex.restrictConvexHull_le (B :=
      (X.stratumComplex s).space) h)
  -- Both sides only hold for faces of the stratum subcomplex at `s`.
  by_cases hσ : σ ∈ stratumSubcomplex r s
  swap
  · exact iff_of_false (fun h => hσ (PreAbstractSimplicialComplex.pseudomanifoldBoundary_le _ _ h))
      fun ⟨t, hts, hσt⟩ => hσ (stratumSubcomplex_mono r hts.le hσt)
  obtain ⟨hσr, hσs⟩ := mem_stratumSubcomplex_iff.1 hσ
  have hσL : σ.map ⟨Vertex.val, Vertex.val_injective⟩ ∈ L.faces :=
    Geometry.SimplicialComplex.mem_restrictConvexHull_faces.2 ⟨hσr, hσs⟩
  rw [stratumSubcomplex_def r s, PreAbstractSimplicialComplex.pseudomanifoldBoundary_map
      (Vertex.equivVertices r.complex).symm.injective,
    PreAbstractSimplicialComplex.mem_map_equiv_symm_iff,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_restrict
      (vertices_restrictConvexHull_stratumComplex_subset r s),
    PreAbstractSimplicialComplex.mem_restrict_iff_map, Finset.map_map,
    Vertex.equivVertices_toEmbedding_trans_subtype]
  refine ((hr s).mem_pseudomanifoldBoundary_iff hLf (isPure_stratumComplex s) hσL).trans ?_
  rw [biUnion_pseudomanifoldBoundary_stratumComplex]
  constructor
  · -- The centroid of the face lies in a closed stratum `t < s`, which is a union of closed
    -- simplices of `r`; the closed simplex of the face lies in the one containing the centroid.
    intro hsub
    have hx := r.complex.centroid_mem_intrinsicInterior_convexHull hσr
    obtain ⟨t, hts, hxt⟩ := mem_iUnion₂.1 (hsub (intrinsicInterior_subset hx))
    rw [← (hr t).space_eq] at hxt
    obtain ⟨τ, hτ, hxτ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hxt
    obtain ⟨hτr, hτt⟩ := Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hτ
    exact ⟨t, hts, mem_stratumSubcomplex_iff.2 ⟨hσr,
      (Geometry.SimplicialComplex.subset_convexHull_of_mem_intrinsicInterior hσr subset_rfl
        hτr hx hxτ).trans hτt⟩⟩
  · rintro ⟨t, hts, hσt⟩
    exact fun x hx => mem_iUnion₂.2 ⟨t, hts, (mem_stratumSubcomplex_iff.1 hσt).2 hx⟩

/-- If the vertex `v` of the triangulation of `X` is a face of the subcomplex of `s`, a vertex `w`
of a retriangulation `r` at the point `Pi.single v 1` is a face of the stratum subcomplex of `r`
at `s`. -/
theorem singleton_mem_stratumSubcomplex {r : X.triangulation.Retriangulation} {s : X.Idx}
    {v : X.triangulation.ι} (hv : {v} ∈ X.subcomplex s) {w : Vertex r.complex}
    (hw : w.val = Pi.single v 1) : {w} ∈ stratumSubcomplex r s := by
  rw [mem_stratumSubcomplex_iff, Finset.map_singleton, Function.Embedding.coeFn_mk,
    Finset.coe_singleton, convexHull_singleton, Set.singleton_subset_iff]
  refine ⟨Geometry.SimplicialComplex.mem_vertices.1 w.property,
    Geometry.SimplicialComplex.mem_space_iff.2 ⟨{Pi.single v 1},
      mem_stratumComplex_faces.2 ⟨{v}, hv, by simp⟩, ?_⟩⟩
  rw [hw]
  exact subset_convexHull ℝ _ (by simp)

/-! ### The cell triangulated by a compatible retriangulation -/

/-- The **cell triangulated by a compatible retriangulation** `r` of the triangulation of a cell
`X`: the underlying space, strata, order of the strata and dimensions of `X`, triangulated by `r`
(`OrderedTriangulation.Retriangulation.toOrderedTriangulation`), with the stratum subcomplex of `r`
at `s` as the subcomplex of `s`. The definition is exposed and reducible, so that the underlying
space and the index poset are those of `X`, and the vertices those of `r` (`Vertex r.complex`), by
definition and also for instance search and `simp`. -/
@[expose, reducible]
noncomputable def IsCompatible.toPLCell {r : X.triangulation.Retriangulation}
    (hr : X.IsCompatible r) : PLCell.{u} where
  carrier := X
  triangulation := r.toOrderedTriangulation
  Idx := X.Idx
  stratum := X.stratum
  -- The vertex type and complex of `r.toOrderedTriangulation` are `Vertex r.complex` and
  -- `Vertex.vertexScheme r.complex` by definition, so the fields below are stated for these.
  subcomplex := stratumSubcomplex r
  subcomplex_le := stratumSubcomplex_le r
  stratum_le_iff x s := by
    refine (coe_e_symm_mem_space_stratumComplex_iff x s).symm.trans <| Iff.trans ?_
      (hr.mem_realizationPolyhedron_stratumSubcomplex_iff s _).symm
    rw [OrderedTriangulation.Retriangulation.realizationHomeomorph_toOrderedTriangulation_e_symm,
      ← OrderedTriangulation.Retriangulation.coe_e_symm_homeomorph_apply,
      Homeomorph.apply_symm_apply]
  closure_preimage_singleton := X.closure_preimage_singleton
  dim := X.dim
  isPseudomanifold := hr.isPseudomanifold_stratumSubcomplex
  mem_pseudomanifoldBoundary_iff s _ := hr.mem_pseudomanifoldBoundary_stratumSubcomplex_iff s

section ToPLCell

variable {r : X.triangulation.Retriangulation} (hr : X.IsCompatible r)

/-- The cell triangulated by a compatible retriangulation `r` is triangulated by `r`. -/
theorem IsCompatible.toPLCell_triangulation :
    hr.toPLCell.triangulation = r.toOrderedTriangulation :=
  (rfl)

/-- A point of the cell triangulated by a compatible retriangulation of `X` has its stratum
in `X`. -/
@[simp]
theorem IsCompatible.toPLCell_stratum (x : hr.toPLCell) : hr.toPLCell.stratum x = X.stratum x :=
  (rfl)

/-- The subcomplex of `s` of the cell triangulated by a compatible retriangulation `r` is the
stratum subcomplex of `r` at `s`. -/
@[simp]
theorem IsCompatible.toPLCell_subcomplex (s : hr.toPLCell.Idx) :
    hr.toPLCell.subcomplex s = stratumSubcomplex r s :=
  (rfl)

/-- The strata of the cell triangulated by a compatible retriangulation of `X` have their
dimensions in `X`. -/
@[simp]
theorem IsCompatible.toPLCell_dim (s : hr.toPLCell.Idx) : hr.toPLCell.dim s = X.dim s :=
  (rfl)

/-- The isomorphism of cells from `X` to the cell triangulated by a compatible retriangulation
`r`: the identity of the underlying space, as the inverse of
`OrderedTriangulation.Retriangulation.toPLHomeomorph`, and the identity of the strata. -/
noncomputable def IsCompatible.isoToPLCell : X ⟶ hr.toPLCell where
  toPLHomeomorph := r.toPLHomeomorph.symm
  idxIso := OrderIso.refl X.Idx
  stratum_apply' x := by simp

/-- The piecewise-linear homeomorphism underlying the isomorphism from `X` to the cell
triangulated by a compatible retriangulation `r` is the inverse of the identity of the underlying
space from `r` to the triangulation of `X`. -/
@[simp]
theorem IsCompatible.isoToPLCell_toPLHomeomorph :
    hr.isoToPLCell.toPLHomeomorph = r.toPLHomeomorph.symm :=
  (rfl)

/-- The isomorphism from `X` to the cell triangulated by a compatible retriangulation maps a point
to itself. -/
@[simp]
theorem IsCompatible.isoToPLCell_apply (x : X) : hr.isoToPLCell x = x := by
  rw [← Iso.coe_toPLHomeomorph, isoToPLCell_toPLHomeomorph,
    OrderedTriangulation.Retriangulation.coe_toPLHomeomorph_symm, id]

/-- The inverse of the isomorphism from `X` to the cell triangulated by a compatible
retriangulation maps a point to itself. -/
@[simp]
theorem IsCompatible.inv_isoToPLCell_apply (x : X) : inv hr.isoToPLCell x = x := by
  simpa using IsIso.hom_inv_id_apply hr.isoToPLCell x

/-- The isomorphism from `X` to the cell triangulated by a compatible retriangulation maps the
stratum of index `s` to that of index `s`. -/
@[simp]
theorem IsCompatible.isoToPLCell_idxIso : hr.isoToPLCell.idxIso = OrderIso.refl X.Idx :=
  (rfl)

end ToPLCell

/-! ### Faces in the coordinates of the cell -/

section FaceCoordinates

variable {s : X.Idx}

/-- On the underlying space of the stratum complex of `s`, extending by zero along the inclusion
of the vertices of the face of `X` at `s` is a left inverse of restricting coordinates along it:
the points of that space are supported on the vertices of the face. -/
theorem leftInvOn_extendByZero_funLeft (s : X.Idx) :
    LeftInvOn (Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s))
      (LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s)) (X.stratumComplex s).space := by
  classical
  intro x hx
  obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨σ, hσ, hσt⟩ := mem_stratumComplex_faces.1 ht
  rw [← hσt] at hxt
  refine convexHull_min ?_ (LinearMap.eqLocus ((Function.ExtendByZero.linearMap ℝ ℝ
    (X.faceVertexEmb s)) ∘ₗ LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s)) LinearMap.id).convex hxt
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨w, rfl⟩ : ∃ w, X.faceVertexEmb s w = v :=
    ⟨⟨v, PreAbstractSimplicialComplex.coe_subset_vertices hσ hv⟩, faceVertexEmb_apply _⟩
  rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.id_apply]
  beta_reduce
  rw [← Function.ExtendByZero.linearMap_single ℝ (X.faceVertexEmb s).injective,
    Function.ExtendByZero.funLeft_linearMap ℝ (X.faceVertexEmb s).injective]

/-- The stratum complex of a stratum `t` of the face of `X` at `s` is the image of the stratum
complex of `t` in `X` under restriction of coordinates along the inclusion of the vertices of the
face. -/
theorem face_stratumComplex (t : (X.face s).Idx) :
    (X.face s).stratumComplex t = (X.stratumComplex t.val).map
      (LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s)).toAffineMap
      ((X.leftInvOn_extendByZero_funLeft s).injOn.mono
        (Geometry.SimplicialComplex.space_mono (stratumComplex_mono t.property)))
      fun _ _ => ⟨_, eqOn_refl _ _⟩ := by
  classical
  have hsingle : ∀ σ' : Finset (X.face s).triangulation.ι,
      (LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s)).toAffineMap ''
        ((fun v : X.triangulation.ι => Pi.single v (1 : ℝ)) ''
          ((σ'.map (X.faceVertexEmb s) : Finset X.triangulation.ι) : Set X.triangulation.ι)) =
        (fun v : (X.face s).triangulation.ι => Pi.single v (1 : ℝ)) ''
          (σ' : Set (X.face s).triangulation.ι) := fun σ' => by
    rw [Finset.coe_map, image_image, image_image]
    refine image_congr fun w _ => ?_
    rw [LinearMap.coe_toAffineMap,
      ← Function.ExtendByZero.linearMap_single ℝ (X.faceVertexEmb s).injective w (1 : ℝ),
      Function.ExtendByZero.funLeft_linearMap ℝ (X.faceVertexEmb s).injective]
  ext u
  simp only [mem_stratumComplex_faces, Geometry.SimplicialComplex.mem_map_faces]
  constructor
  · rintro ⟨σ', hσ', hu⟩
    refine ⟨(σ'.map (X.faceVertexEmb s)).image fun v => Pi.single v (1 : ℝ),
      ⟨σ'.map (X.faceVertexEmb s), (mem_face_subcomplex_iff t σ').1 hσ', by simp⟩, ?_⟩
    rw [Finset.coe_image, hsingle, hu]
  · rintro ⟨v, ⟨σ, hσ, hv⟩, hu⟩
    have hσs : ∀ w ∈ σ, w ∈ (X.subcomplex s).vertices := fun w hw =>
      PreAbstractSimplicialComplex.coe_subset_vertices
        (X.subcomplex_mono t.property hσ) hw
    set σ' : Finset (X.face s).triangulation.ι := σ.subtype (· ∈ (X.subcomplex s).vertices)
    have hmap : σ'.map (X.faceVertexEmb s) = σ := by
      rw [faceVertexEmb_def]
      exact Finset.subtype_map_of_mem hσs
    refine ⟨σ', (mem_face_subcomplex_iff t _).2 (by rw [hmap]; exact hσ), ?_⟩
    rw [← hu, ← hv, ← hsingle, hmap]

/-- The coordinate complex of the face of `X` at `s` is the image of the stratum complex of `s`
under restriction of coordinates along the inclusion of the vertices of the face. -/
theorem face_coordComplex (s : X.Idx) :
    (X.face s).triangulation.K.coordComplex = (X.stratumComplex s).map
      (LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s)).toAffineMap
      (X.leftInvOn_extendByZero_funLeft s).injOn fun _ _ => ⟨_, eqOn_refl _ _⟩ := by
  simp only [← stratumComplex_top, face_stratumComplex, coe_top_face]

variable (X) in
/-- The **complex induced on a face** by a retriangulation `r` of the triangulation of a cell `X`:
the simplices of `r` whose closed simplices lie in the closed stratum of `s`, carried into the
coordinate space of the face of `X` at `s` by restricting coordinates along the inclusion of the
vertices of the face. -/
noncomputable def faceComplex (r : X.triangulation.Retriangulation) (s : X.Idx) :
    Geometry.SimplicialComplex ℝ ((X.face s).triangulation.ι → ℝ) :=
  (r.complex.restrictConvexHull (X.stratumComplex s).space).map
    (LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s)).toAffineMap
    ((X.leftInvOn_extendByZero_funLeft s).injOn.mono
      (Geometry.SimplicialComplex.space_restrictConvexHull_subset.trans inter_subset_right))
    fun _ _ => ⟨_, eqOn_refl _ _⟩

theorem faceComplex_def (r : X.triangulation.Retriangulation) (s : X.Idx) :
    X.faceComplex r s = (r.complex.restrictConvexHull (X.stratumComplex s).space).map
      (LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s)).toAffineMap
      ((X.leftInvOn_extendByZero_funLeft s).injOn.mono
        (Geometry.SimplicialComplex.space_restrictConvexHull_subset.trans inter_subset_right))
      fun _ _ => ⟨_, eqOn_refl _ _⟩ :=
  (rfl)

/-- The simplices of the complex induced by `r` on the face of `X` at `s` are the restrictions of
coordinates of the simplices of `r` whose closed simplices lie in the closed stratum of `s`. -/
@[simp]
theorem mem_faceComplex_faces {r : X.triangulation.Retriangulation}
    {t : Finset ((X.face s).triangulation.ι → ℝ)} :
    t ∈ (X.faceComplex r s).faces ↔ ∃ u ∈ r.complex.faces,
      convexHull ℝ ↑u ⊆ (X.stratumComplex s).space ∧
        LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s) '' ↑u = t := by
  simp [faceComplex_def, Geometry.SimplicialComplex.mem_map_faces, and_assoc]

variable (X) in
/-- A geometric complex `K` in the coordinate space of the face of `X` at `s`, **carried into the
coordinates of `X`** by extending by zero along the inclusion of the vertices of the face
(`Function.ExtendByZero.linearMap`), which is linear and injective. -/
noncomputable def mapExtendByZero (s : X.Idx)
    (K : Geometry.SimplicialComplex ℝ ((X.face s).triangulation.ι → ℝ)) :
    Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ) :=
  K.map (Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s)).toAffineMap
    (Function.ExtendByZero.linearMap_injective ℝ (M := ℝ) (X.faceVertexEmb s).injective).injOn
    fun _ _ => ⟨_, eqOn_refl _ _⟩

theorem mapExtendByZero_def (s : X.Idx)
    (K : Geometry.SimplicialComplex ℝ ((X.face s).triangulation.ι → ℝ)) :
    X.mapExtendByZero s K =
      K.map (Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s)).toAffineMap
        (Function.ExtendByZero.linearMap_injective ℝ (M := ℝ)
          (X.faceVertexEmb s).injective).injOn
        fun _ _ => ⟨_, eqOn_refl _ _⟩ :=
  (rfl)

/-- The simplices of a complex on the face of `X` at `s`, carried into the coordinates of `X`, are
the extensions by zero of its simplices. -/
@[simp]
theorem mem_mapExtendByZero_faces
    {K : Geometry.SimplicialComplex ℝ ((X.face s).triangulation.ι → ℝ)}
    {t : Finset (X.triangulation.ι → ℝ)} :
    t ∈ (X.mapExtendByZero s K).faces ↔
      ∃ u ∈ K.faces, Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s) '' ↑u = t := by
  simp [mapExtendByZero_def]

/-- The underlying space of a complex on the face of `X` at `s`, carried into the coordinates of
`X`, is the extension by zero of its underlying space. -/
@[simp]
theorem space_mapExtendByZero
    (K : Geometry.SimplicialComplex ℝ ((X.face s).triangulation.ι → ℝ)) :
    (X.mapExtendByZero s K).space =
      Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s) '' K.space := by
  simp [mapExtendByZero_def]

/-- A complex on the face of `X` at `s`, carried into the coordinates of `X`, has finitely many
simplices exactly when it has. -/
@[simp]
theorem finite_faces_mapExtendByZero_iff
    {K : Geometry.SimplicialComplex ℝ ((X.face s).triangulation.ι → ℝ)} :
    (X.mapExtendByZero s K).faces.Finite ↔ K.faces.Finite := by
  rw [mapExtendByZero_def]
  exact Geometry.SimplicialComplex.finite_faces_map_iff

/-- Carrying complexes on the face of `X` at `s` into the coordinates of `X` preserves
subdivision. -/
theorem _root_.Geometry.SimplicialComplex.IsSubdivision.mapExtendByZero
    {K K' : Geometry.SimplicialComplex ℝ ((X.face s).triangulation.ι → ℝ)}
    (h : K'.IsSubdivision K) : (X.mapExtendByZero s K').IsSubdivision (X.mapExtendByZero s K) := by
  rw [mapExtendByZero_def, mapExtendByZero_def]
  exact h.map

/-- Restricting a complex on the face of `X` at `s`, carried into the coordinates of `X`, to the
simplices whose convex hulls lie in the extension by zero of a set `B` gives the carried
restriction of the complex to `B`. -/
theorem restrictConvexHull_mapExtendByZero
    (K : Geometry.SimplicialComplex ℝ ((X.face s).triangulation.ι → ℝ))
    (B : Set ((X.face s).triangulation.ι → ℝ)) :
    (X.mapExtendByZero s K).restrictConvexHull
        (Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s) '' B) =
      X.mapExtendByZero s (K.restrictConvexHull B) := by
  -- `Geometry.SimplicialComplex.restrictConvexHull_map` takes the image under the affine map.
  have hB : Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s) '' B =
      (Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s)).toAffineMap '' B := by
    rw [LinearMap.coe_toAffineMap]
  rw [mapExtendByZero_def, mapExtendByZero_def, hB]
  exact Geometry.SimplicialComplex.restrictConvexHull_map
    (Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s)).toAffineMap
    (Function.ExtendByZero.linearMap_injective ℝ (M := ℝ) (X.faceVertexEmb s).injective).injOn
    fun _ _ => ⟨_, eqOn_refl _ _⟩

/-- **The induced complex in the coordinates of the cell.** Extended by zero along the inclusion
of the vertices of the face of `X` at `s`, the complex induced by `r` on that face is the
complex of the simplices of `r` whose closed simplices lie in the closed stratum of `s`. -/
theorem mapExtendByZero_faceComplex (r : X.triangulation.Retriangulation) (s : X.Idx) :
    X.mapExtendByZero s (X.faceComplex r s) =
      r.complex.restrictConvexHull (X.stratumComplex s).space := by
  rw [mapExtendByZero_def]
  exact Geometry.SimplicialComplex.map_map_of_leftInvOn ((X.leftInvOn_extendByZero_funLeft s).mono
    (Geometry.SimplicialComplex.space_restrictConvexHull_subset.trans inter_subset_right))

/-- A simplex of the complex induced by `r` on the face of `X` at `s`, extended by zero, is a
simplex of `r`. -/
theorem image_extendByZero_mem_faces_of_mem_faceComplex {r : X.triangulation.Retriangulation}
    {t : Finset ((X.face s).triangulation.ι → ℝ)} (ht : t ∈ (X.faceComplex r s).faces) :
    ∃ u ∈ r.complex.faces,
      (Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s)) '' (t : Set _) = u := by
  classical
  have h : t.image (Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s)) ∈
      (X.mapExtendByZero s (X.faceComplex r s)).faces :=
    mem_mapExtendByZero_faces.2 ⟨t, ht, (Finset.coe_image).symm⟩
  rw [mapExtendByZero_faceComplex] at h
  exact ⟨_, Geometry.SimplicialComplex.restrictConvexHull_le h, by simp⟩

/-- A vertex of the complex induced by `r` on the face of `X` at `s`, extended by zero, is a
vertex of `r`. -/
theorem extendByZero_mem_vertices_of_mem_faceComplex {r : X.triangulation.Retriangulation}
    {y : (X.face s).triangulation.ι → ℝ} (hy : y ∈ (X.faceComplex r s).vertices) :
    Function.ExtendByZero.linearMap ℝ ℝ (X.faceVertexEmb s) y ∈ r.complex.vertices := by
  obtain ⟨u, hu, hyu⟩ := image_extendByZero_mem_faces_of_mem_faceComplex
    (Geometry.SimplicialComplex.mem_vertices.1 hy)
  rw [Finset.coe_singleton, image_singleton, ← Finset.coe_singleton, Finset.coe_inj] at hyu
  rw [Geometry.SimplicialComplex.mem_vertices, hyu]
  exact hu

/-- The complex induced by `r` on a face has finitely many simplices. -/
theorem finite_faces_faceComplex (r : X.triangulation.Retriangulation) (s : X.Idx) :
    (X.faceComplex r s).faces.Finite := by
  rw [faceComplex_def, Geometry.SimplicialComplex.finite_faces_map_iff]
  exact r.finite_faces.subset Geometry.SimplicialComplex.restrictConvexHull_le

/-- The complex induced by the trivial retriangulation on the face of `X` at `s` is the coordinate
complex of the face. -/
@[simp]
theorem faceComplex_default (s : X.Idx) :
    X.faceComplex default s = (X.face s).triangulation.K.coordComplex := by
  have := Fintype.ofFinite X.triangulation.ι
  simp only [faceComplex_def, OrderedTriangulation.Retriangulation.default_complex,
    Geometry.SimplicialComplex.restrictConvexHull_space_of_le (stratumComplex_le s)]
  exact (face_coordComplex s).symm

/-- At the greatest stratum, whose face is `X` itself (`PLCell.faceTopIso`), the complex induced
by `r`, extended by zero along the inclusion of vertices, is the complex of `r`. -/
theorem mapExtendByZero_faceComplex_top (r : X.triangulation.Retriangulation) :
    X.mapExtendByZero ⊤ (X.faceComplex r ⊤) = r.complex := by
  rw [mapExtendByZero_faceComplex, stratumComplex_top,
    Geometry.SimplicialComplex.restrictConvexHull_eq_self, r.space_complex]

/-- For a retriangulation compatible with the strata, the complex induced on a face subdivides the
coordinate complex of the face. -/
theorem IsCompatible.faceComplex_isSubdivision {r : X.triangulation.Retriangulation}
    (hr : X.IsCompatible r) (s : X.Idx) :
    (X.faceComplex r s).IsSubdivision (X.face s).triangulation.K.coordComplex := by
  rw [face_coordComplex]
  exact (hr s).map

/-- The **retriangulation induced on a face** by a retriangulation `r` compatible with the strata:
the complex `X.faceComplex r s`, with its vertices ordered as their extensions by zero are ordered
among the vertices of `r`. -/
noncomputable def IsCompatible.faceRetriangulation {r : X.triangulation.Retriangulation}
    (hr : X.IsCompatible r) (s : X.Idx) : (X.face s).triangulation.Retriangulation where
  complex := X.faceComplex r s
  finite_faces := finite_faces_faceComplex r s
  isSubdivision := hr.faceComplex_isSubdivision s
  linearOrder := LinearOrder.lift'
    (fun y => (⟨_, extendByZero_mem_vertices_of_mem_faceComplex y.property⟩ : Vertex r.complex))
    fun y y' h => Vertex.ext <| by
      have h' := congrArg (fun z : Vertex r.complex =>
        LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s) z.val) h
      simpa only [Function.ExtendByZero.funLeft_linearMap ℝ (X.faceVertexEmb s).injective] using h'

@[simp]
theorem IsCompatible.faceRetriangulation_complex {r : X.triangulation.Retriangulation}
    (hr : X.IsCompatible r) (s : X.Idx) :
    (hr.faceRetriangulation s).complex = X.faceComplex r s :=
  (rfl)

/-- The vertices of the retriangulation induced on a face, in the order of its ordered
triangulation, are ordered as their extensions by zero are ordered among the vertices of `r`. -/
@[simp]
theorem IsCompatible.faceRetriangulation_le_iff {r : X.triangulation.Retriangulation}
    (hr : X.IsCompatible r) {y y' : (X.face s).triangulation.ι → ℝ}
    (hy : y ∈ (hr.faceRetriangulation s).complex.vertices)
    (hy' : y' ∈ (hr.faceRetriangulation s).complex.vertices) :
    (⟨y, hy⟩ : (hr.faceRetriangulation s).toOrderedTriangulation.ι) ≤ ⟨y', hy'⟩ ↔
      (⟨_, extendByZero_mem_vertices_of_mem_faceComplex
          (hr.faceRetriangulation_complex s ▸ hy)⟩ : r.toOrderedTriangulation.ι) ≤
        ⟨_, extendByZero_mem_vertices_of_mem_faceComplex
          (hr.faceRetriangulation_complex s ▸ hy')⟩ :=
  -- The order of the face is lifted along the extension by zero (`LinearOrder.lift'`), which has
  -- no lemma stating its order: its comparisons are those of the images by definition.
  Iff.rfl

/-- The retriangulation induced on a face by a retriangulation compatible with the strata is
compatible with the strata of the face. -/
theorem IsCompatible.isCompatible_faceRetriangulation {r : X.triangulation.Retriangulation}
    (hr : X.IsCompatible r) (s : X.Idx) : (X.face s).IsCompatible (hr.faceRetriangulation s) := by
  intro t
  have hts := Geometry.SimplicialComplex.space_mono (stratumComplex_mono t.property)
  have hinj : InjOn (LinearMap.funLeft ℝ ℝ (X.faceVertexEmb s)).toAffineMap
      ((r.complex.restrictConvexHull (X.stratumComplex s).space).space ∪
        (X.stratumComplex t.val).space) :=
    (X.leftInvOn_extendByZero_funLeft s).injOn.mono <| union_subset
      (Geometry.SimplicialComplex.space_restrictConvexHull_subset.trans inter_subset_right) hts
  rw [IsCompatible.faceRetriangulation_complex, face_stratumComplex,
    Geometry.SimplicialComplex.space_map, faceComplex_def,
    Geometry.SimplicialComplex.restrictConvexHull_map _ hinj fun _ _ => ⟨_, eqOn_refl _ _⟩]
  simp only [Geometry.SimplicialComplex.restrictConvexHull_restrictConvexHull,
    inter_eq_right.2 hts]
  exact (hr t.val).map

/-- The retriangulation induced on a face by the trivial retriangulation has the coordinate
complex of the face as its complex. -/
theorem isCompatible_default_faceRetriangulation_complex (s : X.Idx) :
    ((isCompatible_default (X := X)).faceRetriangulation s).complex =
      (default : (X.face s).triangulation.Retriangulation).complex := by
  simp

/-- Extending by zero along the inclusion of the vertices of the face of `X` at `s` carries the
stratum complex of a stratum `t` of the face to the stratum complex of `t` in `X`. -/
theorem mapExtendByZero_face_stratumComplex (t : (X.face s).Idx) :
    X.mapExtendByZero s ((X.face s).stratumComplex t) = X.stratumComplex t.val := by
  rw [mapExtendByZero_def, face_stratumComplex]
  exact Geometry.SimplicialComplex.map_map_of_leftInvOn ((X.leftInvOn_extendByZero_funLeft s).mono
    (Geometry.SimplicialComplex.space_mono (stratumComplex_mono t.property)))

variable (s) in
/-- Extending by zero along the inclusion of the vertices of the face of `X` at `s` carries the
coordinate complex of the face to the stratum complex of `s`. -/
theorem mapExtendByZero_face_coordComplex :
    X.mapExtendByZero s (X.face s).triangulation.K.coordComplex = X.stratumComplex s := by
  simpa only [stratumComplex_top, coe_top_face] using
    mapExtendByZero_face_stratumComplex (s := s) ⊤

/-- A retriangulation of the face of `X` at `s`, carried into the coordinates of `X` by extension
by zero along the inclusion of the vertices of the face, subdivides the stratum complex of `s`. -/
theorem mapExtendByZero_isSubdivision (ρ : (X.face s).triangulation.Retriangulation) :
    (X.mapExtendByZero s ρ.complex).IsSubdivision (X.stratumComplex s) := by
  rw [← mapExtendByZero_face_coordComplex]
  exact ρ.isSubdivision.mapExtendByZero

/-- Let `ρ` be a retriangulation of the face of `X` at `s` compatible with the strata of the face,
carried into the coordinates of `X` by extension by zero. For a stratum `u` of the face, the
simplices of `ρ` whose closed simplices lie in the closed stratum of `u` in `X` subdivide the
stratum complex of `u` in `X`. -/
theorem IsCompatible.mapExtendByZero_restrictConvexHull_isSubdivision
    {ρ : (X.face s).triangulation.Retriangulation} (hρ : (X.face s).IsCompatible ρ)
    (u : (X.face s).Idx) :
    ((X.mapExtendByZero s ρ.complex).restrictConvexHull
      (X.stratumComplex u.val).space).IsSubdivision (X.stratumComplex u.val) := by
  rw [← mapExtendByZero_face_stratumComplex u, space_mapExtendByZero,
    restrictConvexHull_mapExtendByZero]
  exact (hρ u).mapExtendByZero

end FaceCoordinates

/-! ### Extending compatible retriangulations of the faces -/

/-- **Extension of compatible retriangulations of the boundary faces.** Suppose given, for each
codimension-one stratum `t` of a cell `X` (one covered by `⊤`), a retriangulation `ρ t` of the
face of `X` at `t` compatible with the strata of the face. Suppose that, carried into the
coordinates of `X` by extension by zero, the `ρ t` agree on their overlaps: the simplices of
`ρ t` whose closed simplices lie in the closed stratum of `t'` are simplices of `ρ t'`. Then there
is a retriangulation `r` of `X`, compatible with the strata, whose induced complex on the face at
each such `t` is the complex of `ρ t`. Only the complexes are recovered, not the vertex orders of
the `ρ t`. -/
theorem exists_isCompatible_faceComplex_eq
    (ρ : ∀ t : {t : X.Idx // t ⋖ ⊤}, (X.face t.val).triangulation.Retriangulation)
    (hρ : ∀ t, (X.face t.val).IsCompatible (ρ t))
    (hρρ : ∀ t t', (X.mapExtendByZero t.val (ρ t).complex).restrictConvexHull
        (X.stratumComplex t'.val).space ≤
      X.mapExtendByZero t'.val (ρ t').complex) :
    ∃ r : X.triangulation.Retriangulation,
      X.IsCompatible r ∧ ∀ t, X.faceComplex r t.val = (ρ t).complex := by
  have hLA := fun t : {t : X.Idx // t ⋖ ⊤} => mapExtendByZero_isSubdivision (ρ t)
  obtain ⟨r, -, hrc⟩ :=
    (default : X.triangulation.Retriangulation).exists_isSubdivision_forall_restrictConvexHull_eq
      (fun t => by
        rw [OrderedTriangulation.Retriangulation.default_complex]; exact stratumComplex_le _)
      hLA (fun t => finite_faces_mapExtendByZero_iff.2 (ρ t).finite_faces) hρρ
  refine ⟨r, fun u => ?_, fun t => ?_⟩
  · rcases (le_top : u ≤ ⊤).eq_or_lt with rfl | hu
    · rw [stratumComplex_top, Geometry.SimplicialComplex.restrictConvexHull_eq_self.2
        r.space_complex.le]
      exact r.isSubdivision
    · obtain ⟨t, hut, ht⟩ := exists_le_covBy_of_lt hu
      rw [← inter_eq_right.2 (Geometry.SimplicialComplex.space_mono (stratumComplex_mono hut)),
        ← Geometry.SimplicialComplex.restrictConvexHull_restrictConvexHull, hrc ⟨t, ht⟩]
      exact (hρ ⟨t, ht⟩).mapExtendByZero_restrictConvexHull_isSubdivision
        (⟨u, hut⟩ : (X.face t).Idx)
  · simp only [faceComplex_def, hrc t, mapExtendByZero_def]
    exact Geometry.SimplicialComplex.map_map_of_leftInvOn fun y _ =>
      Function.ExtendByZero.funLeft_linearMap ℝ (X.faceVertexEmb t.val).injective y

end PLCell

end SymplecticGeometry

end
