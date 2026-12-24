/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import SymplecticGeometry.Topology.PL.Triangulation.Retriangulation
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Geometric
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.PolyhedronMap
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.IsPseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# The subcomplex of a retriangulation over a subcomplex

Let `t` be an ordered triangulation of `M`, `A` a subcomplex of `t.K`, and `r` a retriangulation
of `t`. In the barycentric coordinates of `t`, the polyhedron of `A` is the underlying space of
the coordinate subcomplex `t.K.coordSubcomplex A`
(`AbstractSimplicialComplex.space_coordSubcomplex`). The simplices of `r` whose closed simplices
lie in that space form a subcomplex of the vertex scheme of `r`, on the vertices of `r` as a type
of their own (`Geometry.SimplicialComplex.Vertex`): the **subcomplex of `r` over `A`**,
`OrderedTriangulation.Retriangulation.subcomplexOver r A`. It grows with `A`, and is the whole
vertex scheme over `t.K`.

These simplices of `r` subdivide `t.K.coordSubcomplex A`, since `r` subdivides the coordinate
complex of `t` (`Geometry.SimplicialComplex.IsSubdivision.restrictConvexHull`). So the subcomplex
of `r` over `A` is a triangulation of the polyhedron of `A` by `r`:

* its polyhedron in the realization of `r.toOrderedTriangulation` is the set of points that
  correspond, in `M`, to points of the polyhedron of `A`;
* it is a pseudomanifold of dimension `k`, for the order of the vertices of `r`, exactly when
  `A` is. The pseudomanifold conditions pass from `A` to the vertex scheme of its coordinate
  subcomplex, which relabels it along `v ↦ Pi.single v 1`, then to the vertex scheme of its
  subdivision by simplices of `r`
  (`Geometry.SimplicialComplex.IsSubdivision.isPseudomanifold_vertexScheme_iff`), and finally to
  the vertices of `r`, first as a subtype and then as a type of their own. Each step is an
  equivalence.

For a cell `X` and a stratum `s`, the subcomplex of `r` over the subcomplex of `s` is the stratum
subcomplex `SymplecticGeometry.PLCell.stratumSubcomplex r s`.

## Main definitions

* `OrderedTriangulation.Retriangulation.subcomplexOver`: the simplices of a retriangulation lying
  over the polyhedron of a subcomplex, as a subcomplex of its vertex scheme.

## Main results

* `OrderedTriangulation.Retriangulation.mem_subcomplexOver_iff`: its faces.
* `OrderedTriangulation.Retriangulation.mem_realizationPolyhedron_subcomplexOver_iff`: a point of
  the realization of the vertex scheme of `r` lies in the polyhedron of the subcomplex over `A`
  exactly when its image in the coordinate space lies in the coordinate subcomplex of `A`.
* `OrderedTriangulation.Retriangulation.mem_realizationPolyhedron_subcomplexOver_iff_e_symm_mem`:
  the same, read in `M`: the point corresponds to a point of the polyhedron of `A`.
* `OrderedTriangulation.Retriangulation.isPseudomanifold_subcomplexOver_iff`: the subcomplex
  over a subcomplex `A` of `t.K` is a pseudomanifold of dimension `k` exactly when `A` is.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open AbstractSimplicialComplex Set
open Geometry.SimplicialComplex (Vertex)

namespace SymplecticGeometry

namespace OrderedTriangulation

namespace Retriangulation

universe u

variable {M : Type u} [TopologicalSpace M] {t : OrderedTriangulation M}

/-- The **subcomplex of a retriangulation `r` over a subcomplex `A`** of `t.K`: the subcomplex of
the vertex scheme on the vertices of `r` (`Vertex r.complex`) whose faces are the simplices of `r`
whose closed simplices lie in the underlying space of the coordinate subcomplex
`t.K.coordSubcomplex A`, the polyhedron of `A` in barycentric coordinates
(`Retriangulation.mem_subcomplexOver_iff`). It is the restriction of these simplices to the
subtype `r.complex.vertices`, relabelled along `Vertex.equivVertices`. -/
def subcomplexOver (r : t.Retriangulation) (A : PreAbstractSimplicialComplex t.ι) :
    PreAbstractSimplicialComplex (Vertex r.complex) :=
  open Classical in
  (PreAbstractSimplicialComplex.restrict
    (r.complex.restrictConvexHull (t.K.coordSubcomplex A).space).toPreAbstractSimplicialComplex
    r.complex.vertices).map (Vertex.equivVertices r.complex).symm

variable (r : t.Retriangulation) (A : PreAbstractSimplicialComplex t.ι)

theorem subcomplexOver_def [DecidableEq (Vertex r.complex)] :
    r.subcomplexOver A = (PreAbstractSimplicialComplex.restrict
      (r.complex.restrictConvexHull (t.K.coordSubcomplex A).space).toPreAbstractSimplicialComplex
      r.complex.vertices).map (Vertex.equivVertices r.complex).symm := by
  -- The definition relabels with classical decidable equality; any other instance gives the
  -- same family of faces.
  simp only [subcomplexOver]
  congr!

variable {r A} in
/-- A finite set of vertices of `r` is a face of the subcomplex of `r` over `A` exactly when, as a
finite set of points, it is a simplex of `r` whose closed simplex lies in the underlying space of
the coordinate subcomplex of `A`. -/
@[simp]
theorem mem_subcomplexOver_iff {σ : Finset (Vertex r.complex)} :
    σ ∈ r.subcomplexOver A ↔
      σ.map ⟨Vertex.val, Vertex.val_injective⟩ ∈ r.complex.faces ∧
        convexHull ℝ (σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Set (t.ι → ℝ)) ⊆
          (t.K.coordSubcomplex A).space := by
  classical
  rw [subcomplexOver_def, PreAbstractSimplicialComplex.mem_map_equiv_symm_iff,
    PreAbstractSimplicialComplex.mem_restrict_iff_map, Finset.map_map,
    Vertex.equivVertices_toEmbedding_trans_subtype, ← PreAbstractSimplicialComplex.mem_faces,
    Geometry.SimplicialComplex.mem_restrictConvexHull_faces]

/-- The subcomplex of `r` over `A` is a subcomplex of the vertex scheme on the vertices of `r`,
the complex of the ordered triangulation that `r` gives. -/
theorem subcomplexOver_le :
    r.subcomplexOver A ≤ (Vertex.vertexScheme r.complex).toPreAbstractSimplicialComplex :=
  fun _ hσ => AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.2 <|
    Vertex.mem_vertexScheme_iff.2 (mem_subcomplexOver_iff.1 hσ).1

/-- The subcomplex of `r` over `A` is monotone in `A`. -/
theorem subcomplexOver_mono {A B : PreAbstractSimplicialComplex t.ι} (h : A ≤ B) :
    r.subcomplexOver A ≤ r.subcomplexOver B := fun _ hσ => by
  obtain ⟨hσr, hσA⟩ := mem_subcomplexOver_iff.1 hσ
  exact mem_subcomplexOver_iff.2 ⟨hσr, hσA.trans
    (Geometry.SimplicialComplex.space_mono (AbstractSimplicialComplex.coordSubcomplex_mono h))⟩

/-- Over a precomplex containing `t.K`, the subcomplex of `r` is the whole vertex scheme on the
vertices of `r`. -/
theorem subcomplexOver_of_le {A : PreAbstractSimplicialComplex t.ι}
    (h : t.K.toPreAbstractSimplicialComplex ≤ A) :
    r.subcomplexOver A = (Vertex.vertexScheme r.complex).toPreAbstractSimplicialComplex := by
  classical
  rw [subcomplexOver_def, AbstractSimplicialComplex.coordSubcomplex_eq_coordComplex h,
    Geometry.SimplicialComplex.restrictConvexHull_eq_self.2 r.space_complex.le,
    ← Geometry.SimplicialComplex.vertexScheme_toPreAbstractSimplicialComplex,
    Vertex.vertexScheme_toPreAbstractSimplicialComplex]

/-- Over the whole complex `t.K`, the subcomplex of `r` is the vertex scheme on the vertices
of `r`. -/
@[simp]
theorem subcomplexOver_toPreAbstractSimplicialComplex :
    r.subcomplexOver t.K.toPreAbstractSimplicialComplex =
      (Vertex.vertexScheme r.complex).toPreAbstractSimplicialComplex :=
  r.subcomplexOver_of_le le_rfl

variable {r A}

/-- A point of the realization of the vertex scheme on the vertices of `r` lies in the polyhedron
of the subcomplex of `r` over `A` exactly when its image in the coordinate space, through the
realization of Tau Ceti's vertex scheme of `r.complex` (`Vertex.realizationHomeomorph`), lies in
the coordinate subcomplex of `A`. -/
theorem mem_realizationPolyhedron_subcomplexOver_iff
    (y : Realization (Vertex.vertexScheme r.complex)) :
    y ∈ realizationPolyhedron (Vertex.vertexScheme r.complex) (r.subcomplexOver A) ↔
      r.complex.realizationToAmbient (Vertex.realizationHomeomorph r.complex y) ∈
        (t.K.coordSubcomplex A).space := by
  classical
  have hf : Function.Injective (Vertex.toVertexScheme r.complex) := by
    rw [Vertex.coe_toVertexScheme]
    exact (Vertex.equivVertices r.complex).injective
  rw [← (Vertex.toVertexScheme r.complex).realizationMap_mem_realizationPolyhedron_map_iff hf,
    ← Vertex.realizationHomeomorph_apply, subcomplexOver_def,
    PreAbstractSimplicialComplex.map_map, Vertex.coe_toVertexScheme, Equiv.self_comp_symm,
    PreAbstractSimplicialComplex.map_id,
    Geometry.SimplicialComplex.mem_realizationPolyhedron_restrict_iff
      Geometry.SimplicialComplex.restrictConvexHull_le,
    (r.isSubdivision.restrictConvexHull (t.K.coordSubcomplex_le A)).space_eq]

/-- A point `y` of the realization of `r.toOrderedTriangulation` lies in the polyhedron of the
subcomplex of `r` over `A` exactly when `t.e.symm` sends the point of `M` that it represents
into the polyhedron of `A`, that is, when that point lies in the image under `t.e` of the
polyhedron of `A`. -/
theorem mem_realizationPolyhedron_subcomplexOver_iff_e_symm_mem
    (y : Realization r.toOrderedTriangulation.K) :
    y ∈ realizationPolyhedron r.toOrderedTriangulation.K (r.subcomplexOver A) ↔
      t.e.symm (r.toOrderedTriangulation.e y) ∈ t.K.realizationPolyhedron A := by
  rw [toOrderedTriangulation_e_apply,
    ← AbstractSimplicialComplex.coe_mem_space_coordSubcomplex_iff, coe_e_symm_homeomorph_apply]
  exact mem_realizationPolyhedron_subcomplexOver_iff y

/-- **The subcomplex over `A` is a pseudomanifold exactly when `A` is.** For a subcomplex `A`
of `t.K`, the subcomplex of `r` over `A`, on the vertices of `r` with the order that `r` gives
them, is a pseudomanifold of dimension `k` exactly when `A` is, for the order of the vertices
of `t`. -/
theorem isPseudomanifold_subcomplexOver_iff (hA : A ≤ t.K.toPreAbstractSimplicialComplex)
    {k : ℕ} : (r.subcomplexOver A).IsPseudomanifold k ↔ A.IsPseudomanifold k := by
  classical
  -- The coordinate space is normed with the sup norm, which needs a `Fintype` instance.
  have := Fintype.ofFinite t.ι
  -- The pseudomanifold conditions on the vertex schemes below, and on the subtype of the vertices
  -- of `r`, do not depend on the linear orders chosen there.
  let : LinearOrder r.complex.vertices := IsWellOrder.linearOrder WellOrderingRel
  let : LinearOrder (t.K.coordSubcomplex A).vertices := IsWellOrder.linearOrder WellOrderingRel
  let : LinearOrder (r.complex.restrictConvexHull (t.K.coordSubcomplex A).space).vertices :=
    IsWellOrder.linearOrder WellOrderingRel
  have h := r.isSubdivision.restrictConvexHull (t.K.coordSubcomplex_le A)
  open Geometry.SimplicialComplex in
  rw [subcomplexOver_def, PreAbstractSimplicialComplex.isPseudomanifold_map_iff
      (Vertex.equivVertices r.complex).symm.injective,
    ← PreAbstractSimplicialComplex.isPseudomanifold_iff_of_map_eq_map Subtype.val_injective
      Subtype.val_injective ((Geometry.SimplicialComplex.map_val_vertexScheme _).trans
        (PreAbstractSimplicialComplex.map_val_restrict_of_vertices_subset
          vertices_toPreAbstractSimplicialComplex_restrictConvexHull_subset).symm),
    h.isPseudomanifold_vertexScheme_iff
      (r.finite_faces.subset Geometry.SimplicialComplex.restrictConvexHull_le)]
  exact PreAbstractSimplicialComplex.isPseudomanifold_iff_of_map_eq_map Subtype.val_injective
    (Pi.single_left_injective (one_ne_zero (α := ℝ)))
    ((Geometry.SimplicialComplex.map_val_vertexScheme _).trans
      (AbstractSimplicialComplex.toPreAbstractSimplicialComplex_coordSubcomplex_of_le hA))

end Retriangulation

end OrderedTriangulation

end SymplecticGeometry

end
