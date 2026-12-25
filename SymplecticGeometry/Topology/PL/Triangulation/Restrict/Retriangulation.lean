/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import SymplecticGeometry.Topology.PL.Triangulation.Retriangulation
public import SymplecticGeometry.Topology.PL.Triangulation.Stratified
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Geometric
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.PolyhedronMap
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.IsPseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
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
  equivalence;
* for a family of subcomplexes `A` of `t.K` indexed by a preorder, with `A s` pure of dimension
  `d` and containing `A u` for `u < s`, the boundary subcomplex of `A s`, as a pseudomanifold
  of dimension `d`, is spanned by the `A u` with `u < s` exactly when the same holds for the
  subcomplexes of `r` over them. Both conditions say that a closed simplex of `A s`, or of `r`
  over `A s`, lies in the boundary of the polyhedron of `A s` exactly when it lies in the union
  of the polyhedra of the `A u`: for the simplices of `r` by
  `Geometry.SimplicialComplex.IsSubdivision.mem_pseudomanifoldBoundary_iff`, and in both cases
  because a closed simplex lying in that union lies in one of the polyhedra, the one that
  contains its centroid
  (`Geometry.SimplicialComplex.exists_convexHull_subset_of_subset_biUnion_space`).
  The condition passes from the simplices of `r` to those of `A s` because each closed simplex
  of `A s` is a union of closed simplices of `r`
  (`Geometry.SimplicialComplex.IsSubdivision.convexHull_subset_of_forall`), and back because the
  condition on `A s` makes the two sets equal.

For a cell `X` and a stratum `s`, the subcomplex of `r` over the subcomplex of `s` is the stratum
subcomplex `SymplecticGeometry.PLCell.stratumSubcomplex r s`.

The last section reads the strata of a stratified PL triangulation `T`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`) on a retriangulation `r` of
its triangulation: a point of `M` lies in the closed stratum of `s` exactly when it corresponds to
a point of the polyhedron of the subcomplex of `r` over the subcomplex of `s` in `T`.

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
* `OrderedTriangulation.Retriangulation.mem_pseudomanifoldBoundary_subcomplexOver_iff`: the
  boundary subcomplex of the subcomplex over a pure subcomplex `A`, read on closed simplices.
* `OrderedTriangulation.Retriangulation.forall_mem_pseudomanifoldBoundary_subcomplexOver_iff`:
  at an index, the boundary condition of a cell holds for a family of subcomplexes exactly when
  it holds for the subcomplexes of `r` over them; in the same namespace,
  `forall_forall_mem_pseudomanifoldBoundary_subcomplexOver_iff` gives it for the whole family.
* `OrderedTriangulation.StratifiedPLTriangulation.stratum_le_iff_mem_subcomplexOver`: the closed
  strata of a stratified PL triangulation, read on a retriangulation of its triangulation.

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
  rw [← AbstractSimplicialComplex.coe_mem_space_coordSubcomplex_iff (t.e.symm _),
    ← coord_apply, coord_toOrderedTriangulation_e_apply]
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
          (vertices_toPreAbstractSimplicialComplex.trans_subset
            (vertices_mono restrictConvexHull_le))).symm),
    h.isPseudomanifold_vertexScheme_iff
      (r.finite_faces.subset Geometry.SimplicialComplex.restrictConvexHull_le)]
  exact PreAbstractSimplicialComplex.isPseudomanifold_iff_of_map_eq_map Subtype.val_injective
    (Pi.single_left_injective (one_ne_zero (α := ℝ)))
    ((Geometry.SimplicialComplex.map_val_vertexScheme _).trans
      (AbstractSimplicialComplex.toPreAbstractSimplicialComplex_coordSubcomplex_of_le hA))

/-- For a subcomplex `A` of `t.K`, pure of dimension `k`, a face of the subcomplex of `r` over `A`
lies in its boundary subcomplex, as a pseudomanifold of dimension `k`, exactly when its closed
simplex is covered by the convex hulls of the faces in the boundary subcomplex of the coordinate
subcomplex of `A`. -/
theorem mem_pseudomanifoldBoundary_subcomplexOver_iff (hA : A ≤ t.K.toPreAbstractSimplicialComplex)
    {k : ℕ} (hk : A.IsPure k) {σ : Finset (Vertex r.complex)} (hσ : σ ∈ r.subcomplexOver A) :
    σ ∈ (r.subcomplexOver A).pseudomanifoldBoundary k ↔
      convexHull ℝ (σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Set (t.ι → ℝ)) ⊆
        ⋃ ρ ∈ (t.K.coordSubcomplex A).pseudomanifoldBoundary k,
          convexHull ℝ (ρ : Set (t.ι → ℝ)) := by
  classical
  -- The results on subdivisions of pure complexes are stated in normed spaces.
  have := Fintype.ofFinite t.ι
  have hLf := Geometry.SimplicialComplex.locallyFinite_convexHull_of_finite
    (r.finite_faces.subset fun _ h => Geometry.SimplicialComplex.restrictConvexHull_le
      (B := (t.K.coordSubcomplex A).space) h)
  have hσL : σ.map ⟨Vertex.val, Vertex.val_injective⟩ ∈
      (r.complex.restrictConvexHull (t.K.coordSubcomplex A).space).faces :=
    Geometry.SimplicialComplex.mem_restrictConvexHull_faces.2 (mem_subcomplexOver_iff.1 hσ)
  have hpure := (AbstractSimplicialComplex.isPure_coordSubcomplex_iff hA).2 hk
  rw [subcomplexOver_def, PreAbstractSimplicialComplex.pseudomanifoldBoundary_map
      (Vertex.equivVertices r.complex).symm.injective,
    PreAbstractSimplicialComplex.mem_map_equiv_symm_iff,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_restrict
      (Geometry.SimplicialComplex.vertices_toPreAbstractSimplicialComplex.trans_subset
        (Geometry.SimplicialComplex.vertices_mono
          Geometry.SimplicialComplex.restrictConvexHull_le)),
    PreAbstractSimplicialComplex.mem_restrict_iff_map, Finset.map_map,
    Vertex.equivVertices_toEmbedding_trans_subtype]
  exact (r.isSubdivision.restrictConvexHull
    (t.K.coordSubcomplex_le A)).mem_pseudomanifoldBoundary_iff
    hLf hpure hσL

/-- **The boundary condition of a stratified subcomplex passes both ways along a
retriangulation.** Let `A` be a family of precomplexes on the vertices of `t`, indexed by a
preorder, and `s` an index such that `A s` is a subcomplex of `t.K`, pure of dimension `d`, which
contains `A u` for every `u < s`. Then the boundary subcomplex of `A s`, as a pseudomanifold of
dimension `d`, consists of the faces of the `A u` with `u < s` exactly when the same holds for the
subcomplexes of `r` over them. -/
theorem forall_mem_pseudomanifoldBoundary_subcomplexOver_iff {P : Type*} [Preorder P]
    (A : P → PreAbstractSimplicialComplex t.ι) {d : ℕ} {s : P}
    (hAs : A s ≤ t.K.toPreAbstractSimplicialComplex) (hle : ∀ u < s, A u ≤ A s)
    (hd : (A s).IsPure d) :
    (∀ σ, σ ∈ (r.subcomplexOver (A s)).pseudomanifoldBoundary d ↔
        ∃ u < s, σ ∈ r.subcomplexOver (A u)) ↔
      ∀ σ, σ ∈ (A s).pseudomanifoldBoundary d ↔ ∃ u < s, σ ∈ A u := by
  -- Outline: `hR` and `hA` turn the two conditions into statements on closed simplices, of `r`
  -- over `A s` and of `S`: such a simplex lies in `D` exactly when it lies in `U`. The last step
  -- passes between these, as each closed simplex of `S` is a union of closed simplices of `r`.
  classical
  have := Fintype.ofFinite t.ι
  set S := t.K.coordSubcomplex (A s)
  set D := ⋃ ρ ∈ S.pseudomanifoldBoundary d, convexHull ℝ (ρ : Set (t.ι → ℝ))
  set U := ⋃ (u) (_ : u < s), (t.K.coordSubcomplex (A u)).space with hU
  set f : t.ι → t.ι → ℝ := fun v => Pi.single v 1
  have hf : Function.Injective f := (Pi.linearIndependent_single_one _ ℝ).injective
  have hSu : ∀ u < s, t.K.coordSubcomplex (A u) ≤ S :=
    fun u hu => AbstractSimplicialComplex.coordSubcomplex_mono (hle u hu)
  have hUS : U ⊆ S.space :=
    iUnion₂_subset fun u hu => Geometry.SimplicialComplex.space_mono (hSu u hu)
  have hDS : D ⊆ S.space := iUnion₂_subset fun ρ hρ =>
    Geometry.SimplicialComplex.convexHull_subset_space
      (PreAbstractSimplicialComplex.pseudomanifoldBoundary_le _ _ hρ)
  have hpure : S.IsPure d := (AbstractSimplicialComplex.isPure_coordSubcomplex_iff hAs).2 hd
  -- A face of `S` lies in the boundary subcomplex of `S` exactly when its closed simplex lies in
  -- `D`, and in some `coordSubcomplex (A u)` with `u < s` exactly when its closed simplex lies
  -- in `U`.
  have hCD : ∀ ρ ∈ S.faces, ρ ∈ S.pseudomanifoldBoundary d ↔ convexHull ℝ (ρ : Set _) ⊆ D :=
    fun ρ hρ => (Geometry.SimplicialComplex.IsSubdivision.refl S).mem_pseudomanifoldBoundary_iff
      (Geometry.SimplicialComplex.locallyFinite_convexHull_of_finite
        (t.K.finite_faces_coordComplex.subset (t.K.coordSubcomplex_le _))) hpure hρ
  have hCU : ∀ ρ ∈ t.K.coordComplex.faces,
      (∃ u < s, ρ ∈ (t.K.coordSubcomplex (A u)).faces) ↔ convexHull ℝ (ρ : Set _) ⊆ U := by
    intro ρ hρ
    have h := Geometry.SimplicialComplex.exists_mem_restrictConvexHull_faces_iff_convexHull_subset
      (p := (· < s)) (B := fun u => (t.K.coordSubcomplex (A u)).space) hρ
    simp only [Geometry.SimplicialComplex.restrictConvexHull_space_of_le
      (t.K.coordSubcomplex_le _)] at h
    exact h
  have hRU : ∀ σ ∈ r.subcomplexOver (A s),
      (∃ u < s, σ ∈ r.subcomplexOver (A u)) ↔
        convexHull ℝ (σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Set (t.ι → ℝ)) ⊆ U := by
    intro σ hσ
    rw [hU, ← iUnion₂_congr fun u _ =>
        (r.isSubdivision.restrictConvexHull (t.K.coordSubcomplex_le (A u))).space_eq,
      ← Geometry.SimplicialComplex.exists_mem_restrictConvexHull_faces_iff_convexHull_subset
        (mem_subcomplexOver_iff.1 hσ).1]
    simp only [mem_subcomplexOver_iff, Geometry.SimplicialComplex.mem_restrictConvexHull_faces]
  -- Both conditions say that a closed simplex, of `r` or of `S`, lies in `D` exactly when it
  -- lies in `U`.
  have hR : (∀ σ, σ ∈ (r.subcomplexOver (A s)).pseudomanifoldBoundary d ↔
        ∃ u < s, σ ∈ r.subcomplexOver (A u)) ↔
      ∀ σ ∈ r.subcomplexOver (A s),
        convexHull ℝ (σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Set (t.ι → ℝ)) ⊆ D ↔
          convexHull ℝ (σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Set (t.ι → ℝ)) ⊆ U := by
    refine ⟨fun h σ hσ => ?_, fun h σ => ?_⟩
    · rw [← mem_pseudomanifoldBoundary_subcomplexOver_iff hAs hd hσ, ← hRU σ hσ]
      exact h σ
    · by_cases hσ : σ ∈ r.subcomplexOver (A s)
      · rw [mem_pseudomanifoldBoundary_subcomplexOver_iff hAs hd hσ, hRU σ hσ]
        exact h σ hσ
      · exact iff_of_false
          (fun h => hσ (PreAbstractSimplicialComplex.pseudomanifoldBoundary_le _ _ h))
          fun ⟨u, hu, hσu⟩ => hσ (r.subcomplexOver_mono (hle u hu) hσu)
  have hA : (∀ σ, σ ∈ (A s).pseudomanifoldBoundary d ↔ ∃ u < s, σ ∈ A u) ↔
      ∀ ρ ∈ S.faces, convexHull ℝ (ρ : Set (t.ι → ℝ)) ⊆ D ↔
        convexHull ℝ (ρ : Set (t.ι → ℝ)) ⊆ U := by
    have hSf : ∀ u, A u ≤ t.K.toPreAbstractSimplicialComplex →
        (t.K.coordSubcomplex (A u)).toPreAbstractSimplicialComplex = (A u).map f := fun _ hu =>
      AbstractSimplicialComplex.toPreAbstractSimplicialComplex_coordSubcomplex_of_le hu
    -- For a face `σ` of `A s`, the two sides of the condition for `σ` say that the closed simplex
    -- of its image in `S` lies in `D` and in `U`.
    have key : ∀ σ ∈ A s, (σ ∈ (A s).pseudomanifoldBoundary d ↔
          convexHull ℝ (σ.image f : Set (t.ι → ℝ)) ⊆ D) ∧
        ((∃ u < s, σ ∈ A u) ↔ convexHull ℝ (σ.image f : Set (t.ι → ℝ)) ⊆ U) := by
      intro σ hσ
      have hσS : σ.image f ∈ S.faces := by
        rw [PreAbstractSimplicialComplex.mem_faces, hSf s hAs]
        exact PreAbstractSimplicialComplex.image_mem_map_iff hf |>.2 hσ
      refine ⟨?_, ?_⟩
      · rw [← hCD _ hσS, AbstractSimplicialComplex.pseudomanifoldBoundary_coordSubcomplex hAs,
          PreAbstractSimplicialComplex.image_mem_map_iff hf]
      · rw [← hCU _ (t.K.coordSubcomplex_le _ hσS)]
        refine exists_congr fun u => and_congr_right fun hu => ?_
        rw [PreAbstractSimplicialComplex.mem_faces, hSf u ((hle u hu).trans hAs),
          PreAbstractSimplicialComplex.image_mem_map_iff hf]
    refine ⟨fun h ρ hρ => ?_, fun h σ => ?_⟩
    · rw [PreAbstractSimplicialComplex.mem_faces, hSf s hAs,
        PreAbstractSimplicialComplex.mem_map_iff] at hρ
      obtain ⟨σ, hσ, rfl⟩ := hρ
      rw [← (key σ hσ).1, ← (key σ hσ).2]
      exact h σ
    · by_cases hσ : σ ∈ A s
      · rw [(key σ hσ).1, (key σ hσ).2]
        refine h _ ?_
        rw [PreAbstractSimplicialComplex.mem_faces, hSf s hAs]
        exact PreAbstractSimplicialComplex.image_mem_map_iff hf |>.2 hσ
      · exact iff_of_false
          (fun h => hσ (PreAbstractSimplicialComplex.pseudomanifoldBoundary_le _ _ h))
          fun ⟨u, hu, hσu⟩ => hσ (hle u hu hσu)
  rw [hR, hA]
  constructor
  · -- Each closed simplex of `S` is a union of closed simplices of `r`, which lie in `S`.
    intro h ρ hρ
    have hρC := t.K.coordSubcomplex_le _ hρ
    have step : ∀ {X Y : Set (t.ι → ℝ)}, X ⊆ S.space → (∀ σ ∈ r.subcomplexOver (A s),
        convexHull ℝ (σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Set (t.ι → ℝ)) ⊆ X →
          convexHull ℝ (σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Set (t.ι → ℝ)) ⊆ Y) →
        convexHull ℝ (ρ : Set (t.ι → ℝ)) ⊆ X → convexHull ℝ (ρ : Set (t.ι → ℝ)) ⊆ Y :=
      fun hX hXY => r.isSubdivision.convexHull_subset_of_forall (fun τ hτ hτX => by
        obtain ⟨σ, rfl⟩ := Vertex.exists_map_val_eq_of_mem_faces hτ
        exact hXY σ (mem_subcomplexOver_iff.2 ⟨hτ, hτX.trans hX⟩) hτX) hρC
    exact ⟨step hDS fun σ hσ => (h σ hσ).1, step hUS fun σ hσ => (h σ hσ).2⟩
  · -- The condition on `S` says that `D = U`, both being unions of closed simplices of `S`.
    intro h
    have hDU : D = U := by
      refine Subset.antisymm (iUnion₂_subset fun ρ hρ => ?_) (iUnion₂_subset fun u hu => ?_)
      · have hρS := PreAbstractSimplicialComplex.pseudomanifoldBoundary_le _ _ hρ
        exact (h ρ hρS).1 (subset_biUnion_of_mem
          (u := fun ρ : Finset (t.ι → ℝ) => convexHull ℝ (ρ : Set (t.ι → ℝ))) hρ)
      · intro x hx
        obtain ⟨ρ, hρ, hxρ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
        exact (h ρ (hSu u hu hρ)).2 ((Geometry.SimplicialComplex.convexHull_subset_space hρ).trans
          (subset_iUnion₂_of_subset u hu subset_rfl)) hxρ
    exact fun σ _ => hDU ▸ Iff.rfl

/-- **The boundary condition of a stratified subcomplex passes both ways along a
retriangulation**, for the whole family: for a monotone family `A` of subcomplexes of `t.K`
indexed by a preorder, with `A s` pure of dimension `d s`, the boundary subcomplex of each `A s`
consists of the faces of the `A u` with `u < s` exactly when the same holds for the subcomplexes
of `r` over them. -/
theorem forall_forall_mem_pseudomanifoldBoundary_subcomplexOver_iff {P : Type*} [Preorder P]
    (A : P → PreAbstractSimplicialComplex t.ι) (d : P → ℕ)
    (hA : ∀ s, A s ≤ t.K.toPreAbstractSimplicialComplex) (hmono : Monotone A)
    (hd : ∀ s, (A s).IsPure (d s)) :
    (∀ s σ, σ ∈ (r.subcomplexOver (A s)).pseudomanifoldBoundary (d s) ↔
        ∃ u < s, σ ∈ r.subcomplexOver (A u)) ↔
      ∀ s σ, σ ∈ (A s).pseudomanifoldBoundary (d s) ↔ ∃ u < s, σ ∈ A u :=
  forall_congr' fun s => forall_mem_pseudomanifoldBoundary_subcomplexOver_iff A (hA s)
    (fun _ hu => hmono hu.le) (hd s)

end Retriangulation

/-! ### The strata of a stratified PL triangulation on a retriangulation -/

namespace StratifiedPLTriangulation

variable {M : Type*} [TopologicalSpace M] {I : Type*} [Preorder I] {t₀ : OrderedTriangulation M}
  {stratum : M → I} (T : t₀.StratifiedPLTriangulation stratum)

/-- **The strata of a stratified PL triangulation, read on a retriangulation.** For a stratified
PL triangulation `T` and a retriangulation `r` of its triangulation, a point `x` lies in the
closed stratum of `s` exactly when the inverse of the homeomorphism of `r` sends it into the
polyhedron of the subcomplex of `r` over the subcomplex of `s` in `T`. -/
theorem stratum_le_iff_mem_subcomplexOver (r : T.triangulation.Retriangulation) (x : M) (s : I) :
    stratum x ≤ s ↔ r.toOrderedTriangulation.e.symm x ∈
      realizationPolyhedron r.toOrderedTriangulation.K (r.subcomplexOver (T.subcomplex s)) := by
  rw [r.mem_realizationPolyhedron_subcomplexOver_iff_e_symm_mem, Homeomorph.apply_symm_apply,
    T.stratum_le_iff]

end StratifiedPLTriangulation

end OrderedTriangulation

end SymplecticGeometry

end
