/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
import SymplecticGeometry.Topology.ContinuousMap.Basic

/-!
# A precomplex as a simplicial complex on its own vertices

A precomplex `P` on `ι` (a `PreAbstractSimplicialComplex`, a family of faces closed under
nonempty subsets) need not contain every singleton, so it is not an `AbstractSimplicialComplex`
on `ι`. On its own vertex set `P.vertices`, the `v` with `{v} ∈ P`, it is one:
`PreAbstractSimplicialComplex.toComplexOnVertices` is Tau Ceti's
`PreAbstractSimplicialComplex.restrict` of `P` to its vertices, made a complex.

For a subcomplex `P ≤ K` of an abstract simplicial complex, the inclusion of vertices is a
simplicial map `PreAbstractSimplicialComplex.verticesInclusion` into `K`, and its realization is a
homeomorphism onto the polyhedron of `P`, the subspace of the realization of `K` of the points
whose barycentric coordinates are supported on a face of `P`
(`PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron`, from Tau Ceti's
`PreAbstractSimplicialComplex.realizationRelabelingHomeomorph`). A simplicial map `f : K → K'`
that sends `P` into a subcomplex `P'` of `K'` restricts to a simplicial map of these complexes on
vertices, and its realization restricts to a map of polyhedra; the homeomorphisms carry the one to
the other.

## Main definitions

* `PreAbstractSimplicialComplex.toComplexOnVertices`: a precomplex as an abstract simplicial
  complex on its own vertices.
* `PreAbstractSimplicialComplex.toComplexOnVerticesMap`: for `f : ι → κ` with `P.map f ≤ P'`, the
  restriction of `f` to the vertices, as a simplicial map.
* `PreAbstractSimplicialComplex.verticesInclusion`: for `P ≤ K`, the inclusion of vertices, as a
  simplicial map into `K`.
* `PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron`: the realization of
  `P.toComplexOnVertices` is the polyhedron of `P` in the realization of `K`.
* `PreAbstractSimplicialComplex.SimplicialMap.polyhedronMap`: for a simplicial map `f : K → K'`
  with `P.map f ≤ P'`, the realization of `f` restricted to the polyhedra of `P` and `P'`.

## Main results

* `PreAbstractSimplicialComplex.SimplicialMap.mapsTo_realizationMap_realizationPolyhedron`: for
  `P.map f ≤ P'`, the realization of `f` maps the polyhedron of `P` into that of `P'`.
* `realizationHomeomorphPolyhedron_realizationMap_toComplexOnVerticesMap`, in the namespace
  `PreAbstractSimplicialComplex`: the homeomorphisms onto the polyhedra carry the realization of
  `toComplexOnVerticesMap f` to `f.polyhedronMap`.
-/

public section

noncomputable section

open AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-- A precomplex `P` as an abstract simplicial complex on its vertices: its faces are the faces of
`P`. The restriction of `P` to its vertices contains every singleton, so it is a complex. -/
def toComplexOnVertices (P : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex P.vertices :=
  toAbstractSimplicialComplex P.vertices (P.restrict P.vertices) fun v ↦ by
    rw [mem_faces, mem_restrict_iff_map, Finset.map_singleton]
    exact mem_vertices.mp v.property

/-- Forgetting singletons, `P.toComplexOnVertices` is the restriction of `P` to its vertices. -/
@[simp]
theorem toComplexOnVertices_toPreAbstractSimplicialComplex (P : PreAbstractSimplicialComplex ι) :
    P.toComplexOnVertices.toPreAbstractSimplicialComplex = P.restrict P.vertices :=
  (rfl)

/-- The faces of `P.toComplexOnVertices` are the faces of `P`, read on its vertices. -/
@[simp]
theorem mem_toComplexOnVertices_iff {P : PreAbstractSimplicialComplex ι} {σ : Finset P.vertices} :
    σ ∈ P.toComplexOnVertices ↔ σ.map (Function.Embedding.subtype _) ∈ P := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    toComplexOnVertices_toPreAbstractSimplicialComplex]
  exact mem_restrict_iff_map _ _ σ

/-- Relabeling the faces of `P.toComplexOnVertices` into `ι` gives back `P`. -/
theorem map_val_toComplexOnVertices [DecidableEq ι] (P : PreAbstractSimplicialComplex ι) :
    P.toComplexOnVertices.toPreAbstractSimplicialComplex.map (Subtype.val : P.vertices → ι) = P :=
  map_val_restrict_of_vertices_subset subset_rfl

variable {P : PreAbstractSimplicialComplex ι}

/-- Each face of `P` is the vertex set of a face of `P.toComplexOnVertices`. -/
theorem exists_mem_toComplexOnVertices_map_eq {σ : Finset ι} (hσ : σ ∈ P) :
    ∃ τ ∈ P.toComplexOnVertices, τ.map (Function.Embedding.subtype _) = σ := by
  classical
  have h := Finset.subtype_map_of_mem fun _ hv ↦ coe_subset_vertices hσ hv
  exact ⟨σ.subtype (· ∈ P.vertices), mem_toComplexOnVertices_iff.mpr (h.symm ▸ hσ), h⟩

section Map

variable {κ : Type*} [DecidableEq κ] {P' : PreAbstractSimplicialComplex κ}
  [DecidableEq P'.vertices]

/-- For precomplexes `P` on `ι` and `P'` on `κ`, a map `f : ι → κ` with `P.map f ≤ P'` sends the
vertices of `P` to vertices of `P'`. This is its restriction to the vertices, as a simplicial map
from `P.toComplexOnVertices` to `P'.toComplexOnVertices`. -/
def toComplexOnVerticesMap (f : ι → κ) (h : P.map f ≤ P') :
    SimplicialMap P.toComplexOnVertices.toPreAbstractSimplicialComplex
      P'.toComplexOnVertices.toPreAbstractSimplicialComplex where
  toFun v := ⟨f v, mem_vertices.mpr <|
    h (singleton_mem_map_iff.mpr ⟨v, mem_vertices.mp v.property, rfl⟩)⟩
  map_face' σ hσ := by
    classical
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_toComplexOnVertices_iff]
    refine h (mem_map_iff.mpr ⟨_, mem_toComplexOnVertices_iff.mp hσ, ?_⟩)
    simp only [Finset.map_eq_image, Finset.image_image, Function.Embedding.coe_subtype]
    rfl

/-- The simplicial map `toComplexOnVerticesMap f h` is `f` on each vertex. -/
@[simp]
theorem coe_toComplexOnVerticesMap_apply (f : ι → κ) (h : P.map f ≤ P') (v : P.vertices) :
    (toComplexOnVerticesMap f h v : κ) = f v :=
  (rfl)

end Map

variable [DecidableEq ι] {K : AbstractSimplicialComplex ι}
  (hP : P ≤ K.toPreAbstractSimplicialComplex)

/-- For a subcomplex `P ≤ K`, the inclusion of the vertices of `P` into those of `K`, as a
simplicial map from `P.toComplexOnVertices` to `K`. -/
def verticesInclusion :
    SimplicialMap P.toComplexOnVertices.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' σ hσ := hP (by
    rw [← Function.Embedding.coe_subtype (· ∈ P.vertices), ← Finset.map_eq_image]
    exact mem_toComplexOnVertices_iff.mp hσ)

/-- The inclusion of the vertices of `P ≤ K` is `Subtype.val`. -/
@[simp]
theorem coe_verticesInclusion : ⇑(verticesInclusion hP) = Subtype.val :=
  (rfl)

/-- The **polyhedron of a subcomplex**. For `P ≤ K`, the realization of `P.toComplexOnVertices`
is homeomorphic to the subspace of the realization of `K` of the points whose barycentric
coordinates are supported on a face of `P`. -/
def realizationHomeomorphPolyhedron :
    Realization P.toComplexOnVertices ≃ₜ realizationPolyhedron K P :=
  P.toComplexOnVertices.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Function.Embedding.subtype _) (map_val_toComplexOnVertices P) rfl hP |>.trans
    (Homeomorph.setCongr (realizationPolyhedron_def K P).symm)

/-- The barycentric coordinates of the image of `x` in the polyhedron of `P` are those of `x`,
pushed forward along the inclusion of vertices. This is not a `simp` lemma: `simp` proves it from
`coe_realizationHomeomorphPolyhedron_apply`, `SimplicialMap.realizationMap_val` and
`coe_verticesInclusion`. -/
theorem realizationHomeomorphPolyhedron_val (x : Realization P.toComplexOnVertices) :
    ((realizationHomeomorphPolyhedron hP x : Realization K) : ι →₀ ℝ) =
      Finsupp.mapDomain Subtype.val x.val := by
  rw [realizationHomeomorphPolyhedron, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact P.toComplexOnVertices.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _
    (map_val_toComplexOnVertices P) rfl hP x

/-- The homeomorphism onto the polyhedron of `P` is the realization of the inclusion of
vertices. -/
@[simp]
theorem coe_realizationHomeomorphPolyhedron_apply (x : Realization P.toComplexOnVertices) :
    (realizationHomeomorphPolyhedron hP x : Realization K) =
      (verticesInclusion hP).realizationMap x :=
  Subtype.ext <| (realizationHomeomorphPolyhedron_val hP x).trans <| by
    rw [SimplicialMap.realizationMap_val, coe_verticesInclusion]

section Map

variable {κ : Type*} [DecidableEq κ] {K' : AbstractSimplicialComplex κ}
  {P' : PreAbstractSimplicialComplex κ} [DecidableEq P'.vertices]
  (hP' : P' ≤ K'.toPreAbstractSimplicialComplex)
  (f : SimplicialMap K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)

/-- Restricting `f` to the vertices of `P` and including the vertices of `P'` into `K'` is
including the vertices of `P` into `K` and then applying `f`. -/
theorem verticesInclusion_comp_toComplexOnVerticesMap (h : P.map f ≤ P') :
    (verticesInclusion hP').comp (toComplexOnVerticesMap f h) = f.comp (verticesInclusion hP) :=
  DFunLike.ext _ _ fun _ ↦ by
    simp only [SimplicialMap.comp_apply, coe_verticesInclusion, coe_toComplexOnVerticesMap_apply]

omit [DecidableEq ι] [DecidableEq P'.vertices] in
/-- For a simplicial map `f : K → K'` and families of faces `P` of `K` and `P'` of `K'` with
`P.map f ≤ P'`, the realization of `f` sends the polyhedron of `P` into that of `P'`. -/
theorem SimplicialMap.mapsTo_realizationMap_realizationPolyhedron (h : P.map f ≤ P') :
    Set.MapsTo f.realizationMap (realizationPolyhedron K P) (realizationPolyhedron K' P') :=
  fun x hx ↦ mem_realizationPolyhedron.mpr <| h <| by
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    exact mem_map_iff.mpr ⟨_, mem_realizationPolyhedron.mp hx, rfl⟩

omit [DecidableEq ι] [DecidableEq P'.vertices] in
/-- For a simplicial map `f : K → K'` and families of faces `P` of `K` and `P'` of `K'` with
`P.map f ≤ P'`, the realization of `f` restricted to a continuous map from the polyhedron of `P`
to that of `P'` (`SimplicialMap.mapsTo_realizationMap_realizationPolyhedron`). -/
def SimplicialMap.polyhedronMap (h : P.map f ≤ P') :
    C(realizationPolyhedron K P, realizationPolyhedron K' P') where
  toFun := Subtype.map f.realizationMap (f.mapsTo_realizationMap_realizationPolyhedron h)
  continuous_toFun := f.realizationMap.continuous.subtype_map _

omit [DecidableEq ι] [DecidableEq P'.vertices] in
/-- The map of polyhedra of `f` is the realization of `f`. -/
@[simp]
theorem SimplicialMap.coe_polyhedronMap_apply (h : P.map f ≤ P')
    (x : realizationPolyhedron K P) :
    (f.polyhedronMap h x : Realization K') = f.realizationMap x :=
  (rfl)

/-- The homeomorphisms onto the polyhedra carry the realization of the restriction of `f` to the
vertices to the map of polyhedra of `f`. -/
theorem realizationHomeomorphPolyhedron_realizationMap_toComplexOnVerticesMap (h : P.map f ≤ P')
    (x : Realization P.toComplexOnVertices) :
    realizationHomeomorphPolyhedron hP' ((toComplexOnVerticesMap f h).realizationMap x) =
      f.polyhedronMap h (realizationHomeomorphPolyhedron hP x) := by
  refine Subtype.ext ?_
  rw [coe_realizationHomeomorphPolyhedron_apply, SimplicialMap.coe_polyhedronMap_apply,
    coe_realizationHomeomorphPolyhedron_apply, ← ContinuousMap.comp_apply,
    ← SimplicialMap.realizationMap_comp, verticesInclusion_comp_toComplexOnVerticesMap,
    SimplicialMap.realizationMap_comp, ContinuousMap.comp_apply]

end Map

/-- For `P ≤ Q`, the map of polyhedra of the identity of `K` is the inclusion of the polyhedron of
`P` into that of `Q`. -/
theorem SimplicialMap.polyhedronMap_id {Q : PreAbstractSimplicialComplex ι}
    (hid : P.map (SimplicialMap.id K.toPreAbstractSimplicialComplex) ≤ Q) (h : P ≤ Q) :
    (SimplicialMap.id K.toPreAbstractSimplicialComplex).polyhedronMap hid =
      ContinuousMap.inclusion (s := realizationPolyhedron K P)
        (t := realizationPolyhedron K Q)
        (realizationPolyhedron_mono h) := by
  ext x : 2
  rw [coe_polyhedronMap_apply, realizationMap_id, ContinuousMap.id_apply,
    ContinuousMap.inclusion_apply]

end PreAbstractSimplicialComplex

end
