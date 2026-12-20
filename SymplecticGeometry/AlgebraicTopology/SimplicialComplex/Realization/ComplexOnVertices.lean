/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction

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
`PreAbstractSimplicialComplex.realizationRelabelingHomeomorph`).

## Main definitions

* `PreAbstractSimplicialComplex.vertices`: the vertices of a precomplex.
* `PreAbstractSimplicialComplex.toComplexOnVertices`: a precomplex as an abstract simplicial
  complex on its own vertices.
* `PreAbstractSimplicialComplex.toComplexOnVerticesInclusion`: for `P ≤ Q`, the inclusion of
  vertices, as a simplicial map.
* `PreAbstractSimplicialComplex.verticesInclusion`: for `P ≤ K`, the inclusion of vertices, as a
  simplicial map into `K`.
* `PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron`: the realization of
  `P.toComplexOnVertices` is the polyhedron of `P` in the realization of `K`.
-/

public section

noncomputable section

open AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-- The vertices of a precomplex: the `v` whose singleton is a face. -/
def vertices (P : PreAbstractSimplicialComplex ι) : Set ι :=
  {v | ({v} : Finset ι) ∈ P}

/-- A vertex of a precomplex is a `v` whose singleton is a face. -/
@[simp]
theorem mem_vertices {P : PreAbstractSimplicialComplex ι} {v : ι} :
    v ∈ P.vertices ↔ ({v} : Finset ι) ∈ P :=
  Iff.rfl

/-- A precomplex with fewer faces has fewer vertices. -/
theorem vertices_mono {P Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) :
    P.vertices ⊆ Q.vertices :=
  fun _ hv ↦ h hv

/-- Every vertex of a face of `P` is a vertex of `P`. -/
theorem coe_subset_vertices {P : PreAbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ P) :
    (σ : Set ι) ⊆ P.vertices :=
  fun _ hv ↦ singleton_mem_of_mem hσ hv

/-- A precomplex `P` as an abstract simplicial complex on its vertices: its faces are the faces of
`P`. The restriction of `P` to its vertices contains every singleton, so it is a complex. -/
def toComplexOnVertices (P : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex P.vertices :=
  toAbstractSimplicialComplex P.vertices (P.restrict P.vertices) fun v ↦ by
    rw [mem_faces, mem_restrict_iff_map, Finset.map_singleton]
    exact v.property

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
  map_val_restrict fun _ hσ ↦ coe_subset_vertices hσ

variable {P : PreAbstractSimplicialComplex ι}

/-- Each face of `P` is the vertex set of a face of `P.toComplexOnVertices`. -/
theorem exists_mem_toComplexOnVertices_map_eq {σ : Finset ι} (hσ : σ ∈ P) :
    ∃ τ ∈ P.toComplexOnVertices, τ.map (Function.Embedding.subtype _) = σ := by
  classical
  have h := Finset.subtype_map_of_mem fun _ hv ↦ coe_subset_vertices hσ hv
  exact ⟨σ.subtype (· ∈ P.vertices), mem_toComplexOnVertices_iff.mpr (h.symm ▸ hσ), h⟩

variable {Q : PreAbstractSimplicialComplex ι} [DecidableEq Q.vertices]

/-- For precomplexes `P ≤ Q`, the inclusion of the vertices of `P` into those of `Q`, as a
simplicial map from `P.toComplexOnVertices` to `Q.toComplexOnVertices`. -/
def toComplexOnVerticesInclusion (h : P ≤ Q) :
    SimplicialMap P.toComplexOnVertices.toPreAbstractSimplicialComplex
      Q.toComplexOnVertices.toPreAbstractSimplicialComplex where
  toFun := Set.inclusion (vertices_mono h)
  map_face' σ hσ := by
    classical
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_toComplexOnVertices_iff, Finset.map_eq_image, Finset.image_image,
      Function.Embedding.coe_subtype, Set.val_comp_inclusion, ← Function.Embedding.coe_subtype,
      ← Finset.map_eq_image]
    exact h (mem_toComplexOnVertices_iff.mp hσ)

/-- The inclusion of vertices of `P ≤ Q` is `Set.inclusion`. -/
@[simp]
theorem coe_toComplexOnVerticesInclusion (h : P ≤ Q) :
    ⇑(toComplexOnVerticesInclusion h) = Set.inclusion (vertices_mono h) :=
  (rfl)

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

/-- Including `P` into `Q` and then `Q` into `K` is including `P` into `K`. -/
@[simp]
theorem verticesInclusion_comp_toComplexOnVerticesInclusion
    (hQ : Q ≤ K.toPreAbstractSimplicialComplex) (h : P ≤ Q) :
    (verticesInclusion hQ).comp (toComplexOnVerticesInclusion h) = verticesInclusion (h.trans hQ) :=
  DFunLike.ext _ _ fun x ↦ SimplicialMap.comp_apply _ _ x

/-- The **polyhedron of a subcomplex**. For `P ≤ K`, the realization of `P.toComplexOnVertices`
is homeomorphic to the subspace of the realization of `K` of the points whose barycentric
coordinates are supported on a face of `P`. -/
def realizationHomeomorphPolyhedron :
    Realization P.toComplexOnVertices ≃ₜ {x : Realization K // x.val.support ∈ P} :=
  P.toComplexOnVertices.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Function.Embedding.subtype _) (map_val_toComplexOnVertices P) rfl hP

/-- The homeomorphism onto the polyhedron of `P` is the realization of the inclusion of
vertices. -/
@[simp]
theorem coe_realizationHomeomorphPolyhedron_apply (x : Realization P.toComplexOnVertices) :
    (realizationHomeomorphPolyhedron hP x : Realization K) =
      (verticesInclusion hP).realizationMap x :=
  Subtype.ext <|
    (P.toComplexOnVertices.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _
      (map_val_toComplexOnVertices P) rfl hP x).trans
        ((verticesInclusion hP).realizationMap_val x).symm

end PreAbstractSimplicialComplex

end
