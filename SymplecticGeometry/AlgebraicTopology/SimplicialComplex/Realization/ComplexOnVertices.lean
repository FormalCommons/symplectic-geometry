/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.MapEquiv
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.PolyhedronMap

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
(`PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron`, which is
`AbstractSimplicialComplex.realizationHomeomorphPolyhedronMap` for the inclusion of vertices).
A simplicial map `f : K → K'` that sends `P` into a subcomplex `P'` of `K'` restricts to a
simplicial map of these complexes on vertices, and its realization restricts to a map of polyhedra
(`PreAbstractSimplicialComplex.SimplicialMap.polyhedronMap`, in
`SymplecticGeometry/AlgebraicTopology/SimplicialComplex/Realization/PolyhedronMap.lean`); the
homeomorphisms carry the one to the other.

The image of a precomplex `P` on `ι` under an injective `f : ι → V` has the image under `f` of
the vertices of `P` as its vertices, so `f` restricts to an equivalence
`PreAbstractSimplicialComplex.verticesMapEquiv` between them; relabelling `P`, as a complex on
its vertices, along it gives the image as a complex on its own vertices
(`PreAbstractSimplicialComplex.map_verticesMapEquiv`). For a strictly monotone `f` from a linear
order, this equivalence is an order isomorphism for the orders that both vertex sets inherit
(`PreAbstractSimplicialComplex.verticesMapOrderIso`). Every element of `ι` is a vertex of an
abstract simplicial complex `K` on `ι`, so for `K` these are maps from `ι` itself
(`AbstractSimplicialComplex.equivVerticesMap`, `AbstractSimplicialComplex.orderIsoVerticesMap`,
`AbstractSimplicialComplex.mapEquiv_equivVerticesMap`).

## Main definitions

* `PreAbstractSimplicialComplex.toComplexOnVertices`: a precomplex as an abstract simplicial
  complex on its own vertices.
* `PreAbstractSimplicialComplex.toComplexOnVerticesMap`: for `f : ι → κ` with `P.map f ≤ P'`, the
  restriction of `f` to the vertices, as a simplicial map.
* `PreAbstractSimplicialComplex.verticesInclusion`: for `P ≤ K`, the inclusion of vertices, as a
  simplicial map into `K`.
* `PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron`: the realization of
  `P.toComplexOnVertices` is the polyhedron of `P` in the realization of `K`.
* `AbstractSimplicialComplex.equivVerticesMap`: an injective map, as an equivalence onto the
  vertices of the image of a complex.
* `AbstractSimplicialComplex.orderIsoVerticesMap`: a strictly monotone map from a linear order,
  as an order isomorphism onto the vertices of the image of a complex.
* `PreAbstractSimplicialComplex.verticesMapEquiv`,
  `PreAbstractSimplicialComplex.verticesMapOrderIso`: the same for the vertices of a precomplex.

## Main results

* `realizationHomeomorphPolyhedron_realizationMap_toComplexOnVerticesMap`, in the namespace
  `PreAbstractSimplicialComplex`: the homeomorphisms onto the polyhedra carry the realization of
  `toComplexOnVerticesMap f` to `f.polyhedronMap`.
* `AbstractSimplicialComplex.map_equivVerticesMap`,
  `AbstractSimplicialComplex.mapEquiv_equivVerticesMap`: relabelled along `equivVerticesMap`, a
  complex is its image under an injective map, as a complex on the vertices of the image.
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

/-- The faces of `P.toComplexOnVertices` are the sets of vertices whose images in `ι` are faces
of `P`. This is `mem_toComplexOnVertices_iff` with `Finset.image Subtype.val` in place of the map
along the embedding of the vertices. -/
theorem mem_toComplexOnVertices_iff_image_mem [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {σ : Finset P.vertices} : σ ∈ P.toComplexOnVertices ↔ σ.image Subtype.val ∈ P := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    toComplexOnVertices_toPreAbstractSimplicialComplex]
  exact mem_restrict_iff _ _ σ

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
  toFun v := ⟨f v, vertices_mono h (mem_vertices_map_iff.mpr ⟨v, v.property, rfl⟩)⟩
  map_face' σ hσ := by
    classical
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_toComplexOnVertices_iff_image_mem]
    refine h (mem_map_iff.mpr ⟨_, mem_toComplexOnVertices_iff_image_mem.mp hσ, ?_⟩)
    simp only [Finset.image_image, Function.comp_def]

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
  map_face' _ hσ := hP (mem_toComplexOnVertices_iff_image_mem.mp hσ)

/-- The inclusion of the vertices of `P ≤ K` is `Subtype.val`. -/
@[simp]
theorem coe_verticesInclusion : ⇑(verticesInclusion hP) = Subtype.val :=
  (rfl)

/-- The **polyhedron of a subcomplex**. For `P ≤ K`, the realization of `P.toComplexOnVertices`
is homeomorphic to the subspace of the realization of `K` of the points whose barycentric
coordinates are supported on a face of `P`. -/
def realizationHomeomorphPolyhedron :
    Realization P.toComplexOnVertices ≃ₜ realizationPolyhedron K P :=
  (realizationHomeomorphPolyhedronMap P.toComplexOnVertices (Function.Embedding.subtype _)
    ((map_val_toComplexOnVertices P).trans_le hP)).trans
    (Homeomorph.setCongr (congrArg (realizationPolyhedron K) (map_val_toComplexOnVertices P)))

/-- The barycentric coordinates of the image of `x` in the polyhedron of `P` are those of `x`,
pushed forward along the inclusion of vertices. This is not a `simp` lemma: `simp` proves it from
`coe_realizationHomeomorphPolyhedron_apply`, `SimplicialMap.realizationMap_val` and
`coe_verticesInclusion`. -/
theorem realizationHomeomorphPolyhedron_val (x : Realization P.toComplexOnVertices) :
    ((realizationHomeomorphPolyhedron hP x : Realization K) : ι →₀ ℝ) =
      Finsupp.mapDomain Subtype.val x.val := by
  rw [realizationHomeomorphPolyhedron, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact coe_realizationHomeomorphPolyhedronMap_apply_val _ x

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

/-! ### The image of a precomplex under an injective map, on its own vertices -/

section VerticesMapEquiv

variable {ι V : Type*} [DecidableEq V] (P : PreAbstractSimplicialComplex ι) {f : ι → V}

/-- For an injective `f : ι → V` and a precomplex `P` on `ι`, the map `f` as an equivalence from
the vertices of `P` onto the vertices of the image `P.map f`. -/
def verticesMapEquiv (hf : Function.Injective f) : P.vertices ≃ (P.map f).vertices :=
  (Equiv.Set.image f P.vertices hf).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [P.vertices_map f])

@[simp]
theorem coe_verticesMapEquiv_apply (hf : Function.Injective f) (v : P.vertices) :
    (P.verticesMapEquiv hf v : V) = f v :=
  (rfl)

/-- Followed by the inclusion of the vertices of `P.map f`, `verticesMapEquiv` is `f` on the
vertices of `P`. -/
theorem val_comp_verticesMapEquiv (hf : Function.Injective f) :
    Subtype.val ∘ P.verticesMapEquiv hf = f ∘ Subtype.val :=
  funext (P.coe_verticesMapEquiv_apply hf)

/-- Relabelling `P`, as a complex on its vertices, along `verticesMapEquiv` gives the image
`P.map f` as a complex on its own vertices. -/
theorem map_verticesMapEquiv (hf : Function.Injective f) :
    P.toComplexOnVertices.toPreAbstractSimplicialComplex.map (P.verticesMapEquiv hf) =
      (P.map f).toComplexOnVertices.toPreAbstractSimplicialComplex := by
  classical
  apply map_injective Subtype.val_injective
  dsimp only
  rw [map_map, val_comp_verticesMapEquiv, ← map_map, map_val_toComplexOnVertices,
    map_val_toComplexOnVertices]

variable [LinearOrder ι] [Preorder V]

/-- For a strictly monotone `f : ι → V` from a linear order and a precomplex `P` on `ι`, the
equivalence `verticesMapEquiv` from the vertices of `P` onto those of the image `P.map f`, as an
order isomorphism for the orders that both inherit from `ι` and `V`. -/
def verticesMapOrderIso (hf : StrictMono f) : P.vertices ≃o (P.map f).vertices where
  toEquiv := P.verticesMapEquiv hf.injective
  map_rel_iff' {a b} := by
    rw [← Subtype.coe_le_coe, coe_verticesMapEquiv_apply, coe_verticesMapEquiv_apply]
    exact hf.le_iff_le

theorem verticesMapOrderIso_toEquiv (hf : StrictMono f) :
    (P.verticesMapOrderIso hf).toEquiv = P.verticesMapEquiv hf.injective :=
  (rfl)

@[simp]
theorem coe_verticesMapOrderIso_apply (hf : StrictMono f) (v : P.vertices) :
    (P.verticesMapOrderIso hf v : V) = f v :=
  (rfl)

/-- Relabelling `P`, as a complex on its vertices, along `verticesMapOrderIso` gives the image
`P.map f` as a complex on its own vertices. -/
theorem map_verticesMapOrderIso (hf : StrictMono f) :
    P.toComplexOnVertices.toPreAbstractSimplicialComplex.map (P.verticesMapOrderIso hf).toEquiv =
      (P.map f).toComplexOnVertices.toPreAbstractSimplicialComplex := by
  rw [verticesMapOrderIso_toEquiv]
  exact P.map_verticesMapEquiv hf.injective

end VerticesMapEquiv

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-! ### The image of a complex under an injective map, on its own vertices -/

section EquivVerticesMap

variable {ι V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex ι) {f : ι → V}

/-- The vertices of the image of a complex `K` on `ι` under `f` are the range of `f`, since every
element of `ι` is a vertex of `K`. -/
theorem vertices_map (f : ι → V) : (K.toPreAbstractSimplicialComplex.map f).vertices =
    Set.range f := by
  simp

/-- For an injective `f : ι → V` and a complex `K` on `ι`, the map `f` as an equivalence from
`ι` onto the vertices of the image `K.map f`. -/
def equivVerticesMap (hf : Function.Injective f) :
    ι ≃ (K.toPreAbstractSimplicialComplex.map f).vertices :=
  (Equiv.subtypeUnivEquiv fun v ↦ by simp).symm.trans
    (K.toPreAbstractSimplicialComplex.verticesMapEquiv hf)

@[simp]
theorem coe_equivVerticesMap_apply (hf : Function.Injective f) (v : ι) :
    (K.equivVerticesMap hf v : V) = f v :=
  (rfl)

/-- Followed by the inclusion of the vertices of `K.map f`, `equivVerticesMap` is `f`. -/
theorem val_comp_equivVerticesMap (hf : Function.Injective f) :
    Subtype.val ∘ K.equivVerticesMap hf = f :=
  funext (K.coe_equivVerticesMap_apply hf)

/-- Relabelling `K` along `equivVerticesMap` gives the image `K.map f` as a complex on its own
vertices. This is the form, on precomplexes, of the hypothesis of
`OrderedTriangulation.PLHomeomorph.ofVertexEquiv`, up to `Equiv.coe_toEmbedding`. -/
theorem map_equivVerticesMap (hf : Function.Injective f) :
    K.toPreAbstractSimplicialComplex.map (K.equivVerticesMap hf) =
      (K.toPreAbstractSimplicialComplex.map f).toComplexOnVertices.toPreAbstractSimplicialComplex
    := by
  classical
  apply PreAbstractSimplicialComplex.map_injective Subtype.val_injective
  dsimp only
  rw [PreAbstractSimplicialComplex.map_map, val_comp_equivVerticesMap,
    PreAbstractSimplicialComplex.map_val_toComplexOnVertices]

/-- Relabelling `K` along `equivVerticesMap` gives the image `K.map f` as a complex on its own
vertices. -/
theorem mapEquiv_equivVerticesMap [DecidableEq (K.toPreAbstractSimplicialComplex.map f).vertices]
    (hf : Function.Injective f) :
    K.mapEquiv (K.equivVerticesMap hf) =
      (K.toPreAbstractSimplicialComplex.map f).toComplexOnVertices :=
  toPreAbstractSimplicialComplex_injective <| by
    rw [toPreAbstractSimplicialComplex_mapEquiv]
    convert K.map_equivVerticesMap hf

variable [LinearOrder ι] [Preorder V]

/-- For a strictly monotone `f : ι → V` from a linear order and a complex `K` on `ι`, the
equivalence `equivVerticesMap` from `ι` onto the vertices of the image `K.map f`, as an order
isomorphism for the order that these vertices inherit from `V`. -/
def orderIsoVerticesMap (hf : StrictMono f) :
    ι ≃o (K.toPreAbstractSimplicialComplex.map f).vertices where
  toEquiv := K.equivVerticesMap hf.injective
  map_rel_iff' := (K.toPreAbstractSimplicialComplex.verticesMapOrderIso hf).map_rel_iff

theorem orderIsoVerticesMap_toEquiv (hf : StrictMono f) :
    (K.orderIsoVerticesMap hf).toEquiv = K.equivVerticesMap hf.injective :=
  (rfl)

@[simp]
theorem coe_orderIsoVerticesMap_apply (hf : StrictMono f) (v : ι) :
    (K.orderIsoVerticesMap hf v : V) = f v :=
  K.coe_equivVerticesMap_apply hf.injective v

/-- Relabelling `K` along `orderIsoVerticesMap` gives the image `K.map f` as a complex on its own
vertices. -/
theorem map_orderIsoVerticesMap (hf : StrictMono f) :
    K.toPreAbstractSimplicialComplex.map (K.orderIsoVerticesMap hf).toEquiv =
      (K.toPreAbstractSimplicialComplex.map f).toComplexOnVertices.toPreAbstractSimplicialComplex
    := by
  rw [orderIsoVerticesMap_toEquiv]
  exact K.map_equivVerticesMap hf.injective

end EquivVerticesMap

end AbstractSimplicialComplex

end
