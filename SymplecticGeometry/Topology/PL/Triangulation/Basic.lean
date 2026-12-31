/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
public import TauCeti.Topology.PL.Map
public import TauCeti.Topology.Triangulable.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.MapEquiv
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Vertex
public import SymplecticGeometry.Order.Basic
import SymplecticGeometry.Logic.Equiv.Basic
import SymplecticGeometry.Topology.Algebra.Monoid.FunOnFinite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.Topology.PL.Simplicial

/-!
# Ordered triangulations and piecewise-linear maps

An **ordered triangulation** of a topological space `M` is a finite, linearly ordered vertex type
`ι`, an abstract simplicial complex `K` on `ι`, and a homeomorphism from the weak realization of
`K` onto `M`. The order of the vertices makes every simplex of `K` an ordered simplex, so that it
can be read as a singular simplex. No condition is put on the links of `K`: unlike a
`TauCeti.PLStructure`, an ordered triangulation need not be a combinatorial manifold.

The triangulation homeomorphism belongs to the data. So two ordered triangulations of `M`
with the same complex need not make the identity of `M` piecewise linear between them.
For ordered triangulations `s` of `M` and `t` of `N`, `OrderedTriangulation.IsPLMap s t f`
asks for a map `(s.ι → ℝ) → (t.ι → ℝ)` that satisfies `TauCeti.IsPLOn` on the barycentric
coordinates `range s.coord` of the points of `M` and sends `s.coord x` to `t.coord (f x)` for
each `x : M`. Such maps include the identity, are closed under
composition and continuous, and a homeomorphism among them has an inverse among them. Hence
the piecewise-linear homeomorphisms (`OrderedTriangulation.PLHomeomorph`) form a groupoid.

A map of vertices `g` realizes a map of spaces `f` (`OrderedTriangulation.Realizes`) when, in
barycentric coordinates, `f` pushes the weights forward along `g`. Such realizations compose
(`OrderedTriangulation.Realizes.comp`), the inverse of a realizing equivalence of vertices
realizes each right inverse of the map (`OrderedTriangulation.Realizes.symm`), a map of
vertices realizes at most one map of spaces (`OrderedTriangulation.Realizes.eq`), and a
realizing map of vertices carries faces to faces (`OrderedTriangulation.Realizes.map_le`), so it
is a simplicial map (`OrderedTriangulation.Realizes.simplicialMap`). That some equivalence of
vertices realizes a map is the predicate `OrderedTriangulation.IsVertexRealized`, which holds for
identities and is kept by composites and by right inverses. A
realized map is linear in barycentric coordinates, hence piecewise linear
(`OrderedTriangulation.Realizes.isPLMap`). A map that is read as the realization of a simplicial
map is realized by the map of vertices of the simplicial map
(`OrderedTriangulation.realizes_of_realizationMap`), so it is piecewise linear. An equivalence of
vertices that maps one triangulating complex onto the other gives such a piecewise-linear
homeomorphism (`OrderedTriangulation.PLHomeomorph.ofVertexEquiv`), and that homeomorphism is a
given map exactly when the equivalence realizes it
(`OrderedTriangulation.PLHomeomorph.coe_ofVertexEquiv_eq_iff`). Products of ordered
triangulations, whose projections, symmetry and associator are maps of this kind, are in
`SymplecticGeometry/Topology/PL/Triangulation/Prod.lean`.

Piecewise linearity is a local condition in barycentric coordinates
(`OrderedTriangulation.isPLMap_of_locally`). The triangulated circle, and the maps into it that
this makes piecewise linear, are in `SymplecticGeometry/Topology/PL/Triangulation/Circle.lean`.

## Main definitions

* `OrderedTriangulation M`: a triangulation of `M` by a complex on a finite, linearly ordered
  vertex type.
* `OrderedTriangulation.ofRealization`: the realization of such a complex, triangulated by
  itself.
* `OrderedTriangulation.map`: transport of an ordered triangulation along a homeomorphism.
* `OrderedTriangulation.coord`: the barycentric coordinates of the points of a triangulated
  space, injective with the polyhedron of the coordinate complex as range
  (`OrderedTriangulation.coord_injective`, `OrderedTriangulation.range_coord`), and a closed
  embedding into the coordinate space (`OrderedTriangulation.isClosedEmbedding_coord`).
* `OrderedTriangulation.coordComplexHomeomorph`: the homeomorphism from the polyhedron of the
  coordinate complex onto the space, inverse to `OrderedTriangulation.coord`.
* `OrderedTriangulation.stdSimplex ι`: Mathlib's standard simplex on a nonempty finite linearly
  ordered type `ι`, triangulated by the full complex on `ι`.
* `OrderedTriangulation.Realizes`: a map of vertices realizes a map of spaces in barycentric
  coordinates, with its simplicial map `OrderedTriangulation.Realizes.simplicialMap`.
* `OrderedTriangulation.IsVertexRealized`: a map of spaces is realized by an equivalence of
  vertices.
* `OrderedTriangulation.IsPLMap`: piecewise-linear maps between triangulated spaces.
* `OrderedTriangulation.PLHomeomorph`: piecewise-linear homeomorphisms, with `refl`, `symm` and
  `trans`, and `PLHomeomorph.ofVertexEquiv`, given by an equivalence of vertices, which takes
  identities, inverses and composites of equivalences to those of piecewise-linear
  homeomorphisms (`PLHomeomorph.ofVertexEquiv_refl`, `PLHomeomorph.ofVertexEquiv_symm`,
  `PLHomeomorph.ofVertexEquiv_trans`).
* `OrderedTriangulation.reorder`: the same triangulation with another order on its vertices; the
  identity of the space is a piecewise-linear homeomorphism to it
  (`OrderedTriangulation.PLHomeomorph.reorder`, `OrderedTriangulation.PLHomeomorph.coe_reorder`).

## Main results

* `OrderedTriangulation.compactSpace`, `OrderedTriangulation.t2Space`,
  `OrderedTriangulation.isTriangulable`: a space with an ordered triangulation is compact,
  Hausdorff and triangulable.
* `OrderedTriangulation.isEmpty_ι`, `OrderedTriangulation.notMem_K_of_isEmpty`: a triangulation
  of an empty space has no vertices and no faces.
* `OrderedTriangulation.stdSimplex_coord_apply`: the barycentric coordinates of a point of the
  standard simplex are its weights.
* `OrderedTriangulation.isPLMap_id`, `OrderedTriangulation.isPLMap_const`,
  `OrderedTriangulation.IsPLMap.comp`, `OrderedTriangulation.IsPLMap.continuous`,
  `OrderedTriangulation.IsPLMap.symm`.
* `OrderedTriangulation.isPLMap_iff_isPLOn_extend`: a map is piecewise linear exactly when its
  reading in barycentric coordinates, extended by `0`, is piecewise linear on `range s.coord`.
* `OrderedTriangulation.isPLMap_vertexScheme_of_coord_eq`: for a triangulation by the vertex
  scheme of a geometric complex, a map whose barycentric coordinates are an affine function of the
  represented point is piecewise linear.
* `OrderedTriangulation.IsPLMap.exists_injOn_image_eq`: an injective piecewise-linear map is,
  in barycentric coordinates, a piecewise-linear map that is injective on the coordinates of its
  source and maps them onto those of its image.
* `OrderedTriangulation.IsPLMap.exists_isPLOn_leftInverse`: an injective piecewise-linear map
  has, in barycentric coordinates, a piecewise-linear inverse on its image.
* `OrderedTriangulation.IsPLMap.isClosedEmbedding`: an injective piecewise-linear map is a closed
  embedding.
* `OrderedTriangulation.isPLMap_map_left_iff`, `OrderedTriangulation.isPLMap_map_right_iff`,
  `OrderedTriangulation.isPLMap_map`: piecewise linearity after transport.
* `OrderedTriangulation.isPLMap_of_locally`: piecewise linearity is a local condition in
  barycentric coordinates.

## Implementation notes

Most of this file adapts Tau Ceti's `TauCeti/Topology/PL/Structure.lean`, with a vertex order
added and the combinatorial manifold condition left out. The following follow, in statement and
proof, the declarations of the same name in the namespace `TauCeti.PLStructure`:

* the structure `OrderedTriangulation` itself, from `TauCeti.PLStructure`;
* `ofRealization`, `ofRealization_e`, `map`, `map_e`, `map_refl` and `map_map`;
* `compactSpace` and `t2Space`;
* `OrderedTriangulation.isPLMap_id`, `isPLMap_map_right_iff` and `isPLMap_map`.

`IsPLMap` and `isPLMap_iff` are `TauCeti.PLStructure.IsPLMap` and its characterization with the
source read through the barycentric coordinates: on `range s.coord` and at `s.coord x` for
`x : M`, in place of the coordinate image of the realization of `s.K` and the points `s.e y`.
The two readings agree, since `s.coord` maps `M` onto that coordinate image (`range_coord`,
`space_coordComplex`). `IsPLMap.comp`, `IsPLMap.continuous` and `isPLMap_map_left_iff` have
the statements of Tau Ceti's, and their proofs take its steps at the points of `M`, with no
passage through `s.e`.

`IsPLMap.exists_injOn_image_eq` and `IsPLMap.exists_isPLOn_leftInverse` run the proof of
`TauCeti.PLStructure.IsPLMap.symm` for an injective map on its image in place of a
homeomorphism, the first taking its injectivity and image steps, and `IsPLMap.symm` is derived
from the second.

The standard simplex `stdSimplex`, `isTriangulable`, `coord` and `PLHomeomorph` with their
API are not taken from Tau Ceti, nor are `Realizes` and `IsVertexRealized` with their API,
`isPLMap_iff_isPLOn_extend`, `isPLMap_const`, `PLHomeomorph.ofVertexEquiv`, `reorder` with its
API and `isPLMap_of_locally`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open AbstractSimplicialComplex Set

namespace SymplecticGeometry

universe u v w

/-- An **ordered triangulation** of a topological space `M`: a finite vertex type with a linear
order, an abstract simplicial complex on it, and a homeomorphism from the weak realization of the
complex onto `M`. The homeomorphism is part of the data. -/
structure OrderedTriangulation (M : Type u) [TopologicalSpace M] where
  /-- The vertex type of the triangulating complex. -/
  ι : Type u
  /-- The order of the vertices. -/
  [linearOrder : LinearOrder ι]
  /-- The triangulating complex has finitely many vertices. -/
  [finite_ι : Finite ι]
  /-- The triangulating complex. -/
  K : AbstractSimplicialComplex ι
  /-- The triangulation homeomorphism. -/
  e : Realization K ≃ₜ M

namespace OrderedTriangulation

attribute [instance] linearOrder finite_ι

/-! ### Construction and transport -/

section Transport

variable {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The realization of a complex on a finite, linearly ordered vertex type, triangulated by
itself. The body is exposed so that the complex of the triangulation is the given complex by
definition, and `implicit_reducible` so that its vertex type unfolds to `ι` when implicit
arguments are unified. -/
@[expose, implicit_reducible]
def ofRealization {ι : Type u} [LinearOrder ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) : OrderedTriangulation (Realization K) where
  ι := ι
  K := K
  e := Homeomorph.refl _

@[simp]
theorem ofRealization_e {ι : Type u} [LinearOrder ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) :
    (ofRealization K).e = Homeomorph.refl (Realization K) :=
  (rfl)

/-- Transport of an ordered triangulation along a homeomorphism `f : M ≃ₜ N`: the same ordered
complex, triangulating `N` through the triangulation of `M` followed by `f`. The body is exposed
so that the transported triangulation has the same complex by definition, and
`implicit_reducible` so that its vertex type unfolds to `s.ι` when implicit arguments are
unified. -/
@[expose, implicit_reducible]
def map (s : OrderedTriangulation M) (f : M ≃ₜ N) : OrderedTriangulation N where
  ι := s.ι
  K := s.K
  e := s.e.trans f

@[simp]
theorem map_e (s : OrderedTriangulation M) (f : M ≃ₜ N) : (s.map f).e = s.e.trans f :=
  (rfl)

@[simp]
theorem map_refl (s : OrderedTriangulation M) : s.map (Homeomorph.refl M) = s :=
  (rfl)

@[simp]
theorem map_map (s : OrderedTriangulation M) (f : M ≃ₜ N) (g : N ≃ₜ P) :
    (s.map f).map g = s.map (f.trans g) :=
  (rfl)

end Transport

/-! ### The standard simplex -/

/-- Mathlib's standard simplex of nonnegative weights on a nonempty finite linearly ordered type
`ι` summing to one, triangulated by the full complex on `ι` with its order, through Tau Ceti's
`realizationTopHomeomorphStdSimplex`. The body is exposed, and `implicit_reducible` so that the
vertex type unfolds to `ι` when implicit arguments are unified: then instances on `ι` apply to
sets of vertices of `stdSimplex ι`. -/
@[expose, implicit_reducible]
def stdSimplex (ι : Type u) [LinearOrder ι] [Fintype ι] [Nonempty ι] :
    OrderedTriangulation (Convexity.StdSimplex ℝ ι) :=
  (ofRealization (⊤ : AbstractSimplicialComplex ι)).map realizationTopHomeomorphStdSimplex

section StdSimplex

variable (ι : Type u) [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- `OrderedTriangulation.stdSimplex ι` is the realization of the full complex on `ι`,
transported to the standard simplex. -/
theorem stdSimplex_eq_map :
    stdSimplex ι = (ofRealization (⊤ : AbstractSimplicialComplex ι)).map
      realizationTopHomeomorphStdSimplex :=
  (rfl)

/-- The vertex type of `OrderedTriangulation.stdSimplex ι` is `ι`. As a `dsimp` lemma, it lets
`simp` match statements over the vertex type of `stdSimplex ι` with statements over `ι`. -/
@[simp]
theorem stdSimplex_ι : (stdSimplex ι).ι = ι :=
  -- A bare `rfl`, not `(rfl)`: only then is this a `dsimp` lemma.
  rfl

/-- The triangulating complex of `OrderedTriangulation.stdSimplex ι` is the full complex on
`ι`. -/
theorem stdSimplex_K : (stdSimplex ι).K = (⊤ : AbstractSimplicialComplex ι) :=
  (rfl)

variable {ι}

/-- The barycentric coordinates of a point of the standard simplex, for the triangulation
`stdSimplex ι`, are its weights. -/
@[simp]
theorem coe_stdSimplex_e_symm_apply (x : Convexity.StdSimplex ℝ ι) :
    (((stdSimplex ι).e.symm x).val : ι →₀ ℝ) = x.weights := by
  ext i
  -- `stdSimplex_eq_map` cannot be rewritten here, since the vertex type of `stdSimplex ι` occurs
  -- in the type of the statement. The triangulation homeomorphism of `stdSimplex ι` is, by its
  -- exposed definition, `realizationTopHomeomorphStdSimplex` composed with an identity.
  exact realizationTopHomeomorphStdSimplex_symm_apply_val x i

/-- The weights of the point of the standard simplex that the triangulation `stdSimplex ι` gives
to a point of the realization are its barycentric coordinates. -/
@[simp]
theorem weights_stdSimplex_e_apply (y : Realization (stdSimplex ι).K) :
    ((stdSimplex ι).e y).weights = (y.val : ι →₀ ℝ) := by
  rw [← coe_stdSimplex_e_symm_apply, Homeomorph.symm_apply_apply]

/-- An equivalence `e : ι ≃ κ` of vertex types carries the triangulating complex of
`OrderedTriangulation.stdSimplex ι` onto that of `OrderedTriangulation.stdSimplex κ`: both are the
full complexes, whose faces are the nonempty finite sets of vertices. -/
theorem stdSimplex_K_map_equiv {κ : Type v} [LinearOrder κ] [Fintype κ] [Nonempty κ] (e : ι ≃ κ) :
    (stdSimplex ι).K.toPreAbstractSimplicialComplex.map e.toEmbedding =
      (stdSimplex κ).K.toPreAbstractSimplicialComplex := by
  ext s
  simp only [stdSimplex_K, AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht.image _
  · intro hs
    refine ⟨s.image e.symm, hs.image _, ?_⟩
    -- `simp only`, not `rw`: the image under `map` is a `fun` applied to a set, which `rw` does
    -- not beta-reduce.
    simp only [Equiv.coe_toEmbedding, Finset.image_image, e.self_comp_symm, Finset.image_id]

end StdSimplex

variable {M : Type u} {N : Type v} {P : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace P]

/-! ### Topological consequences -/

/-- A space with an ordered triangulation is compact: the triangulating complex has finitely
many vertices. -/
protected theorem compactSpace (s : OrderedTriangulation M) : CompactSpace M :=
  s.e.compactSpace

/-- A space with an ordered triangulation is Hausdorff. -/
protected theorem t2Space (s : OrderedTriangulation M) : T2Space M :=
  s.e.t2Space

/-- A space with an ordered triangulation is triangulable. -/
theorem isTriangulable (s : OrderedTriangulation M) : TauCeti.IsTriangulable.{u} M :=
  (TauCeti.isTriangulable_iff M).mpr ⟨s.ι, s.K, ⟨s.e⟩⟩

/-! ### Barycentric coordinates -/

/-- The **barycentric coordinates** of the points of a space with an ordered triangulation `s`:
the vector of weights, on the vertices of `s.K`, of the point of the realization that `s.e`
sends to the given point. -/
def coord (s : OrderedTriangulation M) : M → (s.ι → ℝ) :=
  fun x => ((s.e.symm x).val : s.ι → ℝ)

theorem coord_def (s : OrderedTriangulation M) :
    s.coord = fun x => ((s.e.symm x).val : s.ι → ℝ) :=
  (rfl)

theorem coord_apply (s : OrderedTriangulation M) (x : M) :
    s.coord x = ((s.e.symm x).val : s.ι → ℝ) :=
  (rfl)

/-- The barycentric coordinates of the image of a point of the realization under `s.e` are the
weights of that point. -/
@[simp]
theorem coord_e_apply (s : OrderedTriangulation M) (y : Realization s.K) :
    s.coord (s.e y) = (y.val : s.ι → ℝ) := by
  rw [coord_apply, Homeomorph.symm_apply_apply]

/-- The barycentric coordinates of a point of the standard simplex, for the triangulation
`stdSimplex ι`, are its weights. -/
@[simp]
theorem stdSimplex_coord_apply {ι : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (x : Convexity.StdSimplex ℝ ι) : (stdSimplex ι).coord x = ⇑x.weights := by
  rw [coord_apply]
  exact congrArg DFunLike.coe (coe_stdSimplex_e_symm_apply x)

/-- Each point has a positive barycentric coordinate: it lies in the open star of some vertex. -/
theorem exists_coord_pos (s : OrderedTriangulation M) (x : M) : ∃ i, 0 < s.coord x i := by
  obtain ⟨i, hi⟩ := s.K.exists_mem_openStarRealization (s.e.symm x)
  rw [mem_openStarRealization] at hi
  exact ⟨i, by rwa [coord_apply]⟩

/-- Distinct points have distinct barycentric coordinates. -/
theorem coord_injective (s : OrderedTriangulation M) : Function.Injective s.coord := by
  rw [coord_def]
  exact (injective_realization_coe s.K).comp s.e.symm.injective

/-- Distinct vertices give distinct points: a vertex is determined by its point. -/
theorem e_vertex_injective (s : OrderedTriangulation M) :
    Function.Injective fun v => s.e (vertex s.K v) :=
  fun _ _ h => vertex_injective _ (s.e.injective h)

/-- A triangulation of an empty space has no vertices, since each vertex gives a point. -/
instance isEmpty_ι [IsEmpty M] (s : OrderedTriangulation M) : IsEmpty s.ι :=
  ⟨fun i => isEmptyElim (s.e (vertex s.K i))⟩

/-- The triangulating complex of an empty space has no faces. -/
theorem notMem_K_of_isEmpty [IsEmpty M] (s : OrderedTriangulation M) (σ : Finset s.ι) :
    σ ∉ s.K.toPreAbstractSimplicialComplex := fun hσ =>
  (s.K.isRelLowerSet_faces hσ).1.ne_empty σ.eq_empty_of_isEmpty

/-- Two points have the same barycentric coordinates exactly when they are equal. -/
@[simp]
theorem coord_inj (s : OrderedTriangulation M) {x y : M} : s.coord x = s.coord y ↔ x = y :=
  s.coord_injective.eq_iff

/-- The barycentric coordinates of the points of the space fill the polyhedron of the coordinate
complex of `s.K`. -/
@[simp]
theorem range_coord (s : OrderedTriangulation M) : range s.coord = s.K.coordComplex.space := by
  rw [space_coordComplex, coord_def]
  exact s.e.symm.surjective.range_comp fun y : Realization s.K => (y.val : s.ι → ℝ)

/-- The barycentric coordinates are a closed embedding of the space into the coordinate space:
the realization of the finite complex `s.K` is embedded as a closed set by its coordinates. -/
theorem isClosedEmbedding_coord (s : OrderedTriangulation M) :
    Topology.IsClosedEmbedding s.coord := by
  rw [coord_def]
  exact (s.K.isClosedEmbedding_realization_coe (Set.toFinite _)).comp
    s.e.symm.isClosedEmbedding

/-- The barycentric coordinates are continuous. -/
@[continuity, fun_prop]
theorem continuous_coord (s : OrderedTriangulation M) : Continuous s.coord :=
  s.isClosedEmbedding_coord.continuous

/-- The barycentric coordinates of a point for the transported triangulation `s.map f` are those
of its preimage under `f`. -/
@[simp]
theorem coord_map {N' : Type u} [TopologicalSpace N'] (s : OrderedTriangulation M)
    (f : M ≃ₜ N') (x : N') :
    (s.map f).coord x = s.coord (f.symm x) :=
  (rfl)

/-- The homeomorphism from the polyhedron of the coordinate complex of `s.K` onto `M`: a point of
the polyhedron is the vector of barycentric coordinates of exactly one point of the realization
of `s.K`, which `s.e` sends into `M`. It inverts the barycentric coordinates `s.coord`
(`OrderedTriangulation.coord_coordComplexHomeomorph_apply`,
`OrderedTriangulation.coe_coordComplexHomeomorph_symm_apply`). -/
def coordComplexHomeomorph (s : OrderedTriangulation M) : s.K.coordComplex.space ≃ₜ M :=
  (Homeomorph.setCongr s.K.space_coordComplex).trans
    ((s.K.realizationHomeomorphRange (Set.toFinite _)).symm.trans s.e)

/-- The barycentric coordinates of the image of a point `x` of the polyhedron of the coordinate
complex under `coordComplexHomeomorph` are `x`. -/
@[simp]
theorem coord_coordComplexHomeomorph_apply (s : OrderedTriangulation M)
    (x : s.K.coordComplex.space) : s.coord (s.coordComplexHomeomorph x) = x := by
  simp [coordComplexHomeomorph, coord_apply]

/-- The inverse of `coordComplexHomeomorph` sends a point to its barycentric coordinates. -/
@[simp]
theorem coe_coordComplexHomeomorph_symm_apply (s : OrderedTriangulation M) (x : M) :
    (s.coordComplexHomeomorph.symm x : s.ι → ℝ) = s.coord x := by
  conv_rhs => rw [← s.coordComplexHomeomorph.apply_symm_apply x]
  rw [coord_coordComplexHomeomorph_apply]

/-! ### Maps of spaces realized by maps of vertices -/

/-- A map of vertices `g` **realizes** a map of spaces `f : M → N` for the ordered triangulations
`s` of `M` and `t` of `N` when, for each `x : M`, the barycentric coordinates of `f x` for `t` are
those of `x` for `s` pushed forward along `g`: the weight of a vertex `j` of `t` at `f x` is the
sum of the weights at `x` of the vertices of `s` that `g` sends to `j`. -/
def Realizes (s : OrderedTriangulation M) (t : OrderedTriangulation N) (g : s.ι → t.ι)
    (f : M → N) : Prop :=
  ∀ x, (t.e.symm (f x)).val = Finsupp.mapDomain g (s.e.symm x).val

/-- The defining condition of `OrderedTriangulation.Realizes`. -/
theorem realizes_iff {s : OrderedTriangulation M} {t : OrderedTriangulation N} {g : s.ι → t.ι}
    {f : M → N} :
    s.Realizes t g f ↔ ∀ x, (t.e.symm (f x)).val = Finsupp.mapDomain g (s.e.symm x).val :=
  Iff.rfl

/-- A map of vertices realizes a map of spaces exactly when it does so at the images under `s.e`
of the points of the realization of the triangulating complex of `s`. -/
theorem realizes_iff_forall_realization {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {g : s.ι → t.ι} {f : M → N} :
    s.Realizes t g f ↔
      ∀ y : Realization s.K, (t.e.symm (f (s.e y))).val = Finsupp.mapDomain g y.val := by
  rw [realizes_iff, s.e.surjective.forall]
  simp only [Homeomorph.symm_apply_apply]

/-- The identity of the vertices realizes the identity of the space. -/
theorem realizes_id (s : OrderedTriangulation M) : s.Realizes s id id :=
  realizes_iff.mpr fun _ => Finsupp.mapDomain_id.symm

/-- If `g` realizes `f` and `g'` realizes `f'`, then `g' ∘ g` realizes `f' ∘ f`. -/
theorem Realizes.comp {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {u : OrderedTriangulation P} {g : s.ι → t.ι} {g' : t.ι → u.ι} {f : M → N} {f' : N → P}
    (hg' : t.Realizes u g' f') (hg : s.Realizes t g f) : s.Realizes u (g' ∘ g) (f' ∘ f) :=
  realizes_iff.mpr fun x => by
    rw [Function.comp_apply, realizes_iff.mp hg', realizes_iff.mp hg, Finsupp.mapDomain_comp]

/-- **Cancelling a realized map on the left.** If an injective map of vertices `g'` realizes `f'`
and `g' ∘ g` realizes `f' ∘ f`, then `g` realizes `f`. -/
theorem Realizes.of_comp {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {u : OrderedTriangulation P} {g : s.ι → t.ι} {g' : t.ι → u.ι} {f : M → N} {f' : N → P}
    (hinj : Function.Injective g') (hg' : t.Realizes u g' f')
    (h : s.Realizes u (g' ∘ g) (f' ∘ f)) : s.Realizes t g f :=
  realizes_iff.mpr fun x => Finsupp.mapDomain_injective hinj <| by
    rw [← realizes_iff.mp hg', ← Finsupp.mapDomain_comp, ← realizes_iff.mp h, Function.comp_apply]

/-- If an equivalence `e` of vertices realizes `f`, `e.symm` realizes every right inverse of `f`. -/
theorem Realizes.symm {s : OrderedTriangulation M} {t : OrderedTriangulation N} {e : s.ι ≃ t.ι}
    {f : M → N} {f' : N → M} (hf : s.Realizes t e f) (hf' : Function.RightInverse f' f) :
    t.Realizes s e.symm f' :=
  Realizes.of_comp e.injective hf <| by
    rw [e.self_comp_symm, hf'.comp_eq_id]
    exact realizes_id t

/-- A map of vertices realizes at most one map of spaces. -/
theorem Realizes.eq {s : OrderedTriangulation M} {t : OrderedTriangulation N} {g : s.ι → t.ι}
    {f f' : M → N} (hf : s.Realizes t g f) (hf' : s.Realizes t g f') : f = f' :=
  funext fun x => t.e.symm.injective <| Subtype.ext <|
    (realizes_iff.mp hf x).trans (realizes_iff.mp hf' x).symm

/-- If `g` realizes `f`, it maps the barycentric support of `x` onto that of `f x`. -/
theorem Realizes.support_e_symm_val {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} {g : s.ι → t.ι} (hf : s.Realizes t g f) (x : M) :
    (t.e.symm (f x)).val.support = (s.e.symm x).val.support.image g := by
  classical
  rw [realizes_iff.mp hf,
    Finsupp.support_mapDomain_of_nonneg (AbstractSimplicialComplex.Realization.nonneg _ _)]

/-- **A map of vertices that realizes a map of spaces carries faces to faces.** If `g` realizes
`f`, then `g` maps each face of `s.K` to a face of `t.K`. -/
theorem Realizes.map_le {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} {g : s.ι → t.ι} (hf : s.Realizes t g f) :
    s.K.toPreAbstractSimplicialComplex.map g ≤ t.K.toPreAbstractSimplicialComplex := by
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨y, rfl⟩ := exists_support_eq hσ
  have h := support_mem _ (t.e.symm (f (s.e y)))
  rwa [hf.support_e_symm_val, Homeomorph.symm_apply_apply] at h

/-- If `g` realizes a surjective `f`, it maps the faces of `s.K` onto those of `t.K`. -/
theorem Realizes.map_eq {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} {g : s.ι → t.ι} (hf : s.Realizes t g f) (hf' : Function.Surjective f) :
    s.K.toPreAbstractSimplicialComplex.map g = t.K.toPreAbstractSimplicialComplex := by
  refine hf.map_le.antisymm fun _ hτ => ?_
  obtain ⟨y, rfl⟩ := exists_support_eq hτ
  obtain ⟨x, hx⟩ := hf' (t.e y)
  rw [← t.e.symm_apply_apply y, ← hx, hf.support_e_symm_val]
  exact ⟨_, support_mem _ _, rfl⟩

/-- The **simplicial map of a realization**: a map of vertices `g` that realizes a map of spaces
carries faces to faces (`OrderedTriangulation.Realizes.map_le`), so it is a simplicial map from
the triangulating complex of `s` to that of `t`. -/
def Realizes.simplicialMap {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} {g : s.ι → t.ι} (hf : s.Realizes t g f) :
    PreAbstractSimplicialComplex.SimplicialMap s.K.toPreAbstractSimplicialComplex
      t.K.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE g hf.map_le

/-- The simplicial map of a realization by `g` acts on vertices as `g`. -/
@[simp]
theorem Realizes.coe_simplicialMap {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} {g : s.ι → t.ι} (hf : s.Realizes t g f) : ⇑hf.simplicialMap = g :=
  PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE _ _

/-- A map of spaces `f : M → N` **is realized by an equivalence of vertices** for the ordered
triangulations `s` of `M` and `t` of `N` when some equivalence `e : s.ι ≃ t.ι` realizes it
(`OrderedTriangulation.Realizes`): the barycentric coordinates of `f x` for `t` are those of `x`
for `s`, carried along `e`. -/
def IsVertexRealized (s : OrderedTriangulation M) (t : OrderedTriangulation N) (f : M → N) :
    Prop :=
  ∃ e : s.ι ≃ t.ι, s.Realizes t e f

/-- The defining condition of `OrderedTriangulation.IsVertexRealized`. -/
theorem isVertexRealized_def {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} : s.IsVertexRealized t f ↔ ∃ e : s.ι ≃ t.ι, s.Realizes t e f :=
  Iff.rfl

/-- A map of spaces that an equivalence of vertices realizes is realized by an equivalence of
vertices. -/
theorem IsVertexRealized.of_realizes {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (e : s.ι ≃ t.ι) (he : s.Realizes t e f) : s.IsVertexRealized t f :=
  ⟨e, he⟩

/-- The identity of a space is realized by the identity of the vertices of any triangulation. -/
theorem isVertexRealized_id (s : OrderedTriangulation M) : s.IsVertexRealized s id :=
  ⟨Equiv.refl _, realizes_id s⟩

/-- If `f` is realized from `s` to `t` and `f'` from `t` to `u` by equivalences of vertices, then
`f' ∘ f` is realized from `s` to `u`, by their composite. -/
theorem IsVertexRealized.comp {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {u : OrderedTriangulation P} {f : M → N} {f' : N → P} (hf' : t.IsVertexRealized u f')
    (hf : s.IsVertexRealized t f) : s.IsVertexRealized u (f' ∘ f) :=
  let ⟨e, he⟩ := hf
  let ⟨e', he'⟩ := hf'
  ⟨e.trans e', by rw [Equiv.coe_trans]; exact he'.comp he⟩

/-- If `f` is realized from `s` to `t` by an equivalence of vertices, every right inverse of `f`
is realized from `t` to `s`, by the inverse equivalence. -/
theorem IsVertexRealized.symm {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} {f' : N → M} (hf : s.IsVertexRealized t f) (hf' : Function.RightInverse f' f) :
    t.IsVertexRealized s f' :=
  let ⟨e, he⟩ := hf
  ⟨e.symm, he.symm hf'⟩

/-! ### Piecewise-linear maps -/

/-- A map `f : M → N` is **piecewise linear** for the ordered triangulations `s` of `M` and `t`
of `N` when some map `F` of coordinate spaces, piecewise linear on the barycentric coordinates
`range s.coord` of the points of `M`, sends the barycentric coordinates of each `x : M` to those
of `f x`. The vertex orders play no role. -/
def IsPLMap (s : OrderedTriangulation M) (t : OrderedTriangulation N) (f : M → N) : Prop :=
  ∃ F : (s.ι → ℝ) → (t.ι → ℝ),
    TauCeti.IsPLOn F (range s.coord) ∧ ∀ x, F (s.coord x) = t.coord (f x)

/-- The witness characterization of `OrderedTriangulation.IsPLMap`. -/
theorem isPLMap_iff {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M → N} :
    s.IsPLMap t f ↔ ∃ F : (s.ι → ℝ) → (t.ι → ℝ),
      TauCeti.IsPLOn F (range s.coord) ∧ ∀ x, F (s.coord x) = t.coord (f x) :=
  Iff.rfl

/-- A map `f` is piecewise linear for `s` and `t` exactly when its reading in barycentric
coordinates, extended by `0` off `range s.coord`, is piecewise linear on `range s.coord`. The
extension is a canonical witness: any other agrees with it on `range s.coord`. -/
theorem isPLMap_iff_isPLOn_extend {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} :
    s.IsPLMap t f ↔ TauCeti.IsPLOn (Function.extend s.coord (t.coord ∘ f) 0) (range s.coord) := by
  have hext (x : M) : Function.extend s.coord (t.coord ∘ f) 0 (s.coord x) = t.coord (f x) :=
    s.coord_injective.extend_apply _ _ x
  refine ⟨fun ⟨F, hF, hFf⟩ => hF.congr ?_, fun h => ⟨_, h, hext⟩⟩
  rintro _ ⟨x, rfl⟩
  rw [hext, hFf]

/-- The identity is piecewise linear from an ordered triangulation to itself. -/
@[simp]
theorem isPLMap_id (s : OrderedTriangulation M) : s.IsPLMap s id :=
  ⟨id, TauCeti.isPLOn_id _, fun _ => rfl⟩

/-- A constant map is piecewise linear between any two ordered triangulations: in barycentric
coordinates it is a constant map. -/
@[simp]
theorem isPLMap_const (s : OrderedTriangulation M) (t : OrderedTriangulation N) (y : N) :
    s.IsPLMap t fun _ => y :=
  ⟨fun _ => t.coord y,
    TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ _) _, fun _ => rfl⟩

open Geometry.SimplicialComplex (Vertex) in
/-- **A map that is affine in the represented points is piecewise linear.** Let `M` be
triangulated by the vertex scheme of a geometric complex `L` in a real vector space `E`, on the
vertices of `L` as a type of their own, through a homeomorphism `e`. If a map `f : M → N` reads,
in the barycentric coordinates of a triangulation `t` of `N`, as an affine map `A` of the point
of `E` that a point of the realization represents, then `f` is piecewise linear: in barycentric
coordinates it is `A` composed with the linear map sending each vertex of `L` to its point. -/
theorem isPLMap_vertexScheme_of_coord_eq {E : Type u} [AddCommGroup E] [Module ℝ E]
    {L : Geometry.SimplicialComplex ℝ E} [LinearOrder L.Vertex] [Finite L.Vertex]
    (e : Realization (Vertex.vertexScheme L) ≃ₜ M)
    {t : OrderedTriangulation N} {f : M → N} (A : E →ᵃ[ℝ] (t.ι → ℝ))
    (hf : ∀ y, t.coord (f (e y)) =
      A (L.realizationToAmbient (Vertex.realizationHomeomorph L y))) :
    IsPLMap ⟨L.Vertex, Vertex.vertexScheme L, e⟩ t f := by
  have := Fintype.ofFinite L.Vertex
  have := Fintype.ofFinite t.ι
  let G : (L.Vertex → ℝ) →ᵃ[ℝ] (t.ι → ℝ) :=
    A.comp (Fintype.linearCombination ℝ (Vertex.val : L.Vertex → E)).toAffineMap
  refine isPLMap_iff.mpr
    ⟨G, TauCeti.isPLOn_continuousAffineMap ⟨G, G.continuous_of_finiteDimensional⟩ _,
      fun x => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [hf, coord_e_apply (s := ⟨L.Vertex, Vertex.vertexScheme L, e⟩),
    Vertex.realizationToAmbient_realizationHomeomorph]
  simp [G, ← Finsupp.linearCombination_eq_fintype_linearCombination_apply]

/-- Piecewise-linear maps compose. -/
theorem IsPLMap.comp {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {r : OrderedTriangulation P} {f : M → N} {g : N → P} (hg : t.IsPLMap r g)
    (hf : s.IsPLMap t f) : s.IsPLMap r (g ∘ f) := by
  obtain ⟨F, hF, hFf⟩ := hf
  obtain ⟨G, hG, hGg⟩ := hg
  refine ⟨G ∘ F, hG.comp hF ?_, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨f x, (hFf x).symm⟩
  · rw [Function.comp_apply, hFf, hGg, Function.comp_apply]

/-- A piecewise-linear map is continuous. -/
theorem IsPLMap.continuous {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M → N}
    (h : s.IsPLMap t f) : Continuous f := by
  obtain ⟨F, hF, hFf⟩ := h
  -- In coordinates `f` is the continuous map `F`.
  have hcoord : Continuous (t.coord ∘ f) :=
    (hF.continuousOn.comp_continuous s.continuous_coord fun x => mem_range_self x).congr hFf
  -- Barycentric coordinates are a closed embedding.
  exact t.isClosedEmbedding_coord.continuous_iff.mpr hcoord

/-- **An injective piecewise-linear map, in barycentric coordinates.** If `f` is piecewise linear
from `s` to `t` and injective, some map `F` of coordinate spaces, piecewise linear on the
barycentric coordinates `range s.coord` of the points of `M`, reads `f` in barycentric
coordinates, is injective on `range s.coord`, and maps it onto the barycentric coordinates of the
points of the image of `f`. -/
theorem IsPLMap.exists_injOn_image_eq {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (hf : s.IsPLMap t f) (hinj : Function.Injective f) :
    ∃ F : (s.ι → ℝ) → (t.ι → ℝ),
      TauCeti.IsPLOn F (range s.coord) ∧ (∀ x, F (s.coord x) = t.coord (f x)) ∧
        InjOn F (range s.coord) ∧ F '' range s.coord = range (t.coord ∘ f) := by
  obtain ⟨F, hF, hFf⟩ := hf
  refine ⟨F, hF, hFf, ?_, ?_⟩
  · -- Barycentric coordinates are injective, and so is `f`.
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
    rw [hFf, hFf] at h
    rw [hinj (t.coord_injective h)]
  · rw [← range_comp]
    exact congrArg range (funext hFf)

/-- **An injective piecewise-linear map has a piecewise-linear inverse on its image.** If `f` is
piecewise linear from `s` to `t` and injective, some map of coordinate spaces, piecewise linear on
the barycentric coordinates of the points of the image of `f`, sends the coordinates of `f x` to
those of `x`. In barycentric coordinates `f` is an injective PL map on the compact polyhedron of
`s.K` (`OrderedTriangulation.IsPLMap.exists_injOn_image_eq`), and a left inverse of such a map is
piecewise affine on its image. -/
theorem IsPLMap.exists_isPLOn_leftInverse {s : OrderedTriangulation M}
    {t : OrderedTriangulation N} {f : M → N} (hf : s.IsPLMap t f) (hinj : Function.Injective f) :
    ∃ G : (t.ι → ℝ) → (s.ι → ℝ),
      TauCeti.IsPLOn G (range (t.coord ∘ f)) ∧ ∀ x, G (t.coord (f x)) = s.coord x := by
  -- The coordinate spaces are normed with the sup norm, which needs `Fintype` instances.
  have := Fintype.ofFinite s.ι
  have := Fintype.ofFinite t.ι
  obtain ⟨F, hF, hFf, hFinj, himage⟩ := hf.exists_injOn_image_eq hinj
  obtain ⟨L, hLfin, hL⟩ := s.K.exists_space_eq_range_coe
  rw [← space_coordComplex, ← s.range_coord] at hL
  obtain ⟨G, hG⟩ : ∃ G, LeftInvOn G F (range s.coord) := ⟨_, hFinj.leftInvOn_invFunOn⟩
  have hpa := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn hLfin
    (by rwa [hL]) (by rwa [hL])
  rw [hL, himage] at hpa
  exact ⟨G, hpa.isPLOn, fun x => by rw [← hFf, hG (mem_range_self _)]⟩

/-- **An injective piecewise-linear map is a closed embedding**, as a continuous injection from a
compact space to a Hausdorff one, so a homeomorphism onto its image. -/
theorem IsPLMap.isClosedEmbedding {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (hf : s.IsPLMap t f) (hinj : Function.Injective f) :
    Topology.IsClosedEmbedding f :=
  have := s.compactSpace
  have := t.t2Space
  hf.continuous.isClosedEmbedding hinj

/-- **The inverse of a piecewise-linear homeomorphism is piecewise linear**, by
`OrderedTriangulation.IsPLMap.exists_isPLOn_leftInverse`: the image of a homeomorphism is the
whole space, so `range (t.coord ∘ f)` is `range t.coord`. -/
theorem IsPLMap.symm {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M ≃ₜ N}
    (hf : s.IsPLMap t f) : t.IsPLMap s f.symm := by
  obtain ⟨G, hG, hGf⟩ := hf.exists_isPLOn_leftInverse f.injective
  refine ⟨G, f.surjective.range_comp t.coord ▸ hG, fun z => ?_⟩
  simpa using hGf (f.symm z)

/-- Transporting the source triangulation along `g` replaces the map by its composite with
`g`. -/
@[simp]
theorem isPLMap_map_left_iff {N' : Type u} [TopologicalSpace N'] {s : OrderedTriangulation M}
    {t : OrderedTriangulation P} (g : M ≃ₜ N') {f : N' → P} :
    (s.map g).IsPLMap t f ↔ s.IsPLMap t (f ∘ g) := by
  have hrange : range (s.map g).coord = range s.coord := by
    rw [← g.symm.surjective.range_comp s.coord]
    exact congrArg range (funext (s.coord_map g))
  simp only [isPLMap_iff, hrange, g.surjective.forall, coord_map, Homeomorph.symm_apply_apply,
    Function.comp_apply]
  -- The two sides differ only in the vertex type `(s.map g).ι`, which is `s.ι` by definition.
  exact Iff.rfl

/-- Transporting the target triangulation along `g` replaces the map by its composite with
`g.symm`. -/
@[simp]
theorem isPLMap_map_right_iff {P' : Type v} [TopologicalSpace P'] {s : OrderedTriangulation M}
    {t : OrderedTriangulation N} (g : N ≃ₜ P') {f : M → P'} :
    s.IsPLMap (t.map g) f ↔ s.IsPLMap t (g.symm ∘ f) :=
  Iff.rfl

/-- A homeomorphism is piecewise linear from an ordered triangulation to its transport along
it. -/
theorem isPLMap_map {N' : Type u} [TopologicalSpace N'] (s : OrderedTriangulation M)
    (g : M ≃ₜ N') : s.IsPLMap (s.map g) g := by
  simp

/-- A map is piecewise linear as soon as, near the barycentric coordinates of each point of the
source, it is read in barycentric coordinates by a map that is piecewise linear there. -/
theorem isPLMap_of_locally {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M → N}
    (h : ∀ x : M, ∃ V : Set (s.ι → ℝ), IsOpen V ∧ s.coord x ∈ V ∧
      ∃ F : (s.ι → ℝ) → (t.ι → ℝ), TauCeti.IsPLOn F (range s.coord ∩ V) ∧
        ∀ x', s.coord x' ∈ V → F (s.coord x') = t.coord (f x')) :
    s.IsPLMap t f := by
  refine isPLMap_iff_isPLOn_extend.2 (TauCeti.isPLOn_of_locally fun _ hx => ?_)
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨V, hV, hxV, F, hF, hFf⟩ := h x
  refine ⟨V, hV, hxV, hF.congr ?_⟩
  rintro _ ⟨⟨x', rfl⟩, hx'⟩
  rw [s.coord_injective.extend_apply, Function.comp_apply, hFf x' hx']

/-! ### Piecewise-linear homeomorphisms -/

/-- A **piecewise-linear homeomorphism** from `(M, s)` to `(N, t)`: a homeomorphism `M ≃ₜ N`
that is piecewise linear for `s` and `t`. Its inverse is then piecewise linear too
(`OrderedTriangulation.IsPLMap.symm`). -/
structure PLHomeomorph (s : OrderedTriangulation M) (t : OrderedTriangulation N) where
  /-- The underlying homeomorphism. -/
  toHomeomorph : M ≃ₜ N
  /-- The homeomorphism is piecewise linear. -/
  isPLMap : s.IsPLMap t toHomeomorph

namespace PLHomeomorph

variable {s : OrderedTriangulation M} {t : OrderedTriangulation N} {r : OrderedTriangulation P}

instance : EquivLike (PLHomeomorph s t) M N where
  coe f := f.toHomeomorph
  inv f := f.toHomeomorph.symm
  left_inv f := f.toHomeomorph.left_inv
  right_inv f := f.toHomeomorph.right_inv
  coe_injective' f g h _ := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    obtain rfl : f = g := Homeomorph.ext (congrFun h)
    rfl

instance : HomeomorphClass (PLHomeomorph s t) M N where
  map_continuous f := f.toHomeomorph.continuous
  inv_continuous f := f.toHomeomorph.symm.continuous

@[simp]
theorem coe_toHomeomorph (f : PLHomeomorph s t) : ⇑f.toHomeomorph = f :=
  (rfl)

@[simp]
theorem coe_mk (h : M ≃ₜ N) (hh : s.IsPLMap t h) : ⇑(⟨h, hh⟩ : PLHomeomorph s t) = h :=
  (rfl)

@[ext]
theorem ext {f g : PLHomeomorph s t} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

theorem toHomeomorph_injective :
    Function.Injective (toHomeomorph : PLHomeomorph s t → M ≃ₜ N) := fun _ _ h =>
  ext fun x => congrArg (· x) h

/-- A piecewise-linear homeomorphism is piecewise linear. -/
@[simp]
theorem isPLMap_coe (f : PLHomeomorph s t) : s.IsPLMap t f :=
  f.isPLMap

/-- The identity, as a piecewise-linear homeomorphism. -/
protected def refl (s : OrderedTriangulation M) : PLHomeomorph s s where
  toHomeomorph := Homeomorph.refl M
  isPLMap := isPLMap_id s

/-- The inverse of a piecewise-linear homeomorphism; it is piecewise linear by
`OrderedTriangulation.IsPLMap.symm`. -/
protected def symm (f : PLHomeomorph s t) : PLHomeomorph t s where
  toHomeomorph := f.toHomeomorph.symm
  isPLMap := f.isPLMap.symm

/-- The composite of two piecewise-linear homeomorphisms. -/
protected def trans (f : PLHomeomorph s t) (g : PLHomeomorph t r) : PLHomeomorph s r where
  toHomeomorph := f.toHomeomorph.trans g.toHomeomorph
  isPLMap := g.isPLMap.comp f.isPLMap

@[simp]
theorem refl_toHomeomorph (s : OrderedTriangulation M) :
    (PLHomeomorph.refl s).toHomeomorph = Homeomorph.refl M :=
  (rfl)

@[simp]
theorem symm_toHomeomorph (f : PLHomeomorph s t) : f.symm.toHomeomorph = f.toHomeomorph.symm :=
  (rfl)

@[simp]
theorem trans_toHomeomorph (f : PLHomeomorph s t) (g : PLHomeomorph t r) :
    (f.trans g).toHomeomorph = f.toHomeomorph.trans g.toHomeomorph :=
  (rfl)

@[simp]
theorem coe_toHomeomorph_symm (f : PLHomeomorph s t) : ⇑f.toHomeomorph.symm = f.symm :=
  (rfl)

@[simp]
theorem coe_refl (s : OrderedTriangulation M) : ⇑(PLHomeomorph.refl s) = id :=
  (rfl)

theorem coe_trans (f : PLHomeomorph s t) (g : PLHomeomorph t r) : ⇑(f.trans g) = g ∘ f :=
  (rfl)

@[simp]
theorem trans_apply (f : PLHomeomorph s t) (g : PLHomeomorph t r) (x : M) :
    f.trans g x = g (f x) :=
  (rfl)

@[simp]
theorem symm_trans_apply (f : PLHomeomorph s t) (g : PLHomeomorph t r) (z : P) :
    (f.trans g).symm z = f.symm (g.symm z) :=
  (rfl)

@[simp]
theorem refl_symm (s : OrderedTriangulation M) :
    (PLHomeomorph.refl s).symm = PLHomeomorph.refl s :=
  (rfl)

theorem trans_assoc {Q : Type*} [TopologicalSpace Q] {q : OrderedTriangulation Q}
    (f : PLHomeomorph s t) (g : PLHomeomorph t r) (h : PLHomeomorph r q) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  (rfl)

@[simp]
theorem symm_apply_apply (f : PLHomeomorph s t) (x : M) : f.symm (f x) = x :=
  f.toHomeomorph.symm_apply_apply x

@[simp]
theorem apply_symm_apply (f : PLHomeomorph s t) (y : N) : f (f.symm y) = y :=
  f.toHomeomorph.apply_symm_apply y

@[simp]
theorem symm_comp_self (f : PLHomeomorph s t) : ⇑f.symm ∘ ⇑f = id :=
  funext f.symm_apply_apply

@[simp]
theorem self_comp_symm (f : PLHomeomorph s t) : ⇑f ∘ ⇑f.symm = id :=
  funext f.apply_symm_apply

/-- If a piecewise-linear homeomorphism between two triangulations of the same space is the
identity map, then so is its inverse. -/
theorem coe_symm_eq_id {s' : OrderedTriangulation M} {f : PLHomeomorph s s'} (h : ⇑f = id) :
    ⇑f.symm = id :=
  funext fun x => (congrFun h _).symm.trans (f.apply_symm_apply x)

@[simp]
theorem symm_symm (f : PLHomeomorph s t) : f.symm.symm = f :=
  (rfl)

@[simp]
theorem refl_trans (f : PLHomeomorph s t) : (PLHomeomorph.refl s).trans f = f :=
  (rfl)

@[simp]
theorem trans_refl (f : PLHomeomorph s t) : f.trans (PLHomeomorph.refl t) = f :=
  (rfl)

@[simp]
theorem self_trans_symm (f : PLHomeomorph s t) : f.trans f.symm = PLHomeomorph.refl s :=
  ext f.symm_apply_apply

@[simp]
theorem symm_trans_self (f : PLHomeomorph s t) : f.symm.trans f = PLHomeomorph.refl t :=
  ext f.apply_symm_apply

@[simp]
theorem trans_symm_cancel_left (e : PLHomeomorph s t) (f : PLHomeomorph s r) :
    e.trans (e.symm.trans f) = f :=
  ext fun _ => by rw [trans_apply, trans_apply, symm_apply_apply]

@[simp]
theorem symm_trans_cancel_left (e : PLHomeomorph s t) (f : PLHomeomorph t r) :
    e.symm.trans (e.trans f) = f :=
  ext fun _ => by rw [trans_apply, trans_apply, apply_symm_apply]

@[simp]
theorem trans_symm_cancel_right (e : PLHomeomorph s t) (f : PLHomeomorph r s) :
    (f.trans e).trans e.symm = f :=
  ext fun _ => by rw [trans_apply, trans_apply, symm_apply_apply]

@[simp]
theorem symm_trans_cancel_right (e : PLHomeomorph s t) (f : PLHomeomorph r t) :
    (f.trans e.symm).trans e = f :=
  ext fun _ => by rw [trans_apply, trans_apply, apply_symm_apply]

/-- A homeomorphism, as a piecewise-linear homeomorphism onto the transported triangulation. -/
def ofMap {N' : Type u} [TopologicalSpace N'] (s : OrderedTriangulation M) (g : M ≃ₜ N') :
    PLHomeomorph s (s.map g) where
  toHomeomorph := g
  isPLMap := isPLMap_map s g

@[simp]
theorem ofMap_toHomeomorph {N' : Type u} [TopologicalSpace N'] (s : OrderedTriangulation M)
    (g : M ≃ₜ N') : (ofMap s g).toHomeomorph = g :=
  (rfl)

@[simp]
theorem coe_ofMap {N' : Type u} [TopologicalSpace N'] (s : OrderedTriangulation M) (g : M ≃ₜ N') :
    ⇑(ofMap s g) = g :=
  (rfl)

/-- If a piecewise-linear homeomorphism `φ` carries `stratum` to `stratum'` along `e`, then
`φ.symm` carries `stratum'` to `stratum` along `e.symm`. -/
theorem stratum_symm_apply {I J : Type*} [LE I] [LE J] {stratum : M → I} {stratum' : N → J}
    {φ : PLHomeomorph s t} {e : I ≃o J} (h : ∀ x, stratum' (φ x) = e (stratum x)) (y : N) :
    stratum (φ.symm y) = e.symm (stratum' y) := by
  simpa using Equiv.symm_apply_comm_of_apply_comm φ.toHomeomorph.toEquiv e.toEquiv h y

end PLHomeomorph

/-! ### Maps induced by maps of vertices -/

/-- A map of spaces that is realized by a map of vertices is piecewise linear: in barycentric
coordinates it is a linear map. -/
theorem Realizes.isPLMap {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {g : s.ι → t.ι} {f : M → N} (hf : s.Realizes t g f) : s.IsPLMap t f := by
  refine ⟨FunOnFinite.continuousLinearMap ℝ ℝ g, ?_, fun x => ?_⟩
  · exact TauCeti.isPLOn_continuousAffineMap
      (FunOnFinite.continuousLinearMap ℝ ℝ g).toContinuousAffineMap _
  · obtain ⟨y, rfl⟩ := s.e.surjective x
    rw [coord_e_apply, coord_apply, realizes_iff_forall_realization.mp hf,
      FunOnFinite.continuousLinearMap_coe]

/-- If a map, read through the triangulations, is the realization of a simplicial map `φ`, then
the map of vertices of `φ` realizes it. -/
theorem realizes_of_realizationMap {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (φ : PreAbstractSimplicialComplex.SimplicialMap s.K.toPreAbstractSimplicialComplex
      t.K.toPreAbstractSimplicialComplex)
    (hf : ∀ y : Realization s.K, f (s.e y) = t.e (φ.realizationMap y)) : s.Realizes t φ f :=
  realizes_iff_forall_realization.mpr fun y => by
    rw [hf, Homeomorph.symm_apply_apply,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]

/-- If a map of vertices `g` realizes a map `f`, then `f` sends the point of `M` with
barycentric coordinates `y` to the point of `N` whose coordinates are the image of `y` under the
realization of the simplicial map of `g` (`OrderedTriangulation.Realizes.simplicialMap`). This is
the converse of `OrderedTriangulation.realizes_of_realizationMap`. -/
theorem Realizes.apply_e_eq_e_realizationMap {s : OrderedTriangulation M}
    {t : OrderedTriangulation N} {g : s.ι → t.ι} {f : M → N} (hf : s.Realizes t g f)
    (y : Realization s.K) : f (s.e y) = t.e (hf.simplicialMap.realizationMap y) := by
  refine t.e.symm.injective (Subtype.ext ?_)
  rw [Homeomorph.symm_apply_apply, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    Realizes.coe_simplicialMap]
  exact realizes_iff_forall_realization.mp hf y

/-- **A realized map is the realization of its map of vertices.** If a map of vertices `g`
realizes a continuous map `f`, then the triangulation homeomorphism of `s` followed by `f` is the
realization of the simplicial map of `g` (`OrderedTriangulation.Realizes.simplicialMap`) followed
by the triangulation homeomorphism of `t`. This is the converse of
`OrderedTriangulation.realizes_of_realizationMap`. -/
theorem Realizes.comp_e_eq_e_comp_realizationMap {s : OrderedTriangulation M}
    {t : OrderedTriangulation N} {g : s.ι → t.ι} {f : C(M, N)} (hf : s.Realizes t g f) :
    f.comp s.e.toContinuousMap =
      t.e.toContinuousMap.comp
        hf.simplicialMap.realizationMap :=
  ContinuousMap.ext hf.apply_e_eq_e_realizationMap

namespace PLHomeomorph

/-- The piecewise-linear homeomorphism given by an equivalence `g` of vertices that maps the
triangulating complex of `s` onto that of `t`: read through the triangulations, it pushes
barycentric coordinates forward along `g`
(`OrderedTriangulation.PLHomeomorph.e_symm_ofVertexEquiv_apply_val`). -/
def ofVertexEquiv {s : OrderedTriangulation M} {t : OrderedTriangulation N} (g : s.ι ≃ t.ι)
    (hK : s.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex) : PLHomeomorph s t where
  toHomeomorph := s.e.symm.trans ((realizationEquivOfMapEq hK).trans t.e)
  isPLMap := ((realizes_iff_forall_realization (g := g)).mpr (fun y => by
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      realizationEquivOfMapEq_apply_val])).isPLMap

@[simp]
theorem ofVertexEquiv_toHomeomorph {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    (g : s.ι ≃ t.ι) (hK : s.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex) :
    (ofVertexEquiv g hK).toHomeomorph = s.e.symm.trans ((realizationEquivOfMapEq hK).trans t.e) :=
  (rfl)

/-- Read through the triangulations, `ofVertexEquiv g hK` pushes barycentric coordinates forward
along `g`. -/
@[simp]
theorem e_symm_ofVertexEquiv_apply_val {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    (g : s.ι ≃ t.ι) (hK : s.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex) (x : M) :
    (t.e.symm (ofVertexEquiv g hK x)).val = Finsupp.mapDomain g (s.e.symm x).val := by
  rw [← coe_toHomeomorph, ofVertexEquiv_toHomeomorph, Homeomorph.trans_apply,
    Homeomorph.trans_apply, Homeomorph.symm_apply_apply, realizationEquivOfMapEq_apply_val]

/-- The equivalence of vertices `g` realizes the piecewise-linear homeomorphism
`ofVertexEquiv g hK`. -/
theorem realizes_ofVertexEquiv {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    (g : s.ι ≃ t.ι) (hK : s.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex) : s.Realizes t g (ofVertexEquiv g hK) :=
  realizes_iff.mpr (e_symm_ofVertexEquiv_apply_val g hK)

/-- The piecewise-linear homeomorphism given by an equivalence `g` of vertices is the map `f`
exactly when `g` realizes `f`. -/
theorem coe_ofVertexEquiv_eq_iff {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    (g : s.ι ≃ t.ι) (hK : s.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex) {f : M → N} :
    ⇑(ofVertexEquiv g hK) = f ↔ s.Realizes t g f :=
  ⟨fun h => h ▸ realizes_ofVertexEquiv g hK, (realizes_ofVertexEquiv g hK).eq⟩

/-- The piecewise-linear homeomorphism given by the identity of the vertices is the identity. -/
@[simp]
theorem ofVertexEquiv_refl {s : OrderedTriangulation M}
    (hK : s.K.toPreAbstractSimplicialComplex.map (Equiv.refl s.ι).toEmbedding =
      s.K.toPreAbstractSimplicialComplex) :
    ofVertexEquiv (Equiv.refl s.ι) hK = PLHomeomorph.refl s :=
  DFunLike.coe_injective <| (coe_ofVertexEquiv_eq_iff _ hK).mpr <| by
    rw [Equiv.coe_refl, coe_refl]
    exact realizes_id s

/-- The piecewise-linear homeomorphism given by the inverse of an equivalence of vertices is the
inverse of the one given by the equivalence. -/
theorem ofVertexEquiv_symm {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    (g : s.ι ≃ t.ι) (hK : s.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex)
    (hK' : t.K.toPreAbstractSimplicialComplex.map g.symm.toEmbedding =
      s.K.toPreAbstractSimplicialComplex) :
    ofVertexEquiv g.symm hK' = (ofVertexEquiv g hK).symm :=
  DFunLike.coe_injective <| (coe_ofVertexEquiv_eq_iff g.symm hK').mpr <|
    (realizes_ofVertexEquiv g hK).symm (ofVertexEquiv g hK).apply_symm_apply

/-- The piecewise-linear homeomorphism given by a composite of equivalences of vertices is the
composite of those given by the two equivalences. -/
theorem ofVertexEquiv_trans {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {u : OrderedTriangulation P} (g : s.ι ≃ t.ι) (h : t.ι ≃ u.ι)
    (hg : s.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex)
    (hh : t.K.toPreAbstractSimplicialComplex.map h.toEmbedding =
      u.K.toPreAbstractSimplicialComplex)
    (hgh : s.K.toPreAbstractSimplicialComplex.map (g.trans h).toEmbedding =
      u.K.toPreAbstractSimplicialComplex) :
    ofVertexEquiv (g.trans h) hgh = (ofVertexEquiv g hg).trans (ofVertexEquiv h hh) :=
  DFunLike.coe_injective <| (coe_ofVertexEquiv_eq_iff _ hgh).mpr <| by
    rw [Equiv.coe_trans, coe_trans]
    exact (realizes_ofVertexEquiv h hh).comp (realizes_ofVertexEquiv g hg)

end PLHomeomorph

/-! ### Changing the order of the vertices -/

/-- The ordered triangulation `t` with its vertices ordered by another linear order `o`: the
vertex type, the triangulating complex and the triangulation homeomorphism are those of `t`. The
body is exposed so that these are those of `t` by definition, and `implicit_reducible` so that
its vertex type unfolds to `t.ι` when implicit arguments are unified. The order is `o` with the
decidable equality of `t` in place of that of `o`, so that `t` and `t.reorder o` decide equality
of vertices by the same instance: images of faces under maps into the vertices, and complexes
glued from them, then agree without patching instances. -/
@[expose, implicit_reducible]
def reorder (t : OrderedTriangulation M) (o : LinearOrder t.ι) : OrderedTriangulation M where
  ι := t.ι
  linearOrder := o.withDecidableEq t.linearOrder.toDecidableEq
  K := t.K
  e := t.e

section Reorder

variable (t : OrderedTriangulation M) (o : LinearOrder t.ι)

/-- The vertices of `t.reorder o` are ordered by `o`. -/
theorem linearOrder_reorder : (t.reorder o).linearOrder = o :=
  o.withDecidableEq_eq _

/-- The triangulating complex of `t.reorder o` is that of `t`. -/
@[simp]
theorem reorder_K : (t.reorder o).K = t.K :=
  (rfl)

/-- The triangulation homeomorphism of `t.reorder o` is that of `t`. -/
@[simp]
theorem reorder_e : (t.reorder o).e = t.e :=
  (rfl)

/-- Ordering the vertices of `t` by their own order gives `t` back. -/
@[simp]
theorem reorder_linearOrder : t.reorder t.linearOrder = t :=
  (rfl)

/-- Changing the order of the vertices twice is changing it to the second order. -/
@[simp]
theorem reorder_reorder (o' : LinearOrder (t.reorder o).ι) :
    (t.reorder o).reorder o' = t.reorder o' :=
  (rfl)

end Reorder

namespace PLHomeomorph

/-- The identity of `M`, as a piecewise-linear homeomorphism from `t` to `t.reorder o`: the
homeomorphism that the identity of the vertices gives (`ofVertexEquiv`). -/
def reorder (t : OrderedTriangulation M) (o : LinearOrder t.ι) : PLHomeomorph t (t.reorder o) :=
  ofVertexEquiv (Equiv.refl t.ι) <| by
    rw [Equiv.coe_toEmbedding, Equiv.coe_refl]
    -- The local order `o` would give its own decidable equality; `t.reorder o` keeps that of `t`.
    let : DecidableEq t.ι := t.linearOrder.toDecidableEq
    exact PreAbstractSimplicialComplex.map_id

/-- The piecewise-linear homeomorphism from `t` to `t.reorder o` is the identity of `M`. -/
@[simp]
theorem coe_reorder (t : OrderedTriangulation M) (o : LinearOrder t.ι) : ⇑(reorder t o) = id :=
  (coe_ofVertexEquiv_eq_iff _ _).mpr <| by
    rw [Equiv.coe_refl]
    exact realizes_id t

/-- The inverse of the piecewise-linear homeomorphism from `t` to `t.reorder o` is the identity
of `M`. -/
@[simp]
theorem coe_reorder_symm (t : OrderedTriangulation M) (o : LinearOrder t.ι) :
    ⇑(reorder t o).symm = id :=
  coe_symm_eq_id (coe_reorder t o)

end PLHomeomorph

/-- The identity of `M` is piecewise linear from `t` to `t.reorder o`. -/
theorem isPLMap_id_reorder (t : OrderedTriangulation M) (o : LinearOrder t.ι) :
    t.IsPLMap (t.reorder o) id := by
  simpa using (PLHomeomorph.reorder t o).isPLMap_coe

end OrderedTriangulation

end SymplecticGeometry

end
