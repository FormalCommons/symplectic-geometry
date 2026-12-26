/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
public import TauCeti.Topology.PL.Map
public import TauCeti.Topology.Triangulable.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.MapEquiv
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Vertex
public import SymplecticGeometry.Order.Basic
import SymplecticGeometry.Topology.Algebra.Monoid.FunOnFinite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.Topology.PL.Simplicial

/-!
# Ordered triangulations, piecewise-linear maps and the circle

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
(`OrderedTriangulation.Realizes.comp`), a map of vertices realizes at most one map of spaces
(`OrderedTriangulation.Realizes.eq`), and a realizing map of vertices carries faces to faces
(`OrderedTriangulation.Realizes.map_le`). A realized map is linear in barycentric
coordinates, hence piecewise linear (`OrderedTriangulation.Realizes.isPLMap`). A map that is
read as the realization of a simplicial map is realized by the map of vertices of the simplicial
map (`OrderedTriangulation.realizes_of_realizationMap`), so it is piecewise linear
(`OrderedTriangulation.isPLMap_of_realizationMap`). An equivalence of vertices that maps one
triangulating complex onto the other gives such a piecewise-linear homeomorphism
(`OrderedTriangulation.PLHomeomorph.ofVertexEquiv`). Products of ordered triangulations, whose
projections, symmetry and associator are maps of this kind, are in
`SymplecticGeometry/Topology/PL/Triangulation/Prod.lean`.

The circle `AddCircle 1` is triangulated by the boundary of the standard `2`-simplex
(`OrderedTriangulation.addCircle`), through the homeomorphism `addCircleHomeomorph` that maps
the arc `[k/3, (k+1)/3]` affinely onto the edge from the vertex `k mod 3` to the next one. Near
a vertex `j`, the point of the circle is then an affine function `addCircleLift j` of the
barycentric coordinates, and the coordinates of the point `θ` are a piecewise-linear function
`addCircleCoord` of `θ ∈ ℝ`. So a map into the circle that lifts, locally in barycentric
coordinates, to a piecewise-linear map into `ℝ` is piecewise linear
(`OrderedTriangulation.isPLMap_addCircle_of_locally`); this gives the translations of the circle,
and in `Prod.lean` its subtraction. Piecewise linearity is local in this sense for every target
(`OrderedTriangulation.isPLMap_of_locally`).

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
  coordinates.
* `OrderedTriangulation.IsPLMap`: piecewise-linear maps between triangulated spaces.
* `OrderedTriangulation.PLHomeomorph`: piecewise-linear homeomorphisms, with `refl`, `symm` and
  `trans`, and `PLHomeomorph.ofVertexEquiv`, given by an equivalence of vertices, which takes
  identities, inverses and composites of equivalences to those of piecewise-linear
  homeomorphisms (`PLHomeomorph.ofVertexEquiv_refl`, `PLHomeomorph.ofVertexEquiv_symm`,
  `PLHomeomorph.ofVertexEquiv_trans`).
* `OrderedTriangulation.reorder`: the same triangulation with another order on its vertices; the
  identity of the space is a piecewise-linear homeomorphism to it
  (`OrderedTriangulation.PLHomeomorph.reorder`, `OrderedTriangulation.PLHomeomorph.coe_reorder`).
* `OrderedTriangulation.addCircle`: the circle `AddCircle 1`, triangulated by the boundary of
  the standard `2`-simplex.

## Main results

* `OrderedTriangulation.compactSpace`, `OrderedTriangulation.t2Space`,
  `OrderedTriangulation.isTriangulable`: a space with an ordered triangulation is compact,
  Hausdorff and triangulable.
* `OrderedTriangulation.isEmpty_ι`, `OrderedTriangulation.notMem_K_of_isEmpty`: a triangulation
  of an empty space has no vertices and no faces.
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
* `OrderedTriangulation.isPLMap_addCircle_add_const`: the translations of the circle are
  piecewise linear.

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
API are not taken from Tau Ceti, nor are `Realizes` with its API, `isPLMap_iff_isPLOn_extend`,
`isPLMap_const`, `isPLMap_of_realizationMap`,
`e_symm_val_of_realizationMap`, `PLHomeomorph.ofVertexEquiv`, `reorder` with its API, the circle
and `isPLMap_of_locally`.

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

/-- If an equivalence of vertices `e` realizes `f` and `f'` is a right inverse of `f`, then
`e.symm` realizes `f'`. -/
theorem Realizes.symm {s : OrderedTriangulation M} {t : OrderedTriangulation N} {e : s.ι ≃ t.ι}
    {f : M → N} {f' : N → M} (hf : s.Realizes t e f) (hf' : Function.RightInverse f' f) :
    t.Realizes s e.symm f' :=
  realizes_iff.mpr fun y => by
    conv_rhs => rw [← hf' y, realizes_iff.mp hf, ← Finsupp.mapDomain_comp, e.symm_comp_self,
      Finsupp.mapDomain_id]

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
  rw [OrderIso.eq_symm_apply, ← h, PLHomeomorph.apply_symm_apply]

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

/-- If a map, read through the triangulations, is the realization of a simplicial map `φ`, then
the barycentric coordinates of the image of a point are those of the point, pushed forward along
the map of vertices of `φ`. -/
theorem e_symm_val_of_realizationMap {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (φ : PreAbstractSimplicialComplex.SimplicialMap s.K.toPreAbstractSimplicialComplex
      t.K.toPreAbstractSimplicialComplex)
    (hf : ∀ y : Realization s.K, f (s.e y) = t.e (φ.realizationMap y)) (x : M) :
    (t.e.symm (f x)).val = Finsupp.mapDomain φ (s.e.symm x).val :=
  realizes_iff.mp (realizes_of_realizationMap φ hf) x

/-- A map that, read through the triangulations, is the realization of a simplicial map is
piecewise linear. -/
theorem isPLMap_of_realizationMap {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (φ : PreAbstractSimplicialComplex.SimplicialMap s.K.toPreAbstractSimplicialComplex
      t.K.toPreAbstractSimplicialComplex)
    (hf : ∀ y : Realization s.K, f (s.e y) = t.e (φ.realizationMap y)) : s.IsPLMap t f :=
  (realizes_of_realizationMap φ hf).isPLMap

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

/-- If the piecewise-linear homeomorphism given by an equivalence `g` of vertices is the identity,
then `g` realizes the identity map. -/
theorem realizes_id_of_coe_ofVertexEquiv_eq_id {s t : OrderedTriangulation M}
    (g : s.ι ≃ t.ι) (hK : s.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex) (hg : ⇑(ofVertexEquiv g hK) = id) :
    s.Realizes t g id :=
  hg ▸ realizes_ofVertexEquiv g hK

/-- The piecewise-linear homeomorphism given by the identity of the vertices is the identity. -/
@[simp]
theorem ofVertexEquiv_refl {s : OrderedTriangulation M}
    (hK : s.K.toPreAbstractSimplicialComplex.map (Equiv.refl s.ι).toEmbedding =
      s.K.toPreAbstractSimplicialComplex) :
    ofVertexEquiv (Equiv.refl s.ι) hK = PLHomeomorph.refl s :=
  DFunLike.coe_injective <| (realizes_ofVertexEquiv _ hK).eq <| by
    rw [Equiv.coe_refl, coe_refl]
    exact realizes_id s

/-- The piecewise-linear homeomorphism given by the inverse of an equivalence of vertices is the
inverse of the one given by the equivalence. -/
theorem ofVertexEquiv_symm {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    (g : s.ι ≃ t.ι) (hK : s.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex)
    (hK' : t.K.toPreAbstractSimplicialComplex.map g.symm.toEmbedding =
      s.K.toPreAbstractSimplicialComplex) :
    ofVertexEquiv g.symm hK' = (ofVertexEquiv g hK).symm := by
  have h := ((realizes_ofVertexEquiv g.symm hK').comp (realizes_ofVertexEquiv g hK)).eq <| by
    rw [Equiv.symm_comp_self]
    exact realizes_id s
  exact DFunLike.coe_injective <|
    Function.LeftInverse.eq_rightInverse (congrFun h) (ofVertexEquiv g hK).apply_symm_apply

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
  DFunLike.coe_injective <| (realizes_ofVertexEquiv _ hgh).eq <| by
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
  (realizes_ofVertexEquiv _ _).eq <| by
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

/-! ### The triangulated circle -/

section Circle

/-- The vertex of the boundary of the standard `2`-simplex at which the arc `[k/3, (k+1)/3]` of
the circle starts: the residue of `k` modulo `3`. -/
def addCircleVertex (k : ℤ) : Fin 3 :=
  ⟨(k % 3).toNat, by omega⟩

/-- The vertex of the next arc is the next vertex. -/
theorem addCircleVertex_add_one (k : ℤ) :
    addCircleVertex (k + 1) = addCircleVertex k + 1 := by
  ext; simp [addCircleVertex, Fin.val_add]; omega

/-- `addCircleVertex` has period `3`. -/
theorem addCircleVertex_add_three (k : ℤ) :
    addCircleVertex (k + 3) = addCircleVertex k := by
  ext; simp [addCircleVertex]

/-- The arc `[j/3, (j+1)/3]` starts at the vertex `j`. -/
theorem addCircleVertex_natCast_val (j : Fin 3) : addCircleVertex (j.val : ℤ) = j := by
  ext; simp [addCircleVertex]; omega

/-- The index of `addCircleVertex k` is the residue of `k` modulo `3`. -/
theorem natCast_val_addCircleVertex (k : ℤ) : ((addCircleVertex k).val : ℤ) = k % 3 := by
  simp [addCircleVertex]; omega

/-- The point of the edge from the vertex `a` to the vertex `a + 1` of the boundary of the
standard `2`-simplex with weight `u` on `a + 1`. -/
def addCircleEdgePoint (a : Fin 3) (u : ℝ) : Fin 3 → ℝ :=
  (1 - u) • Pi.single a 1 + u • Pi.single (a + 1) 1

theorem addCircleEdgePoint_def (a : Fin 3) (u : ℝ) :
    addCircleEdgePoint a u = (1 - u) • Pi.single a 1 + u • Pi.single (a + 1) 1 :=
  (rfl)

/-- The weight of `addCircleEdgePoint a u` on the starting vertex `a` is `1 - u`. -/
@[simp]
theorem addCircleEdgePoint_apply_self (a : Fin 3) (u : ℝ) :
    addCircleEdgePoint a u a = 1 - u := by
  fin_cases a <;> simp [addCircleEdgePoint]

/-- The weight of `addCircleEdgePoint a u` on the end vertex `a + 1` is `u`. -/
@[simp]
theorem addCircleEdgePoint_apply_add_one (a : Fin 3) (u : ℝ) :
    addCircleEdgePoint a u (a + 1) = u := by
  fin_cases a <;> simp [addCircleEdgePoint]

/-- The weight of `addCircleEdgePoint a u` on the third vertex `a + 2` is `0`. -/
@[simp]
theorem addCircleEdgePoint_apply_add_two (a : Fin 3) (u : ℝ) :
    addCircleEdgePoint a u (a + 2) = 0 := by
  fin_cases a <;> simp [addCircleEdgePoint]

/-- The barycentric coordinates, on the boundary of the standard `2`-simplex, of the point `θ`
of the circle: the arc `[k/3, (k+1)/3]` runs affinely along the edge from the vertex
`addCircleVertex k` to the next one. -/
def addCircleCoord (θ : ℝ) : Fin 3 → ℝ :=
  addCircleEdgePoint (addCircleVertex ⌊3 * θ⌋) (Int.fract (3 * θ))

theorem addCircleCoord_def (θ : ℝ) :
    addCircleCoord θ = addCircleEdgePoint (addCircleVertex ⌊3 * θ⌋) (Int.fract (3 * θ)) :=
  (rfl)

/-- On the arc `[k/3, (k+1)/3]`, `addCircleCoord` runs affinely along an edge. -/
theorem addCircleCoord_div_three (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    addCircleCoord ((k + u) / 3) = addCircleEdgePoint (addCircleVertex k) u := by
  have h3 : 3 * ((k + u) / 3) = k + u := by ring
  rcases hu.2.lt_or_eq with hu1 | rfl
  · have hfl : ⌊(k : ℝ) + u⌋ = k := by
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨hu.1, hu1⟩, add_zero]
    rw [addCircleCoord_def, h3, hfl, Int.fract, hfl]
    simp
  · have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by
      rw [← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    rw [addCircleCoord_def, h3, hfl, Int.fract, hfl, addCircleVertex_add_one]
    simp [addCircleEdgePoint]

/-- `addCircleCoord` has period `1`. -/
theorem addCircleCoord_add_one (θ : ℝ) : addCircleCoord (θ + 1) = addCircleCoord θ := by
  have h3 : 3 * (θ + 1) = 3 * θ + (3 : ℤ) := by push_cast; ring
  rw [addCircleCoord_def, addCircleCoord_def, h3, Int.floor_add_intCast,
    addCircleVertex_add_three, Int.fract_add_intCast]

/-- `addCircleCoord` is periodic of period `1`. -/
theorem addCircleCoord_periodic : Function.Periodic addCircleCoord 1 :=
  addCircleCoord_add_one

/-- For `0 ≤ u ≤ 1`, `addCircleEdgePoint a u` lies in the coordinate image of the realization of
the boundary of the standard `2`-simplex. -/
theorem addCircleEdgePoint_mem_range (a : Fin 3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    addCircleEdgePoint a u ∈ range fun y : Realization (standardSuccSimplexBoundary 1) =>
      (y.val : Fin 3 → ℝ) := by
  obtain ⟨hu0, hu1⟩ := hu
  have hsum : ∑ i, addCircleEdgePoint a u i = 1 := by
    fin_cases a <;> simp [addCircleEdgePoint, Fin.sum_univ_three]
  rw [mem_range_realization_coe_iff, mem_standardSuccSimplexBoundary_iff]
  refine ⟨fun i => ?_, hsum, ?_, ?_⟩
  · fin_cases a <;> fin_cases i <;> simp [addCircleEdgePoint] <;> linarith
  · rw [Finsupp.support_nonempty_iff]
    rintro h
    have h' : ∀ i, addCircleEdgePoint a u i = 0 := fun i => by
      simpa using DFunLike.congr_fun h i
    simp [h'] at hsum
  · refine Finset.ssubset_univ_iff.mpr fun h => ?_
    have : a + 2 ∈ (Finsupp.equivFunOnFinite.symm (addCircleEdgePoint a u)).support :=
      h ▸ Finset.mem_univ _
    rw [Finsupp.mem_support_iff] at this
    apply this
    fin_cases a <;> simp [addCircleEdgePoint]
/-- The affine map of the line onto the line through the vertices `addCircleVertex k` and the
next one, that agrees with `addCircleCoord` on the arc `[k/3, (k+1)/3]`. -/
private def addCircleArc (k : ℤ) : ℝ →ᴬ[ℝ] (Fin 3 → ℝ) :=
  ContinuousAffineMap.const ℝ ℝ (addCircleEdgePoint (addCircleVertex k) (-k)) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((3 : ℝ) • (Pi.single (addCircleVertex k + 1) 1 - Pi.single (addCircleVertex k) 1 :
        Fin 3 → ℝ))).toContinuousAffineMap

private theorem addCircleArc_apply (k : ℤ) (θ : ℝ) :
    addCircleArc k θ = addCircleEdgePoint (addCircleVertex k) (3 * θ - k) := by
  ext i
  simp [addCircleArc, addCircleEdgePoint]
  ring

private theorem eqOn_addCircleCoord_addCircleArc (k : ℤ) :
    EqOn addCircleCoord (addCircleArc k) (Icc (k / 3) ((k + 1) / 3)) := by
  intro θ hθ
  have hu : 3 * θ - k ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := hθ
    constructor <;> linarith
  have hθ' : θ = (k + (3 * θ - k)) / 3 := by ring
  rw [addCircleArc_apply, hθ', addCircleCoord_div_three k hu, ← hθ']

/-- `addCircleCoord` is piecewise linear on the line. -/
theorem isPLOn_addCircleCoord (s : Set ℝ) : TauCeti.IsPLOn addCircleCoord s := by
  refine (TauCeti.isPLOn_of_locallyFinite (C := fun k : ℤ => Icc ((k : ℝ) / 3) ((k + 1) / 3))
    (A := addCircleArc) (s := univ) (fun x _ => ?_) (fun k => ?_) (fun θ _ => ?_)
    (fun k => (eqOn_addCircleCoord_addCircleArc k).mono inter_subset_right)).mono (subset_univ s)
  · refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (Set.finite_Icc (⌊3 * x⌋ - 3) (⌊3 * x⌋ + 3)).subset ?_⟩
    rintro k ⟨y, ⟨hy1, hy2⟩, hy3, hy4⟩
    have h1 := Int.floor_le (3 * x)
    have h2 := Int.lt_floor_add_one (3 * x)
    have hk1 : (k : ℝ) < ⌊3 * x⌋ + 4 := by linarith
    have hk2 : (⌊3 * x⌋ : ℝ) - 4 < k := by linarith
    constructor
    · have : ⌊3 * x⌋ - 4 < k := by exact_mod_cast hk2
      omega
    · have : k < ⌊3 * x⌋ + 4 := by exact_mod_cast hk1
      omega
  · have hset : Icc ((k : ℝ) / 3) ((k + 1) / 3) =
        {x | ContinuousAffineMap.const ℝ ℝ ((k : ℝ) / 3) x ≤ ContinuousAffineMap.id ℝ ℝ x} ∩
          {x | ContinuousAffineMap.id ℝ ℝ x ≤
            ContinuousAffineMap.const ℝ ℝ (((k : ℝ) + 1) / 3) x} := by
      ext x
      simp
    rw [hset]
    exact (TauCeti.isConvexPolyhedron_setOf_apply_le_apply _ _).inter
      (TauCeti.isConvexPolyhedron_setOf_apply_le_apply _ _)
  · refine mem_iUnion.mpr ⟨⌊3 * θ⌋, ?_, ?_⟩
    · have := Int.floor_le (3 * θ)
      linarith
    · have := Int.lt_floor_add_one (3 * θ)
      linarith

/-- On the open star of the vertex `j` of the boundary of the standard `2`-simplex, an affine
lift to `ℝ` of the point of the circle with barycentric coordinates `z`. -/
def addCircleLift (j : Fin 3) : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (Fin 3 → ℝ) ((j.val : ℝ) / 3) +
    ((1 / 3 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (j + 1) -
      ContinuousLinearMap.proj (j + 2))).toContinuousAffineMap

/-- The affine lift at the vertex `j` in coordinates. -/
theorem addCircleLift_apply (j : Fin 3) (z : Fin 3 → ℝ) :
    addCircleLift j z = (j.val + z (j + 1) - z (j + 2)) / 3 := by
  simp [addCircleLift]
  ring

private theorem coe_eq_coe_of_sub_eq_intCast {x y : ℝ} {m : ℤ} (h : x - y = m) :
    (x : AddCircle (1 : ℝ)) = y := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact ⟨m, by simp [h]⟩

/-- On the open star of the vertex `j`, the affine lift `addCircleLift j` is a right inverse of
`addCircleCoord`. -/
theorem addCircleCoord_addCircleLift {z : Fin 3 → ℝ}
    (hz : z ∈ range fun y : Realization (standardSuccSimplexBoundary 1) => (y.val : Fin 3 → ℝ))
    {j : Fin 3} (hj : 0 < z j) : addCircleCoord (addCircleLift j z) = z := by
  have hz' := hz
  rw [mem_range_realization_coe_iff] at hz
  rw [range_realization_coe_standardSuccSimplexBoundary] at hz'
  obtain ⟨hnn, hsum, -⟩ := hz
  obtain ⟨-, i, hi⟩ := hz'
  rw [Fin.sum_univ_three] at hsum
  obtain ⟨_, _, _⟩ : 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 := ⟨hnn 0, hnn 1, hnn 2⟩
  have hij : i = j + 1 ∨ i = j + 2 := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hij with rfl | rfl
  · have hv : addCircleVertex ((j.val : ℤ) - 1) = j + 2 := by
      fin_cases j <;> rfl
    have hL : addCircleLift j z = (((j.val : ℤ) - 1 : ℤ) + (1 - z (j + 2))) / 3 := by
      rw [addCircleLift_apply, hi]
      push_cast
      ring
    rw [hL, addCircleCoord_div_three _ ⟨?_, ?_⟩, hv]
    · ext i
      fin_cases j <;> fin_cases i <;> simp_all [addCircleEdgePoint] <;> linarith
    · fin_cases j <;> simp_all <;> linarith
    · fin_cases j <;> simp_all
  · have hL : addCircleLift j z = (((j.val : ℤ) : ℤ) + z (j + 1)) / 3 := by
      rw [addCircleLift_apply, hi]
      push_cast
      ring
    rw [hL, addCircleCoord_div_three _ ⟨?_, ?_⟩, addCircleVertex_natCast_val]
    · ext i
      fin_cases j <;> fin_cases i <;> simp_all [addCircleEdgePoint] <;> linarith
    · fin_cases j <;> simp_all
    · fin_cases j <;> simp_all <;> linarith
private theorem coe_addCircleLift_addCircleEdgePoint (k : ℤ) {u : ℝ} {j : Fin 3}
    (hj : 0 < addCircleEdgePoint (addCircleVertex k) u j) :
    ((addCircleLift j (addCircleEdgePoint (addCircleVertex k) u) : ℝ) : AddCircle (1 : ℝ)) =
      ((k + u) / 3 : ℝ) := by
  have ha : ((addCircleVertex k).val : ℤ) = k % 3 := natCast_val_addCircleVertex k
  have hb : ((addCircleVertex k + 1).val : ℤ) = (k + 1) % 3 := by
    rw [← addCircleVertex_add_one, natCast_val_addCircleVertex]
  generalize addCircleVertex k = a at ha hb hj ⊢
  have hja : j = a ∨ j = a + 1 ∨ j = a + 2 := by
    fin_cases a <;> fin_cases j <;> simp
  rcases hja with rfl | rfl | rfl
  · refine coe_eq_coe_of_sub_eq_intCast (m := -(k / 3)) ?_
    rw [addCircleLift_apply, addCircleEdgePoint_apply_add_one, addCircleEdgePoint_apply_add_two]
    have hdiv : ((k % 3 : ℤ) : ℝ) + 3 * ((k / 3 : ℤ) : ℝ) = k := by
      exact_mod_cast (by omega : k % 3 + 3 * (k / 3) = k)
    have : (j.val : ℝ) = ((k % 3 : ℤ) : ℝ) := by rw [← ha]; rfl
    push_cast
    linarith
  · have hdiv : (((k + 1) % 3 : ℤ) : ℝ) + 3 * (((k + 1) / 3 : ℤ) : ℝ) = k + 1 := by
      exact_mod_cast (by omega : (k + 1) % 3 + 3 * ((k + 1) / 3) = k + 1)
    refine coe_eq_coe_of_sub_eq_intCast (m := -((k + 1) / 3)) ?_
    have h2 : a + 1 + 1 = a + 2 := by rw [add_assoc]; rfl
    have h3 : a + 1 + 2 = a := by rw [add_assoc]; exact add_zero _
    have : ((a + 1).val : ℝ) = (((k + 1) % 3 : ℤ) : ℝ) := by rw [← hb]; rfl
    rw [addCircleLift_apply, h2, h3, addCircleEdgePoint_apply_add_two,
      addCircleEdgePoint_apply_self]
    push_cast
    linarith
  · simp at hj

/-- Where the coordinate `j` of `addCircleCoord θ` is positive, the affine lift `addCircleLift j`
recovers `θ` up to an integer. -/
theorem coe_addCircleLift_addCircleCoord (θ : ℝ) {j : Fin 3} (hj : 0 < addCircleCoord θ j) :
    ((addCircleLift j (addCircleCoord θ) : ℝ) : AddCircle (1 : ℝ)) = θ := by
  rw [addCircleCoord_def] at hj ⊢
  rw [coe_addCircleLift_addCircleEdgePoint _ hj, Int.fract]
  congr 1
  ring

/-- The barycentric coordinates of a point of the circle, on the boundary of the standard
`2`-simplex, lie in the coordinate image of its realization. -/
theorem addCircleCoord_mem_range (θ : ℝ) :
    addCircleCoord θ ∈ range fun y : Realization (standardSuccSimplexBoundary 1) =>
      (y.val : Fin 3 → ℝ) :=
  addCircleEdgePoint_mem_range _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The coordinate image of the realization of the boundary of the standard `2`-simplex. -/
private abbrev addCircleRange : Set (Fin 3 → ℝ) :=
  range fun y : Realization (standardSuccSimplexBoundary 1) => (y.val : Fin 3 → ℝ)

/-- The map from the circle to the coordinate image of the boundary of the standard
`2`-simplex. -/
private def addCircleToRange : AddCircle (1 : ℝ) → addCircleRange :=
  (show Function.Periodic (fun θ => (⟨addCircleCoord θ, addCircleCoord_mem_range θ⟩ :
    addCircleRange)) 1 from fun θ => Subtype.ext (addCircleCoord_add_one θ)).lift

private theorem coe_addCircleToRange_coe (θ : ℝ) :
    (addCircleToRange θ : Fin 3 → ℝ) = addCircleCoord θ :=
  (rfl)

private theorem continuous_addCircleToRange : Continuous addCircleToRange :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <|
    (continuousOn_univ.mp (isPLOn_addCircleCoord univ).continuousOn).subtype_mk _

private theorem bijective_addCircleToRange : Function.Bijective addCircleToRange := by
  constructor
  · intro a b hab
    induction a using QuotientAddGroup.induction_on with | H θ => ?_
    induction b using QuotientAddGroup.induction_on with | H θ' => ?_
    have h : addCircleCoord θ = addCircleCoord θ' := by
      rw [← coe_addCircleToRange_coe, ← coe_addCircleToRange_coe]
      exact congrArg Subtype.val hab
    obtain ⟨y, hy⟩ := addCircleCoord_mem_range θ
    obtain ⟨j, hj⟩ := (standardSuccSimplexBoundary 1).exists_mem_openStarRealization y
    replace hj : 0 < addCircleCoord θ j := hy ▸ (mem_openStarRealization _).mp hj
    rw [← coe_addCircleLift_addCircleCoord θ hj, ← coe_addCircleLift_addCircleCoord θ' (h ▸ hj),
      h]
  · rintro ⟨z, y, rfl⟩
    obtain ⟨j, hj⟩ := (standardSuccSimplexBoundary 1).exists_mem_openStarRealization y
    exact ⟨_, Subtype.ext ((coe_addCircleToRange_coe _).trans
      (addCircleCoord_addCircleLift (mem_range_self y) ((mem_openStarRealization _).mp hj)))⟩

/-- The realization of the boundary of the standard `2`-simplex is homeomorphic to the circle
`AddCircle 1`, by the map that sends the edge from the vertex `j` to the vertex `j + 1` affinely
onto the arc `[j/3, (j+1)/3]`. -/
def addCircleHomeomorph : Realization (standardSuccSimplexBoundary 1) ≃ₜ AddCircle (1 : ℝ) :=
  ((standardSuccSimplexBoundary 1).realizationHomeomorphRange (Set.toFinite _)).trans
    (continuous_addCircleToRange.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ bijective_addCircleToRange)).symm

/-- The barycentric coordinates of the point `θ` of the circle. -/
@[simp]
theorem coe_addCircleHomeomorph_symm_coe (θ : ℝ) :
    ((addCircleHomeomorph.symm θ).val : Fin 3 → ℝ) = addCircleCoord θ := by
  rw [addCircleHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    coe_realizationHomeomorphRange_symm_apply]
  exact coe_addCircleToRange_coe θ

/-- On the open star of a vertex `j`, the circle is read through the affine lift
`addCircleLift j`. -/
theorem addCircleHomeomorph_apply (y : Realization (standardSuccSimplexBoundary 1)) {j : Fin 3}
    (hj : 0 < (y.val : Fin 3 → ℝ) j) : addCircleHomeomorph y = (addCircleLift j y.val : ℝ) := by
  apply addCircleHomeomorph.symm.injective
  rw [Homeomorph.symm_apply_apply]
  refine injective_realization_coe _ ?_
  simp only [coe_addCircleHomeomorph_symm_coe, addCircleCoord_addCircleLift (mem_range_self y) hj]

/-- The circle `AddCircle 1`, triangulated by the boundary of the standard `2`-simplex: the arc
`[k/3, (k+1)/3]` runs affinely along the edge from the vertex `k mod 3` to the next one. -/
@[expose] def addCircle : OrderedTriangulation (AddCircle (1 : ℝ)) :=
  (ofRealization (standardSuccSimplexBoundary 1)).map addCircleHomeomorph

/-- `OrderedTriangulation.addCircle` is the realization of the boundary of the standard
`2`-simplex, transported along `addCircleHomeomorph`. -/
theorem addCircle_eq_map :
    addCircle = (ofRealization (standardSuccSimplexBoundary 1)).map addCircleHomeomorph :=
  (rfl)

/-- The triangulation homeomorphism of `OrderedTriangulation.addCircle` is
`addCircleHomeomorph`. -/
theorem addCircle_e_apply (y : Realization addCircle.K) : addCircle.e y = addCircleHomeomorph y :=
  (rfl)

/-- The inverse of the triangulation homeomorphism of `OrderedTriangulation.addCircle`. -/
theorem addCircle_e_symm_apply (x : AddCircle (1 : ℝ)) :
    addCircle.e.symm x = addCircleHomeomorph.symm x :=
  (rfl)

/-- Where the barycentric coordinate `j` of a point `x` of the triangulated circle is positive,
the affine lift `addCircleLift j` of the barycentric coordinates of `x` recovers `x`. -/
theorem coe_addCircleLift_coord {x : AddCircle (1 : ℝ)} {j : Fin 3}
    (hj : 0 < addCircle.coord x j) :
    ((addCircleLift j (addCircle.coord x) : ℝ) : AddCircle (1 : ℝ)) = x := by
  rw [coord_apply] at hj ⊢
  conv_rhs => rw [← addCircle.e.apply_symm_apply x]
  rw [addCircle_e_apply]
  exact (addCircleHomeomorph_apply _ hj).symm

/-- A map into the triangulated circle is piecewise linear as soon as, near each point of the
barycentric coordinates of each point of the source, it lifts to `ℝ` through a map of the
barycentric coordinates that is piecewise linear there. -/
theorem isPLMap_addCircle_of_locally {s : OrderedTriangulation M} {f : M → AddCircle (1 : ℝ)}
    (h : ∀ x : M, ∃ V : Set (s.ι → ℝ), IsOpen V ∧ s.coord x ∈ V ∧
      ∃ F : (s.ι → ℝ) → ℝ, TauCeti.IsPLOn F (range s.coord ∩ V) ∧
        ∀ x', s.coord x' ∈ V → f x' = F (s.coord x')) :
    s.IsPLMap addCircle f := by
  refine isPLMap_of_locally fun x => ?_
  obtain ⟨V, hV, hxV, F, hF, hFf⟩ := h x
  refine ⟨V, hV, hxV, addCircleCoord ∘ F,
    (isPLOn_addCircleCoord univ).comp hF fun _ _ => mem_univ _, fun x' hx' => ?_⟩
  rw [hFf x' hx', coord_apply addCircle, addCircle_e_symm_apply]
  exact (coe_addCircleHomeomorph_symm_coe _).symm

/-- Each translation of the triangulated circle is piecewise linear. -/
theorem isPLMap_addCircle_add_const (a : AddCircle (1 : ℝ)) :
    addCircle.IsPLMap addCircle (· + a) := by
  induction a using QuotientAddGroup.induction_on with | H a => ?_
  refine isPLMap_addCircle_of_locally fun x => ?_
  obtain ⟨j, hj⟩ := addCircle.exists_coord_pos x
  refine ⟨{z | 0 < z j}, isOpen_lt continuous_const (continuous_apply j), hj,
    fun z => addCircleLift j z + a, ?_, fun x' hx' => ?_⟩
  · exact (TauCeti.isPLOn_continuousAffineMap
      (addCircleLift j + ContinuousAffineMap.const ℝ (Fin 3 → ℝ) a) _).congr fun z _ => by simp
  · conv_lhs => rw [← coe_addCircleLift_coord hx']
    -- `QuotientAddGroup.induction_on` writes `a` through the quotient map of `ℝ ⧸ zmultiples 1`,
    -- which is the coercion to `AddCircle 1` by definition: the `rfl` that ends `rw` sees this.
    rw [AddCircle.coe_add]

end Circle

end OrderedTriangulation

end SymplecticGeometry

end
