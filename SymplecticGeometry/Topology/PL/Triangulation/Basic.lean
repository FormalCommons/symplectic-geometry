/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.Topology.PL.Map
public import TauCeti.Topology.Triangulable.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.MapEquiv
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Data.Finsupp.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.Topology.Algebra.Monoid.FunOnFinite
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Glue
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Refinement
import TauCeti.Topology.PL.Simplicial
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision.Finite

/-!
# Ordered triangulations, piecewise-linear maps, the circle and retriangulations

An **ordered triangulation** of a topological space `M` is a finite, linearly ordered vertex type
`ι`, an abstract simplicial complex `K` on `ι`, and a homeomorphism from the weak realization of
`K` onto `M`. The order of the vertices makes every simplex of `K` an ordered simplex, so that it
can be read as a singular simplex. No condition is put on the links of `K`: unlike a
`TauCeti.PLStructure`, an ordered triangulation need not be a combinatorial manifold.

The triangulation homeomorphism belongs to the data. So two ordered triangulations of `M`
with the same complex need not make the identity of `M` piecewise linear between them.
For ordered triangulations `s` of `M` and `t` of `N`, `OrderedTriangulation.IsPLMap s t f`
asks that `f : M → N`, conjugated by `s.e` and `t.e`, agree on the realization of `s.K` with a
map `(s.ι → ℝ) → (t.ι → ℝ)` that satisfies `TauCeti.IsPLOn` on the set of barycentric
coordinate vectors of that realization. Such maps include the identity, are closed under
composition and continuous, and a homeomorphism among them has an inverse among them. Hence
the piecewise-linear homeomorphisms (`OrderedTriangulation.PLHomeomorph`) form a groupoid.

A map that, in barycentric coordinates, pushes the weights forward along a map of vertices is
linear there, hence piecewise linear (`OrderedTriangulation.isPLMap_of_mapDomain`); so is, in
particular, a map that is read as the realization of a simplicial map
(`OrderedTriangulation.isPLMap_of_realizationMap`); its barycentric coordinates are those of the
point pushed forward along the map of vertices
(`OrderedTriangulation.e_symm_val_of_realizationMap`). An equivalence of vertices that maps one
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

A **retriangulation** of an ordered triangulation `s` (`OrderedTriangulation.Retriangulation`)
is a finite geometric simplicial complex in the coordinate space `s.ι → ℝ` that subdivides the
coordinate complex of `s.K` (`AbstractSimplicialComplex.coordComplex`, whose simplices are
spanned by the standard basis vectors), together with an order of its vertices. Its vertex scheme
triangulates `M` (`Retriangulation.toOrderedTriangulation`), and the identity of `M` is a
piecewise-linear homeomorphism between this triangulation and `s`. Working in the coordinate
space makes Tau Ceti's subdivision theorems for geometric complexes available: a finite
subdivision of a subcomplex of a retriangulation extends to a retriangulation subdividing it, so
do finite subdivisions of finitely many subcomplexes that agree where they overlap, and two
retriangulations have a common refinement.

## Main definitions

* `OrderedTriangulation M`: a triangulation of `M` by a complex on a finite, linearly ordered
  vertex type.
* `OrderedTriangulation.ofRealization`: the realization of such a complex, triangulated by
  itself.
* `OrderedTriangulation.map`: transport of an ordered triangulation along a homeomorphism.
* `OrderedTriangulation.stdSimplex ι`: Mathlib's standard simplex on a nonempty finite linearly
  ordered type `ι`, triangulated by the full complex on `ι`.
* `OrderedTriangulation.IsPLMap`: piecewise-linear maps between triangulated spaces.
* `OrderedTriangulation.PLHomeomorph`: piecewise-linear homeomorphisms, with `refl`, `symm` and
  `trans`, and `PLHomeomorph.ofVertexEquiv`, given by an equivalence of vertices.
* `OrderedTriangulation.addCircle`: the circle `AddCircle 1`, triangulated by the boundary of
  the standard `2`-simplex.
* `OrderedTriangulation.Retriangulation`: retriangulations, with
  `Retriangulation.toOrderedTriangulation` and `Retriangulation.toPLHomeomorph`.
* `OrderedTriangulation.Retriangulation.Vertex`: the vertices of a geometric complex in a
  coordinate space, as a type of their own, which unlike the subtype of the coordinate space has
  no pointwise order; it is the vertex type of `Retriangulation.toOrderedTriangulation`, ordered by
  the retriangulation. `Retriangulation.Vertex.vertexScheme` is the vertex scheme relabelled onto
  it, and `Retriangulation.Vertex.realizationHomeomorph` identifies the two realizations.
* `OrderedTriangulation.Retriangulation.defaultVerticesOrderIso`: the vertices of the trivial
  retriangulation, the coordinate complex, are the vectors `Pi.single v 1`, ordered as the
  vertices `v` of `s`.

## Main results

* `OrderedTriangulation.compactSpace`, `OrderedTriangulation.t2Space`,
  `OrderedTriangulation.isTriangulable`: a space with an ordered triangulation is compact,
  Hausdorff and triangulable.
* `OrderedTriangulation.isPLMap_id`, `OrderedTriangulation.isPLMap_const`,
  `OrderedTriangulation.IsPLMap.comp`, `OrderedTriangulation.IsPLMap.continuous`,
  `OrderedTriangulation.IsPLMap.symm`.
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
* `OrderedTriangulation.Retriangulation.single_mem_vertices`: the vertices `Pi.single v 1` of the
  coordinate complex are vertices of every retriangulation.
* `OrderedTriangulation.Retriangulation.exists_isSubdivision_restrict_eq`: a retriangulation
  subdividing a given one and extending a given finite subdivision of a subcomplex.
* `OrderedTriangulation.Retriangulation.exists_isSubdivision_forall_restrictConvexHull_eq`: the
  same for finite subdivisions of finitely many subcomplexes that agree where they overlap, the
  agreement being read on closed simplices.
* `OrderedTriangulation.Retriangulation.exists_isSubdivision_isSubdivision`: two
  retriangulations have a common refinement.
* `OrderedTriangulation.Retriangulation.coe_default_e_symm_apply`: the barycentric coordinates
  of a point in the trivial retriangulation are its coordinates in `s`, moved along
  `v ↦ Pi.single v 1`.

## Implementation notes

Most of this file adapts Tau Ceti's `TauCeti/Topology/PL/Structure.lean`, with a vertex order
added and the combinatorial manifold condition left out. The following follow, in statement and
proof, the declarations of the same name in the namespace `TauCeti.PLStructure`:

* the structure `OrderedTriangulation` itself, from `TauCeti.PLStructure`;
* `ofRealization`, `ofRealization_e`, `map`, `map_e`, `map_refl` and `map_map`;
* `compactSpace` and `t2Space`;
* `IsPLMap`, from `TauCeti.PLStructure.IsPLMap`, and `isPLMap_iff`;
* `OrderedTriangulation.isPLMap_id`, `IsPLMap.comp` and `IsPLMap.continuous`;
* `isPLMap_map_left_iff`, `isPLMap_map_right_iff` and `isPLMap_map`.

`IsPLMap.exists_isPLOn_leftInverse` runs the proof of `TauCeti.PLStructure.IsPLMap.symm` for an
injective map on its image in place of a homeomorphism, and `IsPLMap.symm` is derived from it.

The standard simplex `stdSimplex`, `isTriangulable` and `PLHomeomorph` with its
API are not taken from Tau Ceti, nor are `isPLMap_const`, `isPLMap_of_mapDomain`,
`isPLMap_of_realizationMap`, `e_symm_val_of_realizationMap`, `PLHomeomorph.ofVertexEquiv`, the
circle and `isPLMap_of_locally`.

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

/-! ### Piecewise-linear maps -/

/-- A map `f : M → N` is **piecewise linear** for the ordered triangulations `s` of `M` and `t`
of `N` when, read in barycentric coordinates through `s.e` and `t.e`, it is the restriction of a
map of coordinate spaces which is piecewise linear on the coordinate image of the realization of
`s.K`. The vertex orders play no role. -/
def IsPLMap (s : OrderedTriangulation M) (t : OrderedTriangulation N) (f : M → N) : Prop :=
  ∃ F : (s.ι → ℝ) → (t.ι → ℝ),
    TauCeti.IsPLOn F (range fun y : Realization s.K => (y.val : s.ι → ℝ)) ∧
      ∀ y : Realization s.K, F (y.val : s.ι → ℝ) = ((t.e.symm (f (s.e y))).val : t.ι → ℝ)

/-- The witness characterization of `OrderedTriangulation.IsPLMap`. -/
theorem isPLMap_iff {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M → N} :
    s.IsPLMap t f ↔ ∃ F : (s.ι → ℝ) → (t.ι → ℝ),
      TauCeti.IsPLOn F (range fun y : Realization s.K => (y.val : s.ι → ℝ)) ∧
        ∀ y : Realization s.K, F (y.val : s.ι → ℝ) = ((t.e.symm (f (s.e y))).val : t.ι → ℝ) :=
  Iff.rfl

/-- The identity is piecewise linear from an ordered triangulation to itself. -/
@[simp]
theorem isPLMap_id (s : OrderedTriangulation M) : s.IsPLMap s id :=
  ⟨id, TauCeti.isPLOn_id _, fun y => by simp⟩

/-- A constant map is piecewise linear between any two ordered triangulations: in barycentric
coordinates it is a constant map. -/
@[simp]
theorem isPLMap_const (s : OrderedTriangulation M) (t : OrderedTriangulation N) (y : N) :
    s.IsPLMap t fun _ => y :=
  ⟨fun _ => ((t.e.symm y).val : t.ι → ℝ),
    TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ _) _, fun _ => rfl⟩

/-- Piecewise-linear maps compose. -/
theorem IsPLMap.comp {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {r : OrderedTriangulation P} {f : M → N} {g : N → P} (hg : t.IsPLMap r g)
    (hf : s.IsPLMap t f) : s.IsPLMap r (g ∘ f) := by
  obtain ⟨F, hF, hFf⟩ := hf
  obtain ⟨G, hG, hGg⟩ := hg
  refine ⟨G ∘ F, hG.comp hF ?_, fun y => ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨t.e.symm (f (s.e y)), (hFf y).symm⟩
  · simp [hFf, hGg]

/-- A piecewise-linear map is continuous. -/
theorem IsPLMap.continuous {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M → N}
    (h : s.IsPLMap t f) : Continuous f := by
  obtain ⟨F, hF, hFf⟩ := h
  -- Read `f` on the realizations; in coordinates it is the continuous map `F`.
  have hcoord : Continuous fun y : Realization s.K => ((t.e.symm (f (s.e y))).val : t.ι → ℝ) :=
    (hF.continuousOn.comp_continuous (continuous_realization_coe s.K)
      fun y => mem_range_self y).congr hFf
  -- Coordinates are a closed embedding of the realization of a finite complex.
  have hg : Continuous fun y : Realization s.K => t.e.symm (f (s.e y)) :=
    (t.K.isClosedEmbedding_realization_coe (Set.toFinite _)).continuous_iff.mpr hcoord
  exact t.e.symm.comp_continuous_iff.mp (s.e.comp_continuous_iff'.mp hg)

/-- **An injective piecewise-linear map has a piecewise-linear inverse on its image.** If `f` is
piecewise linear from `s` to `t` and injective, some map of coordinate spaces, piecewise linear on
the barycentric coordinates of the points of the image of `f`, sends the coordinates of `f x` to
those of `x`. In barycentric coordinates `f` is an injective PL map on the compact polyhedron of
`s.K`, and a left inverse of such a map is piecewise affine on its image. -/
theorem IsPLMap.exists_isPLOn_leftInverse {s : OrderedTriangulation M}
    {t : OrderedTriangulation N} {f : M → N} (hf : s.IsPLMap t f) (hinj : Function.Injective f) :
    ∃ G : (t.ι → ℝ) → (s.ι → ℝ),
      TauCeti.IsPLOn G (range fun x => ((t.e.symm (f x)).val : t.ι → ℝ)) ∧
        ∀ x, G (t.e.symm (f x)).val = ((s.e.symm x).val : s.ι → ℝ) := by
  -- The coordinate spaces are normed with the sup norm, which needs `Fintype` instances.
  have := Fintype.ofFinite s.ι
  have := Fintype.ofFinite t.ι
  obtain ⟨F, hF, hFf⟩ := hf
  obtain ⟨L, hLfin, hL⟩ := s.K.exists_space_eq_range_coe
  -- `F` is injective on the coordinate image of `s.K`, since barycentric coordinates are.
  have hFinj : InjOn F (range fun y : Realization s.K => (y.val : s.ι → ℝ)) := by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
    rw [hFf, hFf] at h
    obtain rfl : y = y' := by
      simpa using hinj (t.e.symm.injective (Subtype.ext (DFunLike.coe_injective h)))
    rfl
  -- `F` carries the coordinate image of `s.K` onto the coordinates of the image of `f`.
  have himage : F '' range (fun y : Realization s.K => (y.val : s.ι → ℝ)) =
      range fun x => ((t.e.symm (f x)).val : t.ι → ℝ) := by
    rw [← range_comp, ← s.e.surjective.range_comp]
    exact congrArg range (funext fun y => by simp [hFf])
  obtain ⟨G, hG⟩ : ∃ G, LeftInvOn G F (range fun y : Realization s.K => (y.val : s.ι → ℝ)) :=
    ⟨_, hFinj.leftInvOn_invFunOn⟩
  have hpa := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn hLfin
    (by rwa [hL]) (by rwa [hL])
  rw [hL, himage] at hpa
  refine ⟨G, hpa.isPLOn, fun x => ?_⟩
  have hx : ((t.e.symm (f x)).val : t.ι → ℝ) = F (s.e.symm x).val := by simp [hFf]
  rw [hx, hG (mem_range_self _)]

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
whole space, whose barycentric coordinates are the coordinate image of `t.K`. -/
theorem IsPLMap.symm {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M ≃ₜ N}
    (hf : s.IsPLMap t f) : t.IsPLMap s f.symm := by
  obtain ⟨G, hG, hGf⟩ := hf.exists_isPLOn_leftInverse f.injective
  have hrange : (range fun x => ((t.e.symm (f x)).val : t.ι → ℝ)) =
      range fun z : Realization t.K => (z.val : t.ι → ℝ) := by
    rw [← (t.e.trans f.symm).surjective.range_comp]
    exact congrArg range (funext fun z => by simp)
  refine ⟨G, hrange ▸ hG, fun z => ?_⟩
  have hz : (z.val : t.ι → ℝ) = (t.e.symm (f (f.symm (t.e z)))).val := by simp
  rw [hz, hGf]

/-- Transporting the source triangulation along `g` replaces the map by its composite with
`g`. -/
@[simp]
theorem isPLMap_map_left_iff {N' : Type u} [TopologicalSpace N'] {s : OrderedTriangulation M}
    {t : OrderedTriangulation P} (g : M ≃ₜ N') {f : N' → P} :
    (s.map g).IsPLMap t f ↔ s.IsPLMap t (f ∘ g) :=
  Iff.rfl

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

/-- A map is piecewise linear as soon as, near each point of the coordinate image of the source
realization, it is read in barycentric coordinates by a map that is piecewise linear there. -/
theorem isPLMap_of_locally {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M → N}
    (h : ∀ y : Realization s.K, ∃ V : Set (s.ι → ℝ), IsOpen V ∧ (y.val : s.ι → ℝ) ∈ V ∧
      ∃ F : (s.ι → ℝ) → (t.ι → ℝ),
        TauCeti.IsPLOn F ((range fun y : Realization s.K => (y.val : s.ι → ℝ)) ∩ V) ∧
          ∀ y' : Realization s.K, (y'.val : s.ι → ℝ) ∈ V →
            F y'.val = ((t.e.symm (f (s.e y'))).val : t.ι → ℝ)) :
    s.IsPLMap t f := by
  classical
  let G : (s.ι → ℝ) → (t.ι → ℝ) := fun z =>
    if hz : z ∈ range fun y : Realization s.K => (y.val : s.ι → ℝ) then
      ((t.e.symm (f (s.e hz.choose))).val : t.ι → ℝ) else 0
  have hG (y : Realization s.K) : G y.val = ((t.e.symm (f (s.e y))).val : t.ι → ℝ) := by
    have hz : (y.val : s.ι → ℝ) ∈ range fun y : Realization s.K => (y.val : s.ι → ℝ) :=
      mem_range_self y
    simp only [G, hz, ↓reduceDIte, injective_realization_coe _ hz.choose_spec]
  refine ⟨G, TauCeti.isPLOn_of_locally fun x hx => ?_, hG⟩
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨V, hV, hyV, F, hF, hFf⟩ := h y
  refine ⟨V, hV, hyV, hF.congr ?_⟩
  rintro _ ⟨⟨y', rfl⟩, hy'⟩
  rw [hG, hFf y' hy']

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

end PLHomeomorph

/-! ### Maps induced by maps of vertices -/

/-- A map that, read through the triangulations, pushes barycentric coordinates forward along a
map of vertices is piecewise linear: in coordinates it is a linear map. -/
theorem isPLMap_of_mapDomain {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (φ : s.ι → t.ι)
    (hf : ∀ y : Realization s.K, (t.e.symm (f (s.e y))).val = Finsupp.mapDomain φ y.val) :
    s.IsPLMap t f := by
  refine ⟨FunOnFinite.continuousLinearMap ℝ ℝ φ, ?_, fun y => ?_⟩
  · exact TauCeti.isPLOn_continuousAffineMap
      (FunOnFinite.continuousLinearMap ℝ ℝ φ).toContinuousAffineMap _
  · rw [hf, FunOnFinite.continuousLinearMap_coe]

/-- If a map, read through the triangulations, is the realization of a simplicial map `φ`, then
the barycentric coordinates of the image of a point are those of the point, pushed forward along
the map of vertices of `φ`. -/
theorem e_symm_val_of_realizationMap {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (φ : PreAbstractSimplicialComplex.SimplicialMap s.K.toPreAbstractSimplicialComplex
      t.K.toPreAbstractSimplicialComplex)
    (hf : ∀ y : Realization s.K, f (s.e y) = t.e (φ.realizationMap y)) (x : M) :
    (t.e.symm (f x)).val = Finsupp.mapDomain φ (s.e.symm x).val := by
  rw [← s.e.apply_symm_apply x, hf, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]

/-- A map that, read through the triangulations, is the realization of a simplicial map is
piecewise linear. -/
theorem isPLMap_of_realizationMap {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (φ : PreAbstractSimplicialComplex.SimplicialMap s.K.toPreAbstractSimplicialComplex
      t.K.toPreAbstractSimplicialComplex)
    (hf : ∀ y : Realization s.K, f (s.e y) = t.e (φ.realizationMap y)) : s.IsPLMap t f :=
  isPLMap_of_mapDomain φ fun y => by
    rw [e_symm_val_of_realizationMap φ hf, Homeomorph.symm_apply_apply]

namespace PLHomeomorph

/-- The piecewise-linear homeomorphism given by an equivalence `g` of vertices that maps the
triangulating complex of `s` onto that of `t`: read through the triangulations, it pushes
barycentric coordinates forward along `g`
(`OrderedTriangulation.PLHomeomorph.e_symm_ofVertexEquiv_apply_val`). -/
def ofVertexEquiv {s : OrderedTriangulation M} {t : OrderedTriangulation N} (g : s.ι ≃ t.ι)
    (hK : s.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex) : PLHomeomorph s t where
  toHomeomorph := s.e.symm.trans ((realizationEquivOfMapEq hK).trans t.e)
  isPLMap := isPLMap_of_mapDomain g fun y => by
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      realizationEquivOfMapEq_apply_val]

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

end PLHomeomorph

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

/-- A map into the triangulated circle is piecewise linear as soon as, near each point of the
coordinate image of the source realization, it lifts to `ℝ` through a map of the barycentric
coordinates that is piecewise linear there. -/
theorem isPLMap_addCircle_of_locally {s : OrderedTriangulation M} {f : M → AddCircle (1 : ℝ)}
    (h : ∀ y : Realization s.K, ∃ V : Set (s.ι → ℝ), IsOpen V ∧ (y.val : s.ι → ℝ) ∈ V ∧
      ∃ F : (s.ι → ℝ) → ℝ,
        TauCeti.IsPLOn F ((range fun y : Realization s.K => (y.val : s.ι → ℝ)) ∩ V) ∧
          ∀ y' : Realization s.K, (y'.val : s.ι → ℝ) ∈ V → f (s.e y') = F y'.val) :
    s.IsPLMap addCircle f := by
  refine isPLMap_of_locally fun y => ?_
  obtain ⟨V, hV, hyV, F, hF, hFf⟩ := h y
  refine ⟨V, hV, hyV, addCircleCoord ∘ F,
    (isPLOn_addCircleCoord univ).comp hF fun _ _ => mem_univ _, fun y' hy' => ?_⟩
  rw [hFf y' hy', addCircle_e_symm_apply]
  exact (coe_addCircleHomeomorph_symm_coe _).symm

/-- Each translation of the triangulated circle is piecewise linear. -/
theorem isPLMap_addCircle_add_const (a : AddCircle (1 : ℝ)) :
    addCircle.IsPLMap addCircle (· + a) := by
  induction a using QuotientAddGroup.induction_on with | H a => ?_
  refine isPLMap_addCircle_of_locally fun y => ?_
  obtain ⟨j, hj⟩ := addCircle.K.exists_mem_openStarRealization y
  rw [mem_openStarRealization] at hj
  refine ⟨{z | 0 < z j}, isOpen_lt continuous_const (continuous_apply j), hj,
    fun z => addCircleLift j z + a, ?_, fun y' hy' => ?_⟩
  · exact (TauCeti.isPLOn_continuousAffineMap
      (addCircleLift j + ContinuousAffineMap.const ℝ (Fin 3 → ℝ) a) _).congr fun z _ => by simp
  · rw [addCircle_e_apply, addCircleHomeomorph_apply y' hy', AddCircle.coe_add]
    -- `QuotientAddGroup.induction_on` writes `a` through the quotient map of `ℝ ⧸ zmultiples 1`,
    -- which is the coercion to `AddCircle 1` by definition.
    rfl

end Circle

/-! ### Retriangulations -/

/-- The vertices of a geometric simplicial complex `L` in a coordinate space `ι → ℝ`, as a type of
their own: a point of `ι → ℝ` together with the fact that it is a vertex of `L`. The subtype
`L.vertices` of `ι → ℝ` has the pointwise order of functions; this type has no order of its own,
so that a retriangulation orders its vertices on it (`Retriangulation.linearOrder`) without a
second order on the same type. -/
@[ext]
structure Retriangulation.Vertex {ι : Type u} (L : Geometry.SimplicialComplex ℝ (ι → ℝ)) where
  /-- The vertex, as a point of the coordinate space. -/
  val : ι → ℝ
  /-- The point is a vertex of `L`. -/
  property : val ∈ L.vertices

namespace Retriangulation.Vertex

variable {ι : Type u} (L : Geometry.SimplicialComplex ℝ (ι → ℝ))

/-- The vertices of `L`, as a type of their own, are the elements of the subtype `L.vertices`. -/
def equivVertices : Vertex L ≃ L.vertices where
  toFun v := ⟨v.val, v.property⟩
  invFun v := ⟨v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivVertices_apply (v : Vertex L) : (equivVertices L v : ι → ℝ) = v.val :=
  (rfl)

@[simp]
theorem equivVertices_symm_apply_val (v : L.vertices) :
    ((equivVertices L).symm v).val = v :=
  (rfl)

variable {L} in
/-- A vertex of `L` is determined by its point of the coordinate space. -/
theorem val_injective : Function.Injective (Vertex.val : Vertex L → ι → ℝ) :=
  fun _ _ => Vertex.ext

/-- Followed by the inclusion of the subtype `L.vertices`, the relabelling `equivVertices` is the
point of the coordinate space of a vertex. -/
theorem equivVertices_toEmbedding_trans_subtype :
    (equivVertices L).toEmbedding.trans (Function.Embedding.subtype (· ∈ L.vertices)) =
      ⟨Vertex.val, val_injective⟩ :=
  Function.Embedding.ext fun v => by
    rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype,
      coe_equivVertices_apply, Function.Embedding.coeFn_mk]

instance [Finite L.vertices] : Finite (Vertex L) :=
  (equivVertices L).finite_iff.2 ‹_›

/-- The vertex scheme of `L` on `Vertex L`: Tau Ceti's `Geometry.SimplicialComplex.vertexScheme`,
on the subtype `L.vertices`, relabelled along `equivVertices`. Its faces are the finite sets of
vertices that span a simplex of `L` (`Retriangulation.Vertex.mem_vertexScheme_iff`). -/
def vertexScheme : AbstractSimplicialComplex (Vertex L) :=
  open Classical in
  L.vertexScheme.mapEquiv (equivVertices L).symm

open Classical in
/-- The vertex scheme on `Vertex L` is the image of Tau Ceti's vertex scheme of `L` under the
inverse of `equivVertices`. -/
theorem vertexScheme_def : vertexScheme L = L.vertexScheme.mapEquiv (equivVertices L).symm :=
  (rfl)

theorem vertexScheme_toPreAbstractSimplicialComplex [DecidableEq (Vertex L)] :
    (vertexScheme L).toPreAbstractSimplicialComplex =
      L.vertexScheme.toPreAbstractSimplicialComplex.map (equivVertices L).symm := by
  -- The definition relabels with classical decidable equality; any other instance gives the
  -- same family of faces.
  rw [vertexScheme_def]
  convert AbstractSimplicialComplex.toPreAbstractSimplicialComplex_mapEquiv _ _

variable {L} in
/-- A finite set of vertices of `L` is a face of the vertex scheme on `Vertex L` exactly when its
points span a simplex of `L`. -/
@[simp]
theorem mem_vertexScheme_iff {σ : Finset (Vertex L)} :
    σ ∈ vertexScheme L ↔ σ.map ⟨Vertex.val, val_injective⟩ ∈ L.faces := by
  classical
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    vertexScheme_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_map_equiv_symm_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    Geometry.SimplicialComplex.mem_vertexScheme_iff, Finset.map_map,
    equivVertices_toEmbedding_trans_subtype]

open Classical in
/-- The relabelling `equivVertices`, as a simplicial map from the vertex scheme on `Vertex L` to
Tau Ceti's vertex scheme of `L`. -/
def toVertexScheme : PreAbstractSimplicialComplex.SimplicialMap
    (vertexScheme L).toPreAbstractSimplicialComplex
    L.vertexScheme.toPreAbstractSimplicialComplex :=
  L.vertexScheme.ofMapEquiv (equivVertices L).symm

open Classical in
@[simp]
theorem coe_toVertexScheme : ⇑(toVertexScheme L) = equivVertices L :=
  (AbstractSimplicialComplex.coe_ofMapEquiv _ _).trans (congrArg _ (Equiv.symm_symm _))

open Classical in
/-- The homeomorphism between the realization of the vertex scheme on `Vertex L` and that of Tau
Ceti's vertex scheme of `L`, which relabels barycentric coordinates along `equivVertices`
(`Retriangulation.Vertex.realizationHomeomorph_apply_val`): the identification along
`Retriangulation.Vertex.vertexScheme_def`, then the inverse of
`AbstractSimplicialComplex.realizationMapEquiv` along the inverse relabelling. -/
noncomputable def realizationHomeomorph :
    Realization (vertexScheme L) ≃ₜ Realization L.vertexScheme :=
  (Homeomorph.cast (fun K => Realization K) (vertexScheme_def L)).trans
    (L.vertexScheme.realizationMapEquiv (equivVertices L).symm).symm

@[simp]
theorem realizationHomeomorph_apply_val (y : Realization (vertexScheme L)) :
    (realizationHomeomorph L y).val = Finsupp.mapDomain (equivVertices L) y.val := by
  simp [realizationHomeomorph]

open Classical in
/-- `realizationHomeomorph` is the realization of the simplicial map `toVertexScheme`. -/
theorem realizationHomeomorph_apply (y : Realization (vertexScheme L)) :
    realizationHomeomorph L y = (toVertexScheme L).realizationMap y :=
  Subtype.ext <| by
    rw [realizationHomeomorph_apply_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_toVertexScheme]

end Retriangulation.Vertex

/-- A **retriangulation** of an ordered triangulation `s` of `M`: a finite geometric simplicial
complex in the coordinate space `s.ι → ℝ` that subdivides the coordinate complex of `s`, with a
linear order on its vertices. It triangulates `M` (`Retriangulation.toOrderedTriangulation`), and
the identity of `M` is a piecewise-linear homeomorphism between this triangulation and `s`
(`Retriangulation.toPLHomeomorph`). -/
structure Retriangulation (s : OrderedTriangulation M) where
  /-- The subdividing complex, in the barycentric coordinates of `s`. -/
  complex : Geometry.SimplicialComplex ℝ (s.ι → ℝ)
  /-- The subdividing complex has finitely many simplices. -/
  finite_faces : complex.faces.Finite
  /-- The complex subdivides the coordinate complex of `s`. -/
  isSubdivision : complex.IsSubdivision s.K.coordComplex
  /-- The order of the vertices, on the vertices of `complex` as a type of their own. -/
  [linearOrder : LinearOrder (Retriangulation.Vertex complex)]

namespace Retriangulation

attribute [instance] linearOrder

variable {s : OrderedTriangulation M}

/-- The retriangulation given by a finite subdivision of the coordinate complex, with its
vertices ordered by a chosen well-order. -/
def ofIsSubdivision (L : Geometry.SimplicialComplex ℝ (s.ι → ℝ)) (hL : L.faces.Finite)
    (h : L.IsSubdivision s.K.coordComplex) : s.Retriangulation where
  complex := L
  finite_faces := hL
  isSubdivision := h
  linearOrder := IsWellOrder.linearOrder WellOrderingRel

@[simp]
theorem ofIsSubdivision_complex (L : Geometry.SimplicialComplex ℝ (s.ι → ℝ))
    (hL : L.faces.Finite) (h : L.IsSubdivision s.K.coordComplex) :
    (ofIsSubdivision L hL h).complex = L :=
  (rfl)

/-- The trivial retriangulation: the coordinate complex itself, with its vertices
`Pi.single v 1` ordered as the vertices `v` of `s` (`Retriangulation.defaultVerticesOrderIso`). -/
instance : Inhabited s.Retriangulation :=
  ⟨{ complex := s.K.coordComplex
     finite_faces := s.K.finite_faces_coordComplex
     isSubdivision := Geometry.SimplicialComplex.IsSubdivision.refl _
     linearOrder := LinearOrder.lift'
       ((Vertex.equivVertices _).trans s.K.coordComplexVerticesEquiv.symm)
       ((Vertex.equivVertices _).trans s.K.coordComplexVerticesEquiv.symm).injective }⟩

@[simp]
theorem default_complex : (default : s.Retriangulation).complex = s.K.coordComplex :=
  (rfl)

/-- A retriangulation has the underlying space of the coordinate complex. -/
theorem space_complex (r : s.Retriangulation) : r.complex.space = s.K.coordComplex.space :=
  r.isSubdivision.space_eq

/-- Each standard basis vector `Pi.single v 1`, a vertex of the coordinate complex, is a vertex of
a retriangulation, since a subdivision keeps the vertices of the complex it subdivides. -/
theorem single_mem_vertices (r : s.Retriangulation) (v : s.ι) :
    Pi.single v (1 : ℝ) ∈ r.complex.vertices :=
  r.isSubdivision.vertices_subset (by simp)

instance (r : s.Retriangulation) : Finite r.complex.vertices :=
  (Geometry.SimplicialComplex.finite_vertices r.finite_faces).to_subtype

/-- The homeomorphism from the realization of the vertex scheme of a retriangulation `r` of `s`
onto `M`: Tau Ceti's homeomorphism
`Geometry.SimplicialComplex.IsSubdivision.coordinateRealizationHomeomorph` onto the realization
of `s.K`, which keeps the coordinate vectors, followed by `s.e`. -/
def homeomorph (r : s.Retriangulation) : Realization r.complex.vertexScheme ≃ₜ M :=
  -- Tau Ceti states the subdivision hypothesis for the coordinate complex built with
  -- `Classical.decEq`; `congr!` identifies the two decidable-equality instances.
  (Geometry.SimplicialComplex.IsSubdivision.coordinateRealizationHomeomorph
    (K := s.K) (by
      convert r.isSubdivision using 1
      rw [AbstractSimplicialComplex.coordComplex_def]
      congr!)
    r.finite_faces).trans s.e

/-- In the barycentric coordinates of `s`, the homeomorphism of a retriangulation onto `M` is
the comparison map of the realization of its vertex scheme into the coordinate space. -/
theorem coe_e_symm_homeomorph_apply (r : s.Retriangulation)
    (y : Realization r.complex.vertexScheme) :
    ((s.e.symm (r.homeomorph y)).val : s.ι → ℝ) = r.complex.realizationToAmbient y := by
  simp [homeomorph]

/-- The ordered triangulation of `M` given by a retriangulation `r` of `s`: the vertex scheme of
`r.complex` on the vertices of `r` as a type of their own (`Retriangulation.Vertex`), which carry
only the order of `r`, with the homeomorphism `r.homeomorph` read through the relabelling
`Retriangulation.Vertex.realizationHomeomorph`. The body is exposed so that its vertex type and
complex are `Retriangulation.Vertex r.complex` and `Retriangulation.Vertex.vertexScheme r.complex`
by definition. -/
@[expose] def toOrderedTriangulation (r : s.Retriangulation) : OrderedTriangulation M where
  ι := Vertex r.complex
  K := Vertex.vertexScheme r.complex
  e := (Vertex.realizationHomeomorph r.complex).trans r.homeomorph

@[simp]
theorem toOrderedTriangulation_e (r : s.Retriangulation) :
    r.toOrderedTriangulation.e = (Vertex.realizationHomeomorph r.complex).trans r.homeomorph :=
  (rfl)

/-- Relabelled along `Retriangulation.Vertex.realizationHomeomorph`, the inverse of the
triangulation homeomorphism of `r.toOrderedTriangulation` is the inverse of `r.homeomorph`. -/
theorem realizationHomeomorph_toOrderedTriangulation_e_symm (r : s.Retriangulation) (x : M) :
    Vertex.realizationHomeomorph r.complex (r.toOrderedTriangulation.e.symm x) =
      r.homeomorph.symm x :=
  -- The realization of `r.toOrderedTriangulation.K` is that of `Vertex.vertexScheme r.complex` by
  -- definition, and the inverse of a composite of homeomorphisms is the composite of the inverses
  -- (`Homeomorph.symm_trans_apply`, which is `rfl`); `rw` cannot see through the first.
  (Vertex.realizationHomeomorph r.complex).apply_symm_apply (r.homeomorph.symm x)

/-- The vertices of the trivial retriangulation are ordered as the vertices of `s`: the order
isomorphism from `s.ι` sending `v` to the standard basis vector `Pi.single v 1`. -/
def defaultVerticesOrderIso : s.ι ≃o (default : s.Retriangulation).toOrderedTriangulation.ι where
  toEquiv := s.K.coordComplexVerticesEquiv.trans (Vertex.equivVertices _).symm
  map_rel_iff' {v w} := by
    -- The order of `default` is lifted along the inverse bijection (`LinearOrder.lift'`), which
    -- has no lemma stating its order: its comparisons unfold to those of the preimages.
    change s.K.coordComplexVerticesEquiv.symm (s.K.coordComplexVerticesEquiv v) ≤
      s.K.coordComplexVerticesEquiv.symm (s.K.coordComplexVerticesEquiv w) ↔ v ≤ w
    simp only [Equiv.symm_apply_apply]

@[simp]
theorem defaultVerticesOrderIso_apply_val (v : s.ι) :
    (defaultVerticesOrderIso v).val = Pi.single v 1 :=
  s.K.coe_coordComplexVerticesEquiv_apply v

/-- The inverse of `defaultVerticesOrderIso` sends the vertex `Pi.single v 1` of the trivial
retriangulation back to `v`. -/
@[simp]
theorem defaultVerticesOrderIso_symm_mk_single (v : s.ι)
    (hv : Pi.single v (1 : ℝ) ∈ (default : s.Retriangulation).complex.vertices) :
    defaultVerticesOrderIso.symm ⟨Pi.single v 1, hv⟩ = v :=
  defaultVerticesOrderIso.symm_apply_eq.mpr (Vertex.ext (defaultVerticesOrderIso_apply_val v).symm)

/-- In the order of the trivial retriangulation, the vertex `Pi.single v 1` is below
`Pi.single w 1` exactly when `v ≤ w`. -/
@[simp]
theorem default_mk_single_le_mk_single_iff {v w : s.ι}
    (hv : Pi.single v (1 : ℝ) ∈ (default : s.Retriangulation).complex.vertices)
    (hw : Pi.single w (1 : ℝ) ∈ (default : s.Retriangulation).complex.vertices) :
    (⟨_, hv⟩ : (default : s.Retriangulation).toOrderedTriangulation.ι) ≤ ⟨_, hw⟩ ↔ v ≤ w :=
  defaultVerticesOrderIso.symm.le_iff_le.symm.trans <| by
    rw [defaultVerticesOrderIso_symm_mk_single, defaultVerticesOrderIso_symm_mk_single]

/-- The barycentric coordinates of a point `x` of `M` in the trivial retriangulation are its
barycentric coordinates in `s`, moved along `defaultVerticesOrderIso`: the coefficient of the
vertex `Pi.single v 1` is that of `v`. -/
theorem coe_default_e_symm_apply (x : M) :
    ((default : s.Retriangulation).toOrderedTriangulation.e.symm x).val =
      Finsupp.mapDomain defaultVerticesOrderIso (s.e.symm x).val := by
  classical
  -- `defaultVerticesOrderIso` as a bijection onto `Vertex default.complex`.
  let e : s.ι ≃ Vertex (default : s.Retriangulation).complex := defaultVerticesOrderIso.toEquiv
  -- The complex and vertex type of `default.toOrderedTriangulation` are
  -- `Vertex.vertexScheme default.complex` and `Vertex default.complex` by definition; `change`
  -- states the goal on the latter, where the lemmas of `Vertex` apply.
  change ((Vertex.realizationHomeomorph _).symm ((default : s.Retriangulation).homeomorph.symm x) :
      Realization (Vertex.vertexScheme (default : s.Retriangulation).complex)).val =
    Finsupp.mapDomain e (s.e.symm x).val
  set y := (Vertex.realizationHomeomorph _).symm ((default : s.Retriangulation).homeomorph.symm x)
  have h := coe_e_symm_homeomorph_apply default (Vertex.realizationHomeomorph _ y)
  rw [Geometry.SimplicialComplex.realizationToAmbient_apply, Vertex.realizationHomeomorph_apply_val,
    Finsupp.linearCombination_mapDomain, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
    ← AbstractSimplicialComplex.linearExtension_single_apply,
    AbstractSimplicialComplex.linearExtension_apply] at h
  have hv : Subtype.val ∘ Vertex.equivVertices (default : s.Retriangulation).complex =
      (fun v : s.ι => (Pi.single v 1 : s.ι → ℝ)) ∘ e.symm :=
    funext fun v => (congrArg Vertex.val (e.apply_symm_apply v)).symm.trans
      (defaultVerticesOrderIso_apply_val (e.symm v))
  rw [hv, ← Finsupp.linearCombination_mapDomain] at h
  rw [Pi.linearIndependent_single_one s.ι ℝ h, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm,
    Finsupp.mapDomain_id]

/-- The identity of `M` is piecewise linear from a retriangulation of `s` to `s`: in barycentric
coordinates it is the linear map sending each vertex of the retriangulation to its position in
the coordinate space of `s`. -/
theorem isPLMap_id (r : s.Retriangulation) : r.toOrderedTriangulation.IsPLMap s id := by
  have := Fintype.ofFinite (Vertex r.complex)
  let F : (Vertex r.complex → ℝ) →L[ℝ] (s.ι → ℝ) :=
    (Fintype.linearCombination ℝ (Vertex.val : Vertex r.complex → s.ι → ℝ)).toContinuousLinearMap
  have key (y : Realization (Vertex.vertexScheme r.complex)) :
      F (y.val : Vertex r.complex → ℝ) =
        ((s.e.symm (r.homeomorph (Vertex.realizationHomeomorph r.complex y))).val :
          s.ι → ℝ) := by
    rw [coe_e_symm_homeomorph_apply, Geometry.SimplicialComplex.realizationToAmbient_apply,
      Vertex.realizationHomeomorph_apply_val, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [F, Fintype.linearCombination_apply]
  -- The vertex type and complex of `r.toOrderedTriangulation` are `Vertex r.complex` and
  -- `Vertex.vertexScheme r.complex` by definition, so `key` is the required identity.
  exact ⟨F, TauCeti.isPLOn_continuousAffineMap F.toContinuousAffineMap _, key⟩

/-- The identity of `M` is piecewise linear from `s` to a retriangulation of `s`. -/
theorem isPLMap_id_symm (r : s.Retriangulation) : s.IsPLMap r.toOrderedTriangulation id :=
  IsPLMap.symm (f := Homeomorph.refl M) r.isPLMap_id

/-- The identity of `M`, as a piecewise-linear homeomorphism from a retriangulation of `s` to
`s`. -/
def toPLHomeomorph (r : s.Retriangulation) : PLHomeomorph r.toOrderedTriangulation s where
  toHomeomorph := Homeomorph.refl M
  isPLMap := r.isPLMap_id

@[simp]
theorem coe_toPLHomeomorph (r : s.Retriangulation) : ⇑r.toPLHomeomorph = id :=
  (rfl)

@[simp]
theorem coe_toPLHomeomorph_symm (r : s.Retriangulation) : ⇑r.toPLHomeomorph.symm = id :=
  funext fun x => by simpa using r.toPLHomeomorph.symm_apply_apply x

/-- **Relative retriangulation.** Let `r` be a retriangulation of `s`, `A` a subcomplex of
`r.complex`, and `L` a finite subdivision of `A`. Then some retriangulation `r'` of `s`
subdivides `r.complex` and agrees with `L` on the underlying space of `A`: its simplices lying in
`|A|` are exactly those of `L`. -/
theorem exists_isSubdivision_restrict_eq (r : s.Retriangulation)
    {A L : Geometry.SimplicialComplex ℝ (s.ι → ℝ)} (hA : A ≤ r.complex) (hLA : L.IsSubdivision A)
    (hL : L.faces.Finite) :
    ∃ r' : s.Retriangulation, r'.complex.IsSubdivision r.complex ∧
      r'.complex.restrict A.space = L := by
  have := Fintype.ofFinite s.ι
  obtain ⟨N, hN, hNA, hNf⟩ := hLA.exists_finite_extension hA r.finite_faces hL
  exact ⟨ofIsSubdivision N hNf (hN.trans r.isSubdivision), hN, hNA⟩

open Geometry.SimplicialComplex in
/-- **Relative retriangulation along finitely many subcomplexes.** Let `r` be a retriangulation
of `s`, `A i` finitely many subcomplexes of `r.complex`, and `L i` finite subdivisions of them
that agree where they overlap: the simplices of `L i` whose closed simplices lie in `|A j|` are
simplices of `L j`. Then some retriangulation `r'` of `s` subdivides `r.complex`, and for each
`j` its simplices whose closed simplices lie in `|A j|` are those of `L j`.

The overlap condition and the conclusion are read on closed simplices
(`Geometry.SimplicialComplex.restrictConvexHull`), not on vertices: `|A j|` need not be convex,
and a simplex of `L i` with its vertices in `|A j|` need not lie in `|A j|`. -/
theorem exists_isSubdivision_forall_restrictConvexHull_eq (r : s.Retriangulation) {J : Type*}
    [Finite J] {A L : J → Geometry.SimplicialComplex ℝ (s.ι → ℝ)} (hA : ∀ j, A j ≤ r.complex)
    (hLA : ∀ j, (L j).IsSubdivision (A j)) (hL : ∀ j, (L j).faces.Finite)
    (hLL : ∀ i j, (L i).restrictConvexHull (A j).space ≤ L j) :
    ∃ r' : s.Retriangulation, r'.complex.IsSubdivision r.complex ∧
      ∀ j, r'.complex.restrictConvexHull (A j).space = L j := by
  -- Glue the subcomplexes, and glue their subdivisions, which meet properly by `hLL`.
  have hAA : ∀ i j, ∀ ⦃s t⦄, s ∈ (A i).faces → t ∈ (A j).faces → _ :=
    fun i j _ _ hs ht => r.complex.inter_subset_convexHull (hA i hs) (hA j ht)
  have hLL' : ∀ i j, ∀ ⦃s t⦄, s ∈ (L i).faces → t ∈ (L j).faces → _ := fun i j _ _ =>
    inter_convexHull_subset_convexHull_of_space_inter_subset
      ((hLA i).space_inter_subset_space_inf (hLA j) (hA i) (hA j) (hLL i j))
  obtain ⟨r', hr', hr'A⟩ := r.exists_isSubdivision_restrict_eq ((glue_le_iff hAA).2 hA)
    (isSubdivision_glue hAA hLL' hLA) (finite_faces_glue hLL' hL)
  refine ⟨r', hr', fun j => ?_⟩
  have := Fintype.ofFinite s.ι
  rw [← (hLA j).space_eq]
  exact restrictConvexHull_space_of_le ((le_glue hLL' j).trans (hr'A ▸ restrict_le))

/-- **Common refinement.** Two retriangulations of `s` have a common subdivision which is again
a retriangulation of `s`. -/
theorem exists_isSubdivision_isSubdivision (r₁ r₂ : s.Retriangulation) :
    ∃ r : s.Retriangulation, r.complex.IsSubdivision r₁.complex ∧
      r.complex.IsSubdivision r₂.complex := by
  obtain ⟨N, hN₁, hN₂, hNf⟩ := Geometry.SimplicialComplex.exists_finite_isSubdivision_isSubdivision
    r₁.finite_faces r₂.finite_faces (r₁.space_complex.trans r₂.space_complex.symm)
  exact ⟨ofIsSubdivision N hNf (hN₁.trans r₁.isSubdivision), hN₁, hN₂⟩

end Retriangulation

end OrderedTriangulation

end SymplecticGeometry

end
