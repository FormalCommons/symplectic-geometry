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
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph
public import SymplecticGeometry.Order.Prod.Lex.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.LinearAlgebra.Finsupp.Pi
import SymplecticGeometry.Topology.Algebra.Monoid.FunOnFinite
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Glue
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.Topology.PL.Simplicial
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision.Finite

/-!
# Ordered triangulations, piecewise-linear maps, products, the circle and retriangulations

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

The product of ordered triangulations of `M` and `N` triangulates `M × N` by Tau Ceti's ordered
(staircase) product `AbstractSimplicialComplex.orderedProd` of the two complexes, whose faces are
the coordinatewise chains of pairs. Its vertex type `ι × κ` carries only the coordinatewise
partial order, so the vertices are relabelled through `toLex`
(`AbstractSimplicialComplex.orderedProdLex`, in
`SymplecticGeometry/AlgebraicTopology/SimplicialComplex/Product.lean`), and the realization is
identified with the product of the realizations by
`AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph`, under which barycentric
coordinates go to their two marginals. A map that, in barycentric coordinates, pushes the weights
forward along a map of vertices is linear there, hence piecewise linear
(`OrderedTriangulation.isPLMap_of_mapDomain`): this gives the projections, and the symmetry and
the associator of products. These are realized by the simplicial isomorphisms
`AbstractSimplicialComplex.orderedProdLexComm` and `AbstractSimplicialComplex.orderedProdLexAssoc`,
which keep the order of the vertices of each simplex.

The circle `AddCircle 1` is triangulated by the boundary of the standard `2`-simplex
(`OrderedTriangulation.addCircle`), through the homeomorphism `addCircleHomeomorph` that maps
the arc `[k/3, (k+1)/3]` affinely onto the edge from the vertex `k mod 3` to the next one. Near
a vertex `j`, the point of the circle is then an affine function `addCircleLift j` of the
barycentric coordinates, and the coordinates of the point `θ` are a piecewise-linear function
`addCircleCoord` of `θ ∈ ℝ`. So a map into the circle that lifts, locally in barycentric
coordinates, to a piecewise-linear map into `ℝ` is piecewise linear
(`OrderedTriangulation.isPLMap_addCircle_of_locally`); this gives the translations and the
subtraction of the circle. Piecewise linearity is local in this sense for every target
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
* `OrderedTriangulation.simplex n`: Mathlib's standard `n`-simplex, triangulated by the full
  complex on `Fin (n + 1)`.
* `OrderedTriangulation.IsPLMap`: piecewise-linear maps between triangulated spaces.
* `OrderedTriangulation.PLHomeomorph`: piecewise-linear homeomorphisms, with `refl`, `symm` and
  `trans`.
* `OrderedTriangulation.prod`: the product of two ordered triangulations.
* `OrderedTriangulation.prodComm`, `OrderedTriangulation.prodAssoc`: the symmetry and the
  associator of products, as piecewise-linear homeomorphisms.
* `OrderedTriangulation.addCircle`: the circle `AddCircle 1`, triangulated by the boundary of
  the standard `2`-simplex.
* `OrderedTriangulation.Retriangulation`: retriangulations, with
  `Retriangulation.toOrderedTriangulation` and `Retriangulation.toPLHomeomorph`.

## Main results

* `OrderedTriangulation.compactSpace`, `OrderedTriangulation.t2Space`,
  `OrderedTriangulation.isTriangulable`: a space with an ordered triangulation is compact,
  Hausdorff and triangulable.
* `OrderedTriangulation.isPLMap_id`, `OrderedTriangulation.IsPLMap.comp`,
  `OrderedTriangulation.IsPLMap.continuous`, `OrderedTriangulation.IsPLMap.symm`.
* `OrderedTriangulation.isPLMap_map_left_iff`, `OrderedTriangulation.isPLMap_map_right_iff`,
  `OrderedTriangulation.isPLMap_map`: piecewise linearity after transport.
* `OrderedTriangulation.isPLMap_fst`, `OrderedTriangulation.isPLMap_snd`: the projections of a
  product are piecewise linear.
* `OrderedTriangulation.isPLMap_of_locally`: piecewise linearity is a local condition in
  barycentric coordinates.
* `OrderedTriangulation.isPLMap_addCircle_add_const`, `OrderedTriangulation.isPLMap_addCircle_sub`:
  the translations of the circle, and its subtraction for the product triangulation, are
  piecewise linear.
* `OrderedTriangulation.Retriangulation.exists_isSubdivision_restrict_eq`: a retriangulation
  subdividing a given one and extending a given finite subdivision of a subcomplex.
* `OrderedTriangulation.Retriangulation.exists_isSubdivision_forall_restrict_eq`: the same for
  finite subdivisions of finitely many subcomplexes that agree where they overlap.
* `OrderedTriangulation.Retriangulation.exists_isSubdivision_isSubdivision`: two
  retriangulations have a common refinement.

## Implementation notes

Most of this file adapts Tau Ceti's `TauCeti/Topology/PL/Structure.lean`, with a vertex order
added and the combinatorial manifold condition left out. The following follow, in statement and
proof, the declarations of the same name in the namespace `TauCeti.PLStructure`:

* the structure `OrderedTriangulation` itself, from `TauCeti.PLStructure`;
* `ofRealization`, `ofRealization_e`, `map`, `map_e`, `map_refl` and `map_map`;
* `compactSpace` and `t2Space`;
* `IsPLMap`, from `TauCeti.PLStructure.IsPLMap`, and `isPLMap_iff`;
* `OrderedTriangulation.isPLMap_id`, `IsPLMap.comp`, `IsPLMap.continuous` and `IsPLMap.symm`;
* `isPLMap_map_left_iff`, `isPLMap_map_right_iff` and `isPLMap_map`.

The standard simplex `simplex`, `isTriangulable` and `PLHomeomorph` with its API are not taken
from Tau Ceti, nor are the products, the circle and `isPLMap_of_locally`.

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
definition. -/
@[expose] def ofRealization {ι : Type u} [LinearOrder ι] [Finite ι]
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
so that the transported triangulation has the same complex by definition. -/
@[expose] def map (s : OrderedTriangulation M) (f : M ≃ₜ N) : OrderedTriangulation N where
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

/-- Mathlib's standard `n`-simplex of nonnegative weights on `Fin (n + 1)` summing to one,
triangulated by the full complex on `Fin (n + 1)` with its natural order. -/
@[expose] def simplex (n : ℕ) : OrderedTriangulation (Convexity.StdSimplex ℝ (Fin (n + 1))) :=
  (ofRealization (⊤ : AbstractSimplicialComplex (Fin (n + 1)))).map
    realizationTopHomeomorphStdSimplex

/-- `OrderedTriangulation.simplex` is the realization of the full complex on `Fin (n + 1)`,
transported to the standard simplex. -/
theorem simplex_eq_map (n : ℕ) :
    simplex n = (ofRealization (⊤ : AbstractSimplicialComplex (Fin (n + 1)))).map
      realizationTopHomeomorphStdSimplex :=
  (rfl)

/-- The vertex type of `OrderedTriangulation.simplex n` is `Fin (n + 1)`. As a `dsimp` lemma, it
lets `simp` match statements over the vertex type of `simplex n` with statements over
`Fin (n + 1)`. -/
@[simp]
theorem simplex_ι (n : ℕ) : (simplex n).ι = Fin (n + 1) :=
  -- A bare `rfl`, not `(rfl)`: only then is this a `dsimp` lemma.
  rfl

/-- The barycentric coordinates of a point of the standard simplex, for the triangulation
`simplex n`, are its weights. -/
@[simp]
theorem coe_simplex_e_symm_apply (n : ℕ) (x : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (((simplex n).e.symm x).val : Fin (n + 1) →₀ ℝ) = x.weights := by
  ext i
  -- `simplex_eq_map` cannot be rewritten here, since the vertex type of `simplex n` occurs in
  -- the type of the statement. The triangulation homeomorphism of `simplex n` is, by its
  -- exposed definition, `realizationTopHomeomorphStdSimplex` composed with an identity.
  exact realizationTopHomeomorphStdSimplex_symm_apply_val x i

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

/-- **The inverse of a piecewise-linear homeomorphism is piecewise linear.** In barycentric
coordinates a piecewise-linear homeomorphism is an injective PL map of the compact polyhedron of
`s.K` onto that of `t.K`, and an inverse of such a map is piecewise affine on its image. -/
theorem IsPLMap.symm {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M ≃ₜ N}
    (hf : s.IsPLMap t f) : t.IsPLMap s f.symm := by
  -- The coordinate spaces are normed with the sup norm, which needs `Fintype` instances.
  have := Fintype.ofFinite s.ι
  have := Fintype.ofFinite t.ι
  obtain ⟨F, hF, hFf⟩ := hf
  obtain ⟨L, hLfin, hL⟩ := s.K.exists_space_eq_range_coe
  -- `F` is injective on the coordinate image of `s.K`, since barycentric coordinates are.
  have hinj : InjOn F (range fun y : Realization s.K => (y.val : s.ι → ℝ)) := by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
    rw [hFf, hFf] at h
    obtain rfl : y = y' := by simpa using Subtype.ext (DFunLike.coe_injective h)
    rfl
  -- `F` carries the coordinate image of `s.K` onto that of `t.K`.
  have himage : F '' range (fun y : Realization s.K => (y.val : s.ι → ℝ)) =
      range fun z : Realization t.K => (z.val : t.ι → ℝ) := by
    rw [← range_comp, ← (s.e.trans (f.trans t.e.symm)).surjective.range_comp]
    exact congrArg range (funext fun y => by simp [hFf])
  obtain ⟨G, hG⟩ : ∃ G, LeftInvOn G F (range fun y : Realization s.K => (y.val : s.ι → ℝ)) :=
    ⟨_, hinj.leftInvOn_invFunOn⟩
  have hpa := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn hLfin
    (by rwa [hL]) (by rwa [hL])
  rw [hL, himage] at hpa
  refine ⟨G, hpa.isPLOn, fun z => ?_⟩
  have hz : (z.val : t.ι → ℝ) = F (s.e.symm (f.symm (t.e z))).val := by simp [hFf]
  rw [hz, hG (mem_range_self _)]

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

/-! ### Products -/

section Product

variable {M' : Type u} {N' : Type v} [TopologicalSpace M'] [TopologicalSpace N']

/-- A map that, read through the triangulations, pushes barycentric coordinates forward along a
map of vertices is piecewise linear: in coordinates it is a linear map. -/
theorem isPLMap_of_mapDomain {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (φ : s.ι → t.ι)
    (hf : ∀ y : Realization s.K, (t.e.symm (f (s.e y))).val = Finsupp.mapDomain φ y.val) :
    s.IsPLMap t f := by
  refine ⟨FunOnFinite.continuousLinearMap ℝ ℝ φ, ?_, fun y => ?_⟩
  · exact TauCeti.isPLOn_continuousAffineMap
      (FunOnFinite.continuousLinearMap ℝ ℝ φ).toContinuousAffineMap _
  · rw [hf, FunOnFinite.coe_continuousLinearMap, FunOnFinite.linearMap_coe]

/-- A map that, read through the triangulations, is the realization of a simplicial map is
piecewise linear. -/
theorem isPLMap_of_realizationMap {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (φ : PreAbstractSimplicialComplex.SimplicialMap s.K.toPreAbstractSimplicialComplex
      t.K.toPreAbstractSimplicialComplex)
    (hf : ∀ y : Realization s.K, f (s.e y) = t.e (φ.realizationMap y)) : s.IsPLMap t f :=
  isPLMap_of_mapDomain φ fun y => by
    rw [hf, Homeomorph.symm_apply_apply,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]

/-- The product of ordered triangulations of `M` and `N`: the ordered product of the complexes,
on the lexicographically ordered vertex type `s.ι ×ₗ t.ι`, triangulating `M × N` through Tau
Ceti's `AbstractSimplicialComplex.orderedProdRealizationHomeomorph` and the product of the two
triangulation homeomorphisms. The body is exposed so that the vertex type and the complex of
the product are these by definition. -/
@[expose] protected def prod (s : OrderedTriangulation M') (t : OrderedTriangulation N') :
    OrderedTriangulation (M' × N') where
  ι := s.ι ×ₗ t.ι
  K := s.K.orderedProdLex t.K
  e := (s.K.orderedProdLexRealizationHomeomorph t.K
    (PreAbstractSimplicialComplex.finite_faces _)).trans (s.e.prodCongr t.e)

variable (s : OrderedTriangulation M') (t : OrderedTriangulation N')

theorem prod_K : (s.prod t).K = s.K.orderedProdLex t.K :=
  (rfl)

theorem prod_e : (s.prod t).e = (s.K.orderedProdLexRealizationHomeomorph t.K
    (PreAbstractSimplicialComplex.finite_faces _)).trans (s.e.prodCongr t.e) :=
  (rfl)

theorem prod_e_apply (y : Realization (s.prod t).K) :
    (s.prod t).e y = (s.e (s.K.orderedProdLexRealizationHomeomorph t.K
      (PreAbstractSimplicialComplex.finite_faces _) y).1,
      t.e (s.K.orderedProdLexRealizationHomeomorph t.K
        (PreAbstractSimplicialComplex.finite_faces _) y).2) :=
  (rfl)

/-- The first coordinate of a point of the product, read in the triangulation of `M'`, has the
first marginal of the barycentric coordinates of the point. -/
theorem symm_prod_e_fst_val (y : Realization (s.prod t).K) :
    (s.e.symm ((s.prod t).e y).1).val = Finsupp.mapDomain (fun p => (ofLex p).1) y.val := by
  rw [prod_e_apply, Homeomorph.symm_apply_apply]
  exact orderedProdLexRealizationHomeomorph_fst_val _ _ _ y

/-- The second coordinate of a point of the product, read in the triangulation of `N'`, has
the second marginal of the barycentric coordinates of the point. -/
theorem symm_prod_e_snd_val (y : Realization (s.prod t).K) :
    (t.e.symm ((s.prod t).e y).2).val = Finsupp.mapDomain (fun p => (ofLex p).2) y.val := by
  rw [prod_e_apply, Homeomorph.symm_apply_apply]
  exact orderedProdLexRealizationHomeomorph_snd_val _ _ _ y

/-- A point `p` of `M' × N'` has its barycentric coordinates for the product triangulation
`s.prod t` supported on a face of the staircase product of `A` and `B` exactly when the
barycentric coordinates of `p.1` for `s` are supported on a face of `A` and those of `p.2` for `t`
on a face of `B`. -/
theorem support_symm_prod_e_mem_orderedProdLex_iff (p : M' × N')
    {A : PreAbstractSimplicialComplex s.ι} {B : PreAbstractSimplicialComplex t.ι} :
    ((s.prod t).e.symm p).val.support ∈ A.orderedProdLex B ↔
      (s.e.symm p.1).val.support ∈ A ∧ (t.e.symm p.2).val.support ∈ B := by
  set y := (s.prod t).e.symm p
  have hy : y.val.support ∈
      s.K.toPreAbstractSimplicialComplex.orderedProdLex t.K.toPreAbstractSimplicialComplex := by
    rw [← AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex]
    exact AbstractSimplicialComplex.support_mem _ y
  have hnn := AbstractSimplicialComplex.Realization.nonneg _ y
  have hp : (s.prod t).e y = p := Homeomorph.apply_symm_apply _ p
  have h1 : (s.e.symm p.1).val.support = (y.val.support.image ofLex).image Prod.fst := by
    rw [← hp, symm_prod_e_fst_val s t y]
    exact (Finsupp.support_mapDomain_of_nonneg hnn _).trans Finset.image_image.symm
  have h2 : (t.e.symm p.2).val.support = (y.val.support.image ofLex).image Prod.snd := by
    rw [← hp, symm_prod_e_snd_val s t y]
    exact (Finsupp.support_mapDomain_of_nonneg hnn _).trans Finset.image_image.symm
  exact (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hy).trans
    (by rw [h1, h2]; exact Iff.rfl)

/-- The first projection of a product of ordered triangulations is piecewise linear. -/
theorem isPLMap_fst : (s.prod t).IsPLMap s Prod.fst :=
  isPLMap_of_mapDomain _ (symm_prod_e_fst_val s t)

/-- The second projection of a product of ordered triangulations is piecewise linear. -/
theorem isPLMap_snd : (s.prod t).IsPLMap t Prod.snd :=
  isPLMap_of_mapDomain _ (symm_prod_e_snd_val s t)

end Product

/-! ### The symmetry and the associator of products -/

section ProductIso

variable {M' : Type u} {N' : Type v} {P' : Type w} [TopologicalSpace M'] [TopologicalSpace N']
  [TopologicalSpace P'] (s : OrderedTriangulation M') (t : OrderedTriangulation N')
  (r : OrderedTriangulation P')

/-- The symmetry `M' × N' ≃ₜ N' × M'` as a piecewise-linear homeomorphism of products of ordered
triangulations. In barycentric coordinates it is the realization of the simplicial involution
`AbstractSimplicialComplex.orderedProdLexComm`, which keeps the order of the vertices of each
simplex (`AbstractSimplicialComplex.monotoneOn_orderedProdLexComm`). -/
def prodComm : PLHomeomorph (s.prod t) (t.prod s) where
  toHomeomorph := Homeomorph.prodComm M' N'
  isPLMap := isPLMap_of_realizationMap (orderedProdLexComm s.K t.K) fun y => by
    have h := orderedProdLexRealizationHomeomorph_realizationMap_comm s.K t.K
      (PreAbstractSimplicialComplex.finite_faces _) (PreAbstractSimplicialComplex.finite_faces _) y
    rw [prod_e_apply, prod_e_apply, Homeomorph.coe_prodComm, Prod.swap_prod_mk]
    -- The complexes of the realization map are `(s.prod t).K` and `(t.prod s).K`, which are the
    -- ordered products of `h` only after unfolding `OrderedTriangulation.prod`, so `h` cannot be
    -- rewritten with and is applied through `congrArg`.
    exact (congrArg (fun p : Realization t.K × Realization s.K => (t.e p.1, s.e p.2)) h).symm

@[simp]
theorem prodComm_toHomeomorph :
    (prodComm s t).toHomeomorph = Homeomorph.prodComm M' N' :=
  (rfl)

@[simp]
theorem coe_prodComm : ⇑(prodComm s t) = Prod.swap :=
  (rfl)

/-- The inverse of the symmetry `prodComm s t` is the symmetry `prodComm t s`. -/
@[simp]
theorem prodComm_symm : (prodComm s t).symm = prodComm t s :=
  PLHomeomorph.toHomeomorph_injective (by simp)

/-- The associator `(M' × N') × P' ≃ₜ M' × (N' × P')` as a piecewise-linear homeomorphism of
products of ordered triangulations. In barycentric coordinates it is the realization of the
simplicial isomorphism `AbstractSimplicialComplex.orderedProdLexAssoc`, whose vertex map is the
order isomorphism `Prod.Lex.prodLexAssoc` and whose inverse is
`AbstractSimplicialComplex.orderedProdLexAssocSymm`. -/
def prodAssoc : PLHomeomorph ((s.prod t).prod r) (s.prod (t.prod r)) where
  toHomeomorph := Homeomorph.prodAssoc M' N' P'
  isPLMap := isPLMap_of_realizationMap (orderedProdLexAssoc s.K t.K r.K) fun y => by
    have h := orderedProdLexRealizationHomeomorph_realizationMap_assoc s.K t.K r.K
      (PreAbstractSimplicialComplex.finite_faces _) (PreAbstractSimplicialComplex.finite_faces _)
      (PreAbstractSimplicialComplex.finite_faces _) (PreAbstractSimplicialComplex.finite_faces _) y
    rw [prod_e_apply, prod_e_apply, prod_e_apply, prod_e_apply, ← Homeomorph.coe_toEquiv,
      Homeomorph.prodAssoc_toEquiv, Equiv.prodAssoc_apply]
    -- The complexes of the realization map are `(s.prod t).K` and so on, which are the ordered
    -- products of `h` only after unfolding `OrderedTriangulation.prod`, so `h` cannot be
    -- rewritten with and is applied through `congrArg`.
    exact (congrArg (fun p : Realization s.K × Realization t.K × Realization r.K =>
      (s.e p.1, t.e p.2.1, r.e p.2.2)) h).symm

@[simp]
theorem prodAssoc_toHomeomorph :
    (prodAssoc s t r).toHomeomorph = Homeomorph.prodAssoc M' N' P' :=
  (rfl)

@[simp]
theorem coe_prodAssoc : ⇑(prodAssoc s t r) = Equiv.prodAssoc M' N' P' :=
  (rfl)

@[simp]
theorem coe_prodAssoc_symm :
    ⇑(prodAssoc s t r).symm = (Equiv.prodAssoc M' N' P').symm :=
  (rfl)

end ProductIso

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
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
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

/-- Subtraction on the triangulated circle is piecewise linear for the product triangulation. -/
theorem isPLMap_addCircle_sub :
    (addCircle.prod addCircle).IsPLMap addCircle fun p => p.1 - p.2 := by
  -- The two marginals of barycentric coordinates on the product, as linear maps.
  set A₁ := FunOnFinite.continuousLinearMap ℝ ℝ fun p : Fin 3 ×ₗ Fin 3 => (ofLex p).1
  set A₂ := FunOnFinite.continuousLinearMap ℝ ℝ fun p : Fin 3 ×ₗ Fin 3 => (ofLex p).2
  -- The coordinates of the two factors of a point of the product.
  have h₁ (y : Realization (addCircle.prod addCircle).K) :
      ((addCircle.e.symm ((addCircle.prod addCircle).e y).1).val : Fin 3 → ℝ) = A₁ y.val := by
    simp only [A₁, FunOnFinite.coe_continuousLinearMap]
    exact (congrArg DFunLike.coe (symm_prod_e_fst_val addCircle addCircle y)).trans
      (FunOnFinite.linearMap_coe _ _ y.val).symm
  have h₂ (y : Realization (addCircle.prod addCircle).K) :
      ((addCircle.e.symm ((addCircle.prod addCircle).e y).2).val : Fin 3 → ℝ) = A₂ y.val := by
    simp only [A₂, FunOnFinite.coe_continuousLinearMap]
    exact (congrArg DFunLike.coe (symm_prod_e_snd_val addCircle addCircle y)).trans
      (FunOnFinite.linearMap_coe _ _ y.val).symm
  -- Each factor is read through an affine lift where the corresponding coordinate is positive.
  have hfac (x : AddCircle (1 : ℝ)) {i : Fin 3}
      (hi : 0 < ((addCircle.e.symm x).val : Fin 3 → ℝ) i) :
      x = (addCircleLift i (addCircle.e.symm x).val : ℝ) := by
    conv_lhs => rw [← addCircle.e.apply_symm_apply x]
    exact addCircleHomeomorph_apply _ hi
  refine isPLMap_addCircle_of_locally fun y => ?_
  obtain ⟨i, hi⟩ := addCircle.K.exists_mem_openStarRealization
    (addCircle.e.symm ((addCircle.prod addCircle).e y).1)
  obtain ⟨j, hj⟩ := addCircle.K.exists_mem_openStarRealization
    (addCircle.e.symm ((addCircle.prod addCircle).e y).2)
  rw [mem_openStarRealization] at hi hj
  refine ⟨{z | 0 < A₁ z i} ∩ {z | 0 < A₂ z j},
    (isOpen_lt continuous_const ((continuous_apply i).comp A₁.continuous)).inter
      (isOpen_lt continuous_const ((continuous_apply j).comp A₂.continuous)),
    ⟨hi.trans_eq (congrFun (h₁ y) i), hj.trans_eq (congrFun (h₂ y) j)⟩,
    fun z => addCircleLift i (A₁ z) - addCircleLift j (A₂ z), ?_, fun y' hy' => ?_⟩
  · exact (TauCeti.isPLOn_continuousAffineMap
      ((addCircleLift i).comp A₁.toContinuousAffineMap -
        (addCircleLift j).comp A₂.toContinuousAffineMap) _).congr fun z _ => by simp
  · have hy₁ := lt_of_lt_of_eq (show 0 < A₁ y'.val i from hy'.1) (congrFun (h₁ y') i).symm
    have hy₂ := lt_of_lt_of_eq (show 0 < A₂ y'.val j from hy'.2) (congrFun (h₂ y') j).symm
    calc _ = ((addCircleLift i (addCircle.e.symm ((addCircle.prod addCircle).e y').1).val : ℝ) :
          AddCircle (1 : ℝ)) -
          (addCircleLift j (addCircle.e.symm ((addCircle.prod addCircle).e y').2).val : ℝ) := by
          rw [← hfac _ hy₁, ← hfac _ hy₂]
      _ = _ := by
          rw [h₁, h₂, ← AddCircle.coe_sub]

end Circle

/-! ### The coordinate complex -/

/-- The homeomorphism from the underlying space of the coordinate complex onto `M`: a coordinate
vector is read as a point of the realization of `s.K`, which `s.e` carries to `M`. -/
def coordComplexHomeomorph (s : OrderedTriangulation M) : s.K.coordComplex.space ≃ₜ M :=
  (Homeomorph.setCongr s.K.space_coordComplex).trans
    ((s.K.realizationHomeomorphRange s.K.toPreAbstractSimplicialComplex.finite_faces).symm.trans
      s.e)

/-- The inverse of `coordComplexHomeomorph` sends a point of `M` to the barycentric coordinates
of its preimage under `s.e`. -/
@[simp]
theorem coe_coordComplexHomeomorph_symm_apply (s : OrderedTriangulation M) (x : M) :
    (s.coordComplexHomeomorph.symm x : s.ι → ℝ) = ((s.e.symm x).val : s.ι → ℝ) := by
  simp [coordComplexHomeomorph, Homeomorph.setCongr]

/-! ### Retriangulations -/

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
  /-- The order of the vertices. -/
  [linearOrder : LinearOrder complex.vertices]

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

/-- The trivial retriangulation: the coordinate complex itself. -/
instance : Inhabited s.Retriangulation :=
  ⟨ofIsSubdivision s.K.coordComplex s.K.finite_faces_coordComplex
    (Geometry.SimplicialComplex.IsSubdivision.refl _)⟩

@[simp]
theorem default_complex : (default : s.Retriangulation).complex = s.K.coordComplex :=
  (rfl)

/-- A retriangulation has the underlying space of the coordinate complex. -/
theorem space_complex (r : s.Retriangulation) : r.complex.space = s.K.coordComplex.space :=
  r.isSubdivision.space_eq

instance (r : s.Retriangulation) : Finite r.complex.vertices :=
  (Geometry.SimplicialComplex.finite_vertices r.finite_faces).to_subtype

/-- The simplices of a retriangulation form a locally finite family in its underlying space. -/
private theorem locallyFinite_preimage_convexHull (r : s.Retriangulation) :
    LocallyFinite fun t : r.complex.faces =>
      ((↑) : r.complex.space → s.ι → ℝ) ⁻¹' convexHull ℝ (t : Set (s.ι → ℝ)) :=
  have := r.finite_faces.to_subtype
  locallyFinite_of_finite _

/-- The homeomorphism from the realization of the vertex scheme of a retriangulation `r` of `s`
onto `M`: the realization is carried onto the underlying space of `r.complex`, which is that of
the coordinate complex of `s`, and from there onto `M` by `s.coordComplexHomeomorph`. -/
def homeomorph (r : s.Retriangulation) : Realization r.complex.vertexScheme ≃ₜ M :=
  (r.complex.realizationHomeomorph r.locallyFinite_preimage_convexHull).trans
    ((Homeomorph.setCongr r.space_complex).trans s.coordComplexHomeomorph)

/-- In the barycentric coordinates of `s`, the homeomorphism of a retriangulation onto `M` is
the comparison map of the realization of its vertex scheme into the coordinate space. -/
theorem coe_e_symm_homeomorph_apply (r : s.Retriangulation)
    (y : Realization r.complex.vertexScheme) :
    ((s.e.symm (r.homeomorph y)).val : s.ι → ℝ) = r.complex.realizationToAmbient y := by
  rw [← coe_coordComplexHomeomorph_symm_apply]
  simp [homeomorph, Homeomorph.setCongr]

/-- The ordered triangulation of `M` given by a retriangulation `r` of `s`: the vertex scheme of
`r.complex`, with the order of `r` and the homeomorphism `r.homeomorph`. The body is exposed so
that its vertex type and complex are those of `r.complex` by definition. -/
@[expose] def toOrderedTriangulation (r : s.Retriangulation) : OrderedTriangulation M where
  ι := r.complex.vertices
  K := r.complex.vertexScheme
  e := r.homeomorph

@[simp]
theorem toOrderedTriangulation_e (r : s.Retriangulation) :
    r.toOrderedTriangulation.e = r.homeomorph :=
  (rfl)

/-- The identity of `M` is piecewise linear from a retriangulation of `s` to `s`: in barycentric
coordinates it is the linear map sending each vertex of the retriangulation to its position in
the coordinate space of `s`. -/
theorem isPLMap_id (r : s.Retriangulation) : r.toOrderedTriangulation.IsPLMap s id := by
  have := Fintype.ofFinite r.complex.vertices
  let F : (r.complex.vertices → ℝ) →L[ℝ] (s.ι → ℝ) :=
    (Fintype.linearCombination ℝ (Subtype.val : r.complex.vertices → s.ι → ℝ)).toContinuousLinearMap
  have key (y : Realization r.complex.vertexScheme) :
      F (y.val : r.complex.vertices → ℝ) = ((s.e.symm (r.homeomorph y)).val : s.ι → ℝ) := by
    rw [coe_e_symm_homeomorph_apply, Geometry.SimplicialComplex.realizationToAmbient_apply,
      Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [F, Fintype.linearCombination_apply]
  -- The vertex type and complex of `r.toOrderedTriangulation` are those of `r.complex` by
  -- definition, so `key` is the required identity.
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
that agree where they overlap: the simplices of `L i` lying in `|A j|` are simplices of `L j`.
Then some retriangulation `r'` of `s` subdivides `r.complex` and agrees with each `L i` on the
underlying space of `A i`. -/
theorem exists_isSubdivision_forall_restrict_eq (r : s.Retriangulation) {J : Type*} [Finite J]
    {A L : J → Geometry.SimplicialComplex ℝ (s.ι → ℝ)} (hA : ∀ j, A j ≤ r.complex)
    (hLA : ∀ j, (L j).IsSubdivision (A j)) (hL : ∀ j, (L j).faces.Finite)
    (hLL : ∀ i j, (L i).restrict (A j).space ≤ L j) :
    ∃ r' : s.Retriangulation, r'.complex.IsSubdivision r.complex ∧
      ∀ j, r'.complex.restrict (A j).space = L j := by
  -- Glue the subcomplexes, and glue their subdivisions, which meet properly by `hLL`.
  have hAA : ∀ i j, ∀ ⦃s t⦄, s ∈ (A i).faces → t ∈ (A j).faces → _ :=
    fun i j _ _ hs ht => r.complex.inter_subset_convexHull (hA i hs) (hA j ht)
  have hLL' : ∀ i j, ∀ ⦃s t⦄, s ∈ (L i).faces → t ∈ (L j).faces → _ := fun i j _ _ =>
    inter_convexHull_subset_convexHull_of_space_inter_subset
      ((hLA i).space_inter_subset_space_inf (hLA j) (hA i) (hA j) (hLL i j))
  obtain ⟨r', hr', hr'A⟩ := r.exists_isSubdivision_restrict_eq ((glue_le_iff hAA).2 hA)
    (isSubdivision_glue hAA hLL' hLA) (finite_faces_glue hLL' hL)
  refine ⟨r', hr', fun j => ?_⟩
  rw [← inter_eq_right.2 (space_mono (le_glue hAA j)), ← restrict_restrict, hr'A,
    ← (hLA j).space_eq]
  exact restrict_space_glue hLL' (fun i k => (hLA k).space_eq ▸ hLL i k) j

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
