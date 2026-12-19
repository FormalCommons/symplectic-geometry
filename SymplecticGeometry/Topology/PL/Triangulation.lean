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
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph
public import SymplecticGeometry.Order.Prod.Lex.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Glue
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.Topology.PL.Simplicial
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision.Finite

/-!
# Ordered triangulations, piecewise-linear maps, products and retriangulations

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
from Tau Ceti, nor are the products.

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
  -- In coordinates, the map is `Finsupp.lmapDomain` read through finitely supported functions.
  let A : (s.ι → ℝ) →ₗ[ℝ] (t.ι → ℝ) :=
    (Finsupp.linearEquivFunOnFinite ℝ ℝ t.ι).toLinearMap ∘ₗ Finsupp.lmapDomain ℝ ℝ φ ∘ₗ
      (Finsupp.linearEquivFunOnFinite ℝ ℝ s.ι).symm.toLinearMap
  refine ⟨A, ?_, fun y => ?_⟩
  · exact TauCeti.isPLOn_continuousAffineMap
      (LinearMap.toContinuousLinearMap A).toContinuousAffineMap _
  · ext b
    simp [A, hf]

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
