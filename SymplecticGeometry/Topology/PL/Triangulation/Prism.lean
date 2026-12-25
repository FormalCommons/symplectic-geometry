/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import SymplecticGeometry.Topology.PL.Triangulation.Prod
public import SymplecticGeometry.Topology.PL.Triangulation.Retriangulation
public import SymplecticGeometry.Topology.PL.Triangulation.Restrict.Basic
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Prism
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
import SymplecticGeometry.Topology.Homeomorph.SetProd
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The prism over a retriangulation

Let `s` be an ordered triangulation of `M` and `r` a retriangulation of `s`. The coordinate
complex of `s` and the complex of `r` both subdivide the coordinate complex, so
`Geometry.SimplicialComplex.exists_prism_extending` gives a finite complex
`r.prismComplex` in `(s.ι → ℝ) × ℝ` whose underlying space is `|s| × [0, 1]`, which restricts to
the copy of the coordinate complex at level `0` and to the copy of `r.complex` at level `1`.
Its vertex scheme triangulates `M × Δ¹` (`OrderedTriangulation.Retriangulation.prism`), through
the coordinates of `s` and the parameter `Convexity.StdSimplex.homeomorphI` of `Δ¹`. The
vertices are ordered first by level, then at level `0` as the vertices of `s` and at level `1`
as those of `r`; the complex given by `exists_prism_extending` may have vertices at other levels,
and those are ordered among themselves by an arbitrary injection into a finite linear order.

The faces of the prism with all vertices at level `0` or `1` form a subcomplex whose polyhedron
is the end `M × {0}` or `M × {1}`
(`OrderedTriangulation.Retriangulation.image_e_realizationPolyhedron_prismLevel`): the
parameter in `[0, 1]` of a point is the mean of the levels of its vertices weighted by its
barycentric coordinates, and every level lies in `[0, 1]`, so the mean is an endpoint exactly when
every vertex of the support lies at that endpoint.

The identity of `M × Δ¹` is piecewise linear from this triangulation to the product
`s.prod (stdSimplex (Fin 2))` (`OrderedTriangulation.Retriangulation.isPLMap_id_prism`): by
`OrderedTriangulation.IsPLMap.prodMk`, it suffices that both projections are, and in barycentric
coordinates each is an affine function of the point of `(s.ι → ℝ) × ℝ` that a point of the
realization represents.

Where the faces of the prism complex at level `c` are those of the copy of the complex of a
retriangulation `L` there, as `restrict_prismComplex_zero` (with `L = default`) and
`restrict_prismComplex_one` (with `L = r`) say for the two ends, the vertex `(v, c)` of the
subcomplex at level `c` corresponds to the vertex `v` of `L`
(`OrderedTriangulation.Retriangulation.prismLevelVerticesEquiv`). This bijection carries faces
onto faces, and the piecewise-linear homeomorphism that it gives from the restriction of the
prism to that subcomplex to `L.toOrderedTriangulation` is the first projection: in the
barycentric coordinates of `s`, both sides send a point to the combination of the first
coordinates of the vertices of its support, weighted by its barycentric coordinates.

At the two ends this correspondence also respects the orders of the vertices, since the prism
orders its vertices at level `0` as those of `s` and at level `1` as those of `r`. So the
restriction of the prism to its subcomplex at level `1` is `r.toOrderedTriangulation`, and the
one at level `0` is `s`, each up to an order-preserving relabelling of the vertices under which
the comparison map is the first projection
(`OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_prismLevelOneOrderIso`,
`OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_prismLevelZeroOrderIso`). At level `0`
the relabelling goes through the trivial retriangulation, whose vertices `Pi.single v 1` are
ordered as the vertices `v` of `s` (`Retriangulation.defaultVerticesOrderIso`).

A map `G` that is injective on the space of `r.complex` and affine on each of its closed
simplices carries `r.complex` to Tau Ceti's image complex `N = r.complex.map G`, and the vertices
of `r` to those of `N` (`Geometry.SimplicialComplex.Vertex.equivMap`). For the order of `r`
carried along this bijection (`Geometry.SimplicialComplex.Vertex.mapLinearOrder`), the vertex
`(v, 1)` of the subcomplex at level `1` corresponds to the vertex `G v` of `N` by an order
isomorphism, which carries faces onto faces.

## Main definitions

* `OrderedTriangulation.Retriangulation.prismComplex`: the prism complex in `(s.ι → ℝ) × ℝ`.
* `OrderedTriangulation.Retriangulation.prismHomeomorph`: the homeomorphism from the realization
  of its vertex scheme onto `M × Δ¹`.
* `OrderedTriangulation.Retriangulation.prism`: the ordered triangulation of `M × Δ¹`.
* `OrderedTriangulation.Retriangulation.prismLevel`: the faces of the prism with all their
  vertices at a given level, a full subcomplex of the prism.
* `OrderedTriangulation.Retriangulation.prismLevelVerticesEquiv`: the vertices of the subcomplex
  at level `c` correspond to those of a retriangulation `L` whose copy at level `c` is the
  prism complex there.
* `OrderedTriangulation.Retriangulation.prismLevelOneOrderIso`,
  `OrderedTriangulation.Retriangulation.prismLevelZeroOrderIso`: the vertices of the subcomplex
  at level `1` are ordered as those of `r`, and those at level `0` as those of `s`.
* `OrderedTriangulation.Retriangulation.prismLevelOneMapOrderIso`: the vertex `(v, 1)` of the
  subcomplex at level `1` corresponds to the vertex `G v` of `r.complex.map G`, preserving
  the order `Geometry.SimplicialComplex.Vertex.mapLinearOrder`.

## Main results

* `OrderedTriangulation.Retriangulation.restrict_prismComplex_zero`,
  `OrderedTriangulation.Retriangulation.restrict_prismComplex_one`: the two ends of the prism.
* `OrderedTriangulation.Retriangulation.coord_prismHomeomorph_fst`,
  `OrderedTriangulation.Retriangulation.coe_homeomorphI_prismHomeomorph_snd`: the homeomorphism
  read in coordinates.
* `OrderedTriangulation.Retriangulation.isPLMap_id_prism`: the identity of `M × Δ¹` is piecewise
  linear from `r.prism` to `s.prod (stdSimplex (Fin 2))`.
* `OrderedTriangulation.Retriangulation.image_e_realizationPolyhedron_prismLevel`: at level `0`
  or `1`, the polyhedron of `prismLevel` is the end `M × {c}` of `M × Δ¹`, as
  `OrderedTriangulation.restrict` asks.
* `OrderedTriangulation.Retriangulation.mem_prismLevel_of_subset_vertices`: the subcomplex at
  each level is full in the prism.
* `OrderedTriangulation.Retriangulation.map_prismLevelVerticesEquiv`,
  `OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_prismLevelVerticesEquiv`: this
  correspondence carries the faces of the subcomplex onto those of `L`, and the
  piecewise-linear homeomorphism that it gives onto `L.toOrderedTriangulation` is the first
  projection.
* `OrderedTriangulation.Retriangulation.map_prismLevelOneOrderIso`,
  `OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_prismLevelOneOrderIso`,
  `OrderedTriangulation.Retriangulation.map_prismLevelZeroOrderIso`,
  `OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_prismLevelZeroOrderIso`: the ends of
  the prism are `r` at level `1` and `s` at level `0`, up to these order isomorphisms.
* `OrderedTriangulation.Retriangulation.map_prismLevelOneMapOrderIso`: the subcomplex at level
  `1` is the vertex scheme of `r.complex.map G`, up to `prismLevelOneMapOrderIso`.

## Implementation notes

`prismHomeomorph` is built as `OrderedTriangulation.homeomorphOfSpaceEq` is, after Tau Ceti's
`Geometry.SimplicialComplex.IsSubdivision.coordinateRealizationHomeomorph`: the realization of
the vertex scheme onto the underlying space, then the coordinates of `s` back to `M`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.7, proof of Lemma 8.7.7
-/

public section

noncomputable section

open AbstractSimplicialComplex Set Convexity
open Geometry.SimplicialComplex (Vertex)

namespace SymplecticGeometry

namespace OrderedTriangulation

namespace Retriangulation

universe u

variable {M : Type u} [TopologicalSpace M] {s : OrderedTriangulation M} (r : s.Retriangulation)

/-! ### The prism complex -/

/-- A finite complex in `(s.ι → ℝ) × ℝ` triangulating `|s| × [0, 1]`, each simplex in a prism over
a face of the coordinate complex, with the coordinate complex at level `0` and `r.complex` at
level `1`. -/
private theorem exists_prismComplex :
    ∃ P : Geometry.SimplicialComplex ℝ ((s.ι → ℝ) × ℝ), P.faces.Finite ∧
      P.space = s.K.coordComplex.space ×ˢ Icc 0 1 ∧
      (∀ t ∈ P.faces, ∃ σ ∈ s.K.coordComplex.faces,
        convexHull ℝ (t : Set ((s.ι → ℝ) × ℝ)) ⊆ convexHull ℝ (σ : Set (s.ι → ℝ)) ×ˢ Icc 0 1) ∧
      P.restrict {p | p.2 = 0} = s.K.coordComplex.atLevel 0 ∧
      P.restrict {p | p.2 = 1} = r.complex.atLevel 1 := by
  have := Fintype.ofFinite s.ι
  exact Geometry.SimplicialComplex.exists_prism_extending s.K.finite_faces_coordComplex
    (Geometry.SimplicialComplex.IsSubdivision.refl _) r.isSubdivision
    s.K.finite_faces_coordComplex r.finite_faces

/-- The **prism complex** over a retriangulation `r` of `s`: a finite complex in
`(s.ι → ℝ) × ℝ` with underlying space `|s| × [0, 1]`, which is the coordinate complex at level `0`
and `r.complex` at level `1`, chosen by `Geometry.SimplicialComplex.exists_prism_extending`. -/
def prismComplex : Geometry.SimplicialComplex ℝ ((s.ι → ℝ) × ℝ) :=
  r.exists_prismComplex.choose

theorem finite_faces_prismComplex : r.prismComplex.faces.Finite :=
  r.exists_prismComplex.choose_spec.1

theorem space_prismComplex : r.prismComplex.space = s.K.coordComplex.space ×ˢ Icc 0 1 :=
  r.exists_prismComplex.choose_spec.2.1

/-- Each simplex of the prism complex lies in the prism over a face of the coordinate complex. -/
theorem exists_convexHull_subset_prism {t : Finset ((s.ι → ℝ) × ℝ)}
    (ht : t ∈ r.prismComplex.faces) : ∃ σ ∈ s.K.coordComplex.faces,
      convexHull ℝ (t : Set ((s.ι → ℝ) × ℝ)) ⊆ convexHull ℝ (σ : Set (s.ι → ℝ)) ×ˢ Icc 0 1 :=
  r.exists_prismComplex.choose_spec.2.2.1 t ht

/-- At level `0`, the prism complex is the copy of the coordinate complex. -/
theorem restrict_prismComplex_zero :
    r.prismComplex.restrict {p | p.2 = 0} = s.K.coordComplex.atLevel 0 :=
  r.exists_prismComplex.choose_spec.2.2.2.1

/-- At level `1`, the prism complex is the copy of the complex of the retriangulation. -/
theorem restrict_prismComplex_one :
    r.prismComplex.restrict {p | p.2 = 1} = r.complex.atLevel 1 :=
  r.exists_prismComplex.choose_spec.2.2.2.2

instance : Finite r.prismComplex.vertices :=
  (Geometry.SimplicialComplex.finite_vertices r.finite_faces_prismComplex).to_subtype

/-! ### The order of the vertices -/

open Classical in
/-- The key that orders the vertices of the prism complex: the level, then, at level `0`, the
vertex `v` of `s` with position `Pi.single v 1`, then, at level `1`, the vertex of `r`, and last
an injection of all vertices into `Fin`, which only separates vertices at other levels. -/
def prismVertexKey (p : r.prismComplex.Vertex) :
    ℝ ×ₗ WithTop s.ι ×ₗ WithTop r.complex.Vertex ×ₗ Fin (Nat.card r.prismComplex.Vertex) :=
  toLex (p.val.2, toLex (
    if h : p.val.2 = 0 ∧ p.val.1 ∈ s.K.coordComplex.vertices then
      ((s.K.coordComplexVerticesEquiv.symm ⟨p.val.1, h.2⟩ : s.ι) : WithTop s.ι) else ⊤,
    toLex (
      if h : p.val.2 = 1 ∧ p.val.1 ∈ r.complex.vertices then
        ((⟨p.val.1, h.2⟩ : r.complex.Vertex) : WithTop r.complex.Vertex) else ⊤,
      Finite.equivFin _ p)))

theorem prismVertexKey_injective : Function.Injective r.prismVertexKey := fun p q h => by
  simp only [prismVertexKey, toLex_inj, Prod.mk.injEq] at h
  exact (Finite.equivFin _).injective h.2.2.2

/-- The vertices of the prism complex are ordered first by level, then at level `0` as the
vertices of `s` and at level `1` as those of `r` (`Retriangulation.prismVertexKey`). -/
instance : LinearOrder r.prismComplex.Vertex :=
  LinearOrder.lift' r.prismVertexKey r.prismVertexKey_injective

theorem prismVertex_le_iff {p q : r.prismComplex.Vertex} :
    p ≤ q ↔ r.prismVertexKey p ≤ r.prismVertexKey q :=
  Iff.rfl

/-- A vertex of the prism complex at a lower level is below one at a higher level. -/
theorem prismVertex_lt_of_snd_lt {p q : r.prismComplex.Vertex} (h : p.val.2 < q.val.2) :
    p < q := by
  rw [lt_iff_le_not_ge, prismVertex_le_iff, prismVertex_le_iff, prismVertexKey, prismVertexKey,
    Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  exact ⟨Or.inl h, fun h' => h'.elim h.not_gt fun h'' => h.ne h''.1.symm⟩

/-- At level `0`, the vertices `(Pi.single v 1, 0)` of the prism complex are ordered as the
vertices `v` of `s`. -/
theorem prismVertex_le_iff_of_level_zero {p q : r.prismComplex.Vertex} {v w : s.ι}
    (hp : p.val = (Pi.single v 1, 0)) (hq : q.val = (Pi.single w 1, 0)) : p ≤ q ↔ v ≤ w := by
  have hv : Pi.single v (1 : ℝ) ∈ s.K.coordComplex.vertices := by simp
  have hw : Pi.single w (1 : ℝ) ∈ s.K.coordComplex.vertices := by simp
  rw [prismVertex_le_iff, prismVertexKey, prismVertexKey]
  simp only [hp, hq, hv, hw, and_self, dite_true,
    s.K.coordComplexVerticesEquiv_symm_mk_single, zero_ne_one, false_and, dite_false,
    Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or, WithTop.coe_lt_coe,
    WithTop.coe_inj]
  constructor
  · rintro (h | ⟨rfl, -⟩)
    · exact h.le
    · exact le_rfl
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact Or.inl h
    · have hpq : p = q := Vertex.ext (hp.trans hq.symm)
      subst hpq
      exact Or.inr ⟨rfl, le_rfl⟩

/-- At level `1`, the vertices of the prism complex are ordered as the vertices of `r`. -/
theorem prismVertex_le_iff_of_level_one {p q : r.prismComplex.Vertex} (hp₁ : p.val.2 = 1)
    (hq₁ : q.val.2 = 1) (hp : p.val.1 ∈ r.complex.vertices) (hq : q.val.1 ∈ r.complex.vertices) :
    p ≤ q ↔ (⟨p.val.1, hp⟩ : r.complex.Vertex) ≤ ⟨q.val.1, hq⟩ := by
  rw [prismVertex_le_iff, prismVertexKey, prismVertexKey]
  simp only [hp₁, hq₁, hp, hq, one_ne_zero, false_and, dite_false, and_self, dite_true,
    Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or, WithTop.coe_lt_coe,
    WithTop.coe_inj, Vertex.mk.injEq]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact le_of_eq (Vertex.ext h)
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · have hpq : p = q := Vertex.ext (Prod.ext (congrArg Vertex.val h) (hp₁.trans hq₁.symm))
      subst hpq
      exact Or.inr ⟨rfl, le_rfl⟩

/-! ### The triangulation of `M × Δ¹` -/

/-- The homeomorphism from the realization of the vertex scheme of the prism complex onto
`M × Δ¹`: the realization onto the underlying space `|s| × [0, 1]`, followed by
`OrderedTriangulation.coordComplexHomeomorph` on the first factor, and by the inverse of
`Convexity.StdSimplex.homeomorphI` on the second. -/
def prismHomeomorph :
    Realization r.prismComplex.vertexScheme ≃ₜ M × StdSimplex ℝ (Fin 2) :=
  haveI : Finite r.prismComplex.faces := r.finite_faces_prismComplex.to_subtype
  ((r.prismComplex.realizationHomeomorph (locallyFinite_of_finite _)).trans
    ((Homeomorph.setCongr r.space_prismComplex).trans (Homeomorph.Set.prod _ _))).trans
    (Homeomorph.prodCongr s.coordComplexHomeomorph StdSimplex.homeomorphI.symm)

/-- In the coordinates of `s`, the first component of `prismHomeomorph` is the first coordinate
of the point of `(s.ι → ℝ) × ℝ` that a point of the realization represents. -/
@[simp]
theorem coord_prismHomeomorph_fst (y : Realization r.prismComplex.vertexScheme) :
    s.coord (r.prismHomeomorph y).1 =
      (r.prismComplex.realizationToAmbient y).1 := by
  simp [prismHomeomorph]

/-- Read through `Convexity.StdSimplex.homeomorphI`, the second component of `prismHomeomorph` is
the second coordinate of the point of `(s.ι → ℝ) × ℝ` that a point of the realization
represents. -/
@[simp]
theorem coe_homeomorphI_prismHomeomorph_snd (y : Realization r.prismComplex.vertexScheme) :
    (StdSimplex.homeomorphI (r.prismHomeomorph y).2 : ℝ) =
      (r.prismComplex.realizationToAmbient y).2 := by
  simp [prismHomeomorph]

/-- The **prism over a retriangulation** `r` of `s`: the ordered triangulation of `M × Δ¹` by the
vertex scheme of `r.prismComplex`, on its vertices as a type of their own, ordered first by
level, then as the vertices of `s` at level `0` and as those of `r` at level `1`, with the
homeomorphism `prismHomeomorph` read through the relabelling
`Geometry.SimplicialComplex.Vertex.realizationHomeomorph`. The body is exposed so that its vertex
type and complex are `r.prismComplex.Vertex` and `Vertex.vertexScheme r.prismComplex` by
definition, and it is `implicit_reducible`, so that `simp` sees its vertex type as
`r.prismComplex.Vertex`. -/
@[expose, implicit_reducible]
def prism : OrderedTriangulation (M × StdSimplex ℝ (Fin 2)) where
  ι := r.prismComplex.Vertex
  K := Vertex.vertexScheme r.prismComplex
  e := (Vertex.realizationHomeomorph r.prismComplex).trans r.prismHomeomorph

@[simp]
theorem prism_K : r.prism.K = Vertex.vertexScheme r.prismComplex :=
  (rfl)

@[simp]
theorem prism_e :
    r.prism.e = (Vertex.realizationHomeomorph r.prismComplex).trans r.prismHomeomorph :=
  (rfl)

/-- The first projection is piecewise linear from the prism to `s`: in barycentric coordinates
it is the first coordinate of the represented point, a linear function. -/
theorem isPLMap_prism_fst : r.prism.IsPLMap s Prod.fst :=
  -- `r.prism` is, by definition, the triangulation by `Vertex.vertexScheme r.prismComplex`
  -- through `(Vertex.realizationHomeomorph r.prismComplex).trans r.prismHomeomorph`.
  isPLMap_vertexScheme_of_coord_eq _ (LinearMap.fst ℝ (s.ι → ℝ) ℝ).toAffineMap fun y => by
    rw [Homeomorph.trans_apply, coord_prismHomeomorph_fst, LinearMap.coe_toAffineMap,
      LinearMap.fst_apply]

/-- Read through `Convexity.StdSimplex.homeomorphI`, the second component of the point of
`M × Δ¹` given by a point `y` of the realization of the prism is the mean of the levels of the
vertices of the prism complex, weighted by the barycentric coordinates of `y`. -/
theorem coe_homeomorphI_prism_e_snd (y : Realization r.prism.K) :
    (StdSimplex.homeomorphI (r.prism.e y).2 : ℝ) = y.val.sum fun p t => t * p.val.2 := by
  rw [prism_e, Homeomorph.trans_apply, coe_homeomorphI_prismHomeomorph_snd,
    Vertex.realizationToAmbient_realizationHomeomorph, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
  -- The two sides differ only in the vertex type, `r.prism.ι` or `r.prismComplex.Vertex`, which
  -- are equal by definition.
  rfl

/-- The second projection is piecewise linear from the prism to `stdSimplex (Fin 2)`: in
barycentric coordinates the weights of the second factor are `1 - t` and `t`, for `t` the second
coordinate of the represented point, an affine function of that point. -/
theorem isPLMap_prism_snd : r.prism.IsPLMap (stdSimplex (Fin 2)) Prod.snd :=
  -- `r.prism` is, by definition, the triangulation by `Vertex.vertexScheme r.prismComplex`
  -- through `(Vertex.realizationHomeomorph r.prismComplex).trans r.prismHomeomorph`.
  isPLMap_vertexScheme_of_coord_eq _ ((AffineMap.lineMap (![1, 0] : Fin 2 → ℝ) ![0, 1]).comp
      (LinearMap.snd ℝ (s.ι → ℝ) ℝ).toAffineMap) fun y => by
    rw [Homeomorph.trans_apply, AffineMap.comp_apply, LinearMap.coe_toAffineMap,
      LinearMap.snd_apply, ← coe_homeomorphI_prismHomeomorph_snd, StdSimplex.homeomorphI_apply_coe,
      coord_apply, coe_stdSimplex_e_symm_apply, AffineMap.lineMap_apply_module]
    generalize (r.prismHomeomorph (Vertex.realizationHomeomorph r.prismComplex y)).2 = x
    -- The vertex type of `stdSimplex (Fin 2)` is `Fin 2` by definition.
    refine funext fun i : Fin 2 => ?_
    fin_cases i <;> simp [eq_sub_of_add_eq x.total_fin_two]

/-- **The prism is PL-equivalent to the product.** The identity of `M × Δ¹` is piecewise linear
from the prism over a retriangulation `r` of `s` to the product triangulation
`s.prod (stdSimplex (Fin 2))`. -/
theorem isPLMap_id_prism : r.prism.IsPLMap (s.prod (stdSimplex (Fin 2))) id :=
  r.isPLMap_prism_fst.prodMk r.isPLMap_prism_snd

/-! ### The ends of the prism -/

/-- Every vertex of the prism complex has its level in `[0, 1]`. -/
theorem prismVertex_snd_mem_Icc (p : r.prismComplex.Vertex) : p.val.2 ∈ Icc (0 : ℝ) 1 :=
  (r.space_prismComplex ▸ r.prismComplex.vertices_subset_space p.property).2

/-- The **subcomplex of the prism at level `c`**: the faces of the prism all of whose vertices
lie at level `c`, that is, the full subcomplex of the prism on its vertices at level `c`. -/
def prismLevel (c : ℝ) : PreAbstractSimplicialComplex r.prism.ι :=
  (r.prism.K.toPreAbstractSimplicialComplex.restrict {p | p.val.2 = c}).map Subtype.val

theorem prismLevel_def (c : ℝ) :
    r.prismLevel c =
      (r.prism.K.toPreAbstractSimplicialComplex.restrict {p | p.val.2 = c}).map Subtype.val :=
  (rfl)

/-- A set of vertices is a face of the subcomplex of the prism at level `c` exactly when it is a
face of the prism all of whose vertices lie at level `c`. So this subcomplex is full: it has
every face of the prism whose vertices all lie at level `c`. -/
@[simp]
theorem mem_prismLevel_iff {c : ℝ} {σ : Finset r.prism.ι} :
    σ ∈ r.prismLevel c ↔ σ ∈ r.prism.K ∧ ∀ p ∈ σ, p.val.2 = c := by
  simp only [prismLevel_def, PreAbstractSimplicialComplex.mem_map_restrict_iff,
    mem_toPreAbstractSimplicialComplex, Set.subset_ofPred, Finset.mem_coe]

/-- The subcomplex of the prism at level `c` is a subcomplex of the prism. -/
theorem prismLevel_le (c : ℝ) : r.prismLevel c ≤ r.prism.K.toPreAbstractSimplicialComplex :=
  r.prismLevel_def c ▸ PreAbstractSimplicialComplex.map_val_restrict_le _ _

/-- At level `0` or `1`, the polyhedron of the subcomplex of the prism at that level is, under
the triangulation homeomorphism of the prism, the end `M × {c}` of `M × Δ¹`. -/
theorem image_e_realizationPolyhedron_prismLevel {c : unitInterval} (hc : c = 0 ∨ c = 1) :
    r.prism.e '' realizationPolyhedron r.prism.K (r.prismLevel c) =
      {x | x.2 = StdSimplex.homeomorphI.symm c} := by
  ext x
  obtain ⟨y, rfl⟩ := r.prism.e.surjective x
  rw [r.prism.e.injective.mem_set_image, mem_realizationPolyhedron, mem_prismLevel_iff,
    mem_ofPred_eq, Homeomorph.eq_symm_apply, ← Subtype.coe_inj, coe_homeomorphI_prism_e_snd]
  simp only [support_mem, true_and]
  have hw (p) : 0 ≤ y.val p := Realization.nonneg _ y p
  have hpos {p} (hp : p ∈ y.val.support) : 0 < y.val p :=
    (hw p).lt_of_ne (Finsupp.mem_support_iff.mp hp).symm
  rcases hc with rfl | rfl
  · rw [Finsupp.sum, Set.Icc.coe_zero, Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
      mul_nonneg (hw p) (r.prismVertex_snd_mem_Icc p).1]
    exact forall₂_congr fun p hp => by rw [mul_eq_zero, or_iff_right (hpos hp).ne']
  · have hsum : (y.val.sum fun p t => t * p.val.2) =
        1 - ∑ p ∈ y.val.support, y.val p * (1 - p.val.2) := by
      rw [Finsupp.sum]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib,
        Realization.sum_eq_one_of_support_subset _ y subset_rfl]
      ring
    rw [hsum, Set.Icc.coe_one, sub_eq_self, Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
      mul_nonneg (hw p) (sub_nonneg.mpr (r.prismVertex_snd_mem_Icc p).2)]
    exact forall₂_congr fun p hp => by
      rw [mul_eq_zero, or_iff_right (hpos hp).ne', sub_eq_zero, eq_comm]

/-- The polyhedron of the subcomplex of the prism at level `0` is, under the triangulation
homeomorphism of the prism, the end `M × {single 0}` of `M × Δ¹`. -/
theorem image_e_realizationPolyhedron_prismLevel_zero :
    r.prism.e '' realizationPolyhedron r.prism.K (r.prismLevel 0) =
      {x | x.2 = StdSimplex.single 0} := by
  simpa using r.image_e_realizationPolyhedron_prismLevel (c := 0) (Or.inl rfl)

/-- The polyhedron of the subcomplex of the prism at level `1` is, under the triangulation
homeomorphism of the prism, the end `M × {single 1}` of `M × Δ¹`. -/
theorem image_e_realizationPolyhedron_prismLevel_one :
    r.prism.e '' realizationPolyhedron r.prism.K (r.prismLevel 1) =
      {x | x.2 = StdSimplex.single 1} := by
  simpa using r.image_e_realizationPolyhedron_prismLevel (c := 1) (Or.inr rfl)

/-! ### An end of the prism compared with a retriangulation -/

variable {r} {L : s.Retriangulation} {c : ℝ}

/-- The vertices of the subcomplex of the prism at level `c` are the vertices of the prism at
level `c`. -/
theorem mem_vertices_prismLevel_iff {p : r.prism.ι} :
    p ∈ (r.prismLevel c).vertices ↔ p.val.2 = c := by
  rw [PreAbstractSimplicialComplex.mem_vertices, mem_prismLevel_iff]
  simp only [Finset.mem_singleton, forall_eq]
  exact and_iff_right (by exact r.prism.K.singleton_mem p)

/-- The subcomplex of the prism at level `c` is full in the prism: a face of the prism whose
vertices are all vertices of the subcomplex is a face of the subcomplex, in the form of the
field `OrderedTriangulation.GlueData.full`. -/
theorem mem_prismLevel_of_subset_vertices (σ : Finset r.prism.ι) (hσ : σ ∈ r.prism.K)
    (hv : (σ : Set r.prism.ι) ⊆ (r.prismLevel c).vertices) : σ ∈ r.prismLevel c :=
  (r.mem_prismLevel_iff).2 ⟨hσ, fun _ hp ↦ mem_vertices_prismLevel_iff.1 (hv hp)⟩

/-- If the prism complex at level `c` is the copy of the complex of a retriangulation `L` there,
the vertices of the subcomplex of the prism at level `c` correspond to the vertices of `L`: a
vertex `(v, c)` corresponds to `v`. -/
def prismLevelVerticesEquiv (h : r.prismComplex.restrict {p | p.2 = c} = L.complex.atLevel c) :
    (r.prismLevel c).vertices ≃ L.complex.Vertex where
  toFun p := ⟨p.val.val.1,
    (Geometry.SimplicialComplex.mk_mem_vertices_iff_of_restrict_eq_atLevel h).mp <| by
      rw [show (p.val.val.1, c) = p.val.val from
        Prod.ext rfl (mem_vertices_prismLevel_iff.mp p.property).symm]
      exact p.val.property⟩
  invFun v := ⟨⟨(v.val, c),
    (Geometry.SimplicialComplex.mk_mem_vertices_iff_of_restrict_eq_atLevel h).mpr v.property⟩,
    mem_vertices_prismLevel_iff.mpr rfl⟩
  left_inv p := Subtype.ext <| Vertex.ext <|
    Prod.ext rfl (mem_vertices_prismLevel_iff.mp p.property).symm
  right_inv _ := rfl

@[simp]
theorem prismLevelVerticesEquiv_apply_val
    (h : r.prismComplex.restrict {p | p.2 = c} = L.complex.atLevel c)
    (p : (r.prismLevel c).vertices) : (prismLevelVerticesEquiv h p).val = p.val.val.1 :=
  (rfl)

@[simp]
theorem prismLevelVerticesEquiv_symm_apply_val_val
    (h : r.prismComplex.restrict {p | p.2 = c} = L.complex.atLevel c) (v : L.complex.Vertex) :
    ((prismLevelVerticesEquiv h).symm v).val.val = (v.val, c) :=
  (rfl)

/-- If the prism complex at level `c` is the copy of the complex of a retriangulation `L` there,
the bijection `prismLevelVerticesEquiv` carries the faces of the subcomplex of the prism at
level `c`, as a complex on its own vertices, onto those of the vertex scheme of `L`. This is the
hypothesis of `OrderedTriangulation.PLHomeomorph.ofVertexEquiv` for the restriction of the prism
to that subcomplex and `L.toOrderedTriangulation`. -/
theorem map_prismLevelVerticesEquiv
    (h : r.prismComplex.restrict {p | p.2 = c} = L.complex.atLevel c) :
    (r.prismLevel c).toComplexOnVertices.toPreAbstractSimplicialComplex.map
        (prismLevelVerticesEquiv h).toEmbedding =
      (Vertex.vertexScheme L.complex).toPreAbstractSimplicialComplex := by
  ext σ
  rw [PreAbstractSimplicialComplex.mem_faces, PreAbstractSimplicialComplex.mem_faces,
    Equiv.coe_toEmbedding, PreAbstractSimplicialComplex.mem_map_equiv_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_toComplexOnVertices_iff, mem_prismLevel_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, prism_K,
    Vertex.mem_vertexScheme_iff, Vertex.mem_vertexScheme_iff,
    ← Geometry.SimplicialComplex.map_sectL_mem_faces_iff_of_restrict_eq_atLevel h]
  simp only [Finset.map_map]
  refine (and_iff_left ?_).trans (Iff.of_eq (congrArg (· ∈ _) (congrArg (Finset.map · σ) ?_)))
  · simp
  · exact Function.Embedding.ext fun v => by simp

/-- **An end of the prism is the retriangulation there.** If the prism complex at level `c` is
the copy of the complex of a retriangulation `L` there, the piecewise-linear homeomorphism given
by `prismLevelVerticesEquiv`, from the restriction of the prism to its subcomplex at level `c` to
the triangulation of `M` by `L`, is the first projection: it sends `x` to `x.1`. -/
theorem coe_ofVertexEquiv_prismLevelVerticesEquiv
    (h : r.prismComplex.restrict {p | p.2 = c} = L.complex.atLevel c)
    {A : Set (M × StdSimplex ℝ (Fin 2))}
    (hA : A = r.prism.e '' realizationPolyhedron r.prism.K (r.prismLevel c)) :
    ⇑(PLHomeomorph.ofVertexEquiv (s := r.prism.restrict (r.prismLevel c) (r.prismLevel_le c) A hA)
        (t := L.toOrderedTriangulation) (prismLevelVerticesEquiv h)
        (map_prismLevelVerticesEquiv h)) = fun x : A => (x : M × StdSimplex ℝ (Fin 2)).1 := by
  funext x
  refine s.coord_injective ?_
  set F := PLHomeomorph.ofVertexEquiv (s := r.prism.restrict (r.prismLevel c) (r.prismLevel_le c)
    A hA) (t := L.toOrderedTriangulation) (prismLevelVerticesEquiv h)
    (map_prismLevelVerticesEquiv h)
  have hL := L.coord_toOrderedTriangulation_e_apply (L.toOrderedTriangulation.e.symm (F x))
  rw [Homeomorph.apply_symm_apply, Vertex.realizationToAmbient_realizationHomeomorph,
    PLHomeomorph.e_symm_ofVertexEquiv_apply_val, Finsupp.linearCombination_mapDomain] at hL
  have hP := r.coord_prismHomeomorph_fst
    (Vertex.realizationHomeomorph _ (r.prism.e.symm (x : M × StdSimplex ℝ (Fin 2))))
  rw [← Homeomorph.trans_apply, ← prism_e, Homeomorph.apply_symm_apply,
    Vertex.realizationToAmbient_realizationHomeomorph,
    ← restrict_e_symm_val _ (r.prismLevel_le c) hA x, Finsupp.linearCombination_mapDomain] at hP
  rw [hL, hP, ← LinearMap.fst_apply (R := ℝ),
    Finsupp.apply_linearCombination]
  exact congrArg (Finsupp.linearCombination ℝ · _) (funext fun p => by
    rw [Function.comp_apply, Function.comp_apply, LinearMap.fst_apply]
    exact prismLevelVerticesEquiv_apply_val h p)

/-! ### The two ends of the prism with their vertex orders -/

variable (r)

/-- The vertices of the subcomplex of the prism at level `1` are ordered as the vertices of `r`:
the bijection `prismLevelVerticesEquiv` for `L = r`, which sends the vertex `(v, 1)` to `v`, is
an order isomorphism. -/
def prismLevelOneOrderIso : (r.prismLevel 1).vertices ≃o r.complex.Vertex where
  toEquiv := prismLevelVerticesEquiv r.restrict_prismComplex_one
  map_rel_iff' {p q} :=
    (r.prismVertex_le_iff_of_level_one (mem_vertices_prismLevel_iff.mp p.property)
      (mem_vertices_prismLevel_iff.mp q.property)
      (prismLevelVerticesEquiv r.restrict_prismComplex_one p).property
      (prismLevelVerticesEquiv r.restrict_prismComplex_one q).property).symm

@[simp]
theorem prismLevelOneOrderIso_toEquiv :
    r.prismLevelOneOrderIso.toEquiv = prismLevelVerticesEquiv r.restrict_prismComplex_one :=
  (rfl)

@[simp]
theorem prismLevelOneOrderIso_apply_val (p : (r.prismLevel 1).vertices) :
    (r.prismLevelOneOrderIso p).val = p.val.val.1 :=
  (rfl)

@[simp]
theorem prismLevelOneOrderIso_symm_apply_val_val (v : r.complex.Vertex) :
    (r.prismLevelOneOrderIso.symm v).val.val = (v.val, 1) :=
  (rfl)

/-- The order isomorphism `prismLevelOneOrderIso` carries the faces of the subcomplex of the
prism at level `1`, as a complex on its own vertices, onto those of `r.toOrderedTriangulation`. -/
theorem map_prismLevelOneOrderIso :
    (r.prismLevel 1).toComplexOnVertices.toPreAbstractSimplicialComplex.map
        r.prismLevelOneOrderIso.toEquiv.toEmbedding =
      r.toOrderedTriangulation.K.toPreAbstractSimplicialComplex :=
  map_prismLevelVerticesEquiv r.restrict_prismComplex_one

/-- **The end of the prism at level `1` is `r`.** The piecewise-linear homeomorphism given by the
order isomorphism `prismLevelOneOrderIso`, from the restriction of the prism to its subcomplex
at level `1` to `r.toOrderedTriangulation`, sends `x` to `x.1`. -/
theorem coe_ofVertexEquiv_prismLevelOneOrderIso {A : Set (M × StdSimplex ℝ (Fin 2))}
    (hA : A = r.prism.e '' realizationPolyhedron r.prism.K (r.prismLevel 1)) :
    ⇑(PLHomeomorph.ofVertexEquiv (s := r.prism.restrict (r.prismLevel 1) (r.prismLevel_le 1) A hA)
        (t := r.toOrderedTriangulation) r.prismLevelOneOrderIso.toEquiv
        r.map_prismLevelOneOrderIso) = fun x : A => (x : M × StdSimplex ℝ (Fin 2)).1 :=
  coe_ofVertexEquiv_prismLevelVerticesEquiv r.restrict_prismComplex_one hA

/-- The vertices of the subcomplex of the prism at level `0` are ordered as the vertices of `s`:
the vertex `(Pi.single v 1, 0)` corresponds to `v`. This is the bijection
`prismLevelVerticesEquiv` for the trivial retriangulation, followed by the inverse of
`Retriangulation.defaultVerticesOrderIso`. -/
def prismLevelZeroOrderIso : (r.prismLevel 0).vertices ≃o s.ι where
  toEquiv := (prismLevelVerticesEquiv (L := default) r.restrict_prismComplex_zero).trans
    defaultVerticesOrderIso.symm.toEquiv
  map_rel_iff' {p q} := by
    have key (p : (r.prismLevel 0).vertices) : p.val.val = (Pi.single
        (defaultVerticesOrderIso.symm
          (prismLevelVerticesEquiv (L := default) r.restrict_prismComplex_zero p)) 1, 0) := by
      refine Prod.ext ?_ (mem_vertices_prismLevel_iff.mp p.property)
      rw [← defaultVerticesOrderIso_apply_val, OrderIso.apply_symm_apply,
        prismLevelVerticesEquiv_apply_val]
    exact (r.prismVertex_le_iff_of_level_zero (key p) (key q)).symm

/-- The order isomorphism `prismLevelZeroOrderIso` is the bijection `prismLevelVerticesEquiv`
for the trivial retriangulation, followed by the inverse of `defaultVerticesOrderIso`. -/
theorem prismLevelZeroOrderIso_apply (p : (r.prismLevel 0).vertices) :
    r.prismLevelZeroOrderIso p = defaultVerticesOrderIso.symm
      (prismLevelVerticesEquiv (L := default) r.restrict_prismComplex_zero p) :=
  (rfl)

/-- The vertex of the subcomplex of the prism at level `0` that corresponds to the vertex `v`
of `s` is `(Pi.single v 1, 0)`. -/
@[simp]
theorem prismLevelZeroOrderIso_symm_apply_val_val (v : s.ι) :
    (r.prismLevelZeroOrderIso.symm v).val.val = (Pi.single v 1, 0) :=
  -- `defaultVerticesOrderIso` is not exposed here, so its value is read off its lemma.
  congrArg (·, (0 : ℝ)) (defaultVerticesOrderIso_apply_val v)

/-- The first coordinate of the vertex `p` of the subcomplex of the prism at level `0` is the
standard basis vector `Pi.single v 1` of the vertex `v` of `s` that `prismLevelZeroOrderIso`
sends `p` to. -/
@[simp]
theorem single_prismLevelZeroOrderIso_apply (p : (r.prismLevel 0).vertices) :
    Pi.single (r.prismLevelZeroOrderIso p) (1 : ℝ) = p.val.val.1 := by
  simpa using congrArg Prod.fst
    (r.prismLevelZeroOrderIso_symm_apply_val_val (r.prismLevelZeroOrderIso p)).symm

/-- The bijection underlying `prismLevelZeroOrderIso` is `prismLevelVerticesEquiv` for the trivial
retriangulation, followed by the inverse of `defaultVerticesOrderIso`. -/
theorem prismLevelZeroOrderIso_toEquiv :
    r.prismLevelZeroOrderIso.toEquiv =
      (prismLevelVerticesEquiv (L := default) r.restrict_prismComplex_zero).trans
        defaultVerticesOrderIso.toEquiv.symm :=
  (rfl)

/-- The order isomorphism `prismLevelZeroOrderIso` carries the faces of the subcomplex of the
prism at level `0`, as a complex on its own vertices, onto those of `s`. -/
theorem map_prismLevelZeroOrderIso :
    (r.prismLevel 0).toComplexOnVertices.toPreAbstractSimplicialComplex.map
        r.prismLevelZeroOrderIso.toEquiv.toEmbedding = s.K.toPreAbstractSimplicialComplex := by
  rw [prismLevelZeroOrderIso_toEquiv, Equiv.coe_toEmbedding, Equiv.coe_trans,
    ← PreAbstractSimplicialComplex.map_map, ← Equiv.coe_toEmbedding,
    map_prismLevelVerticesEquiv, ← Equiv.coe_toEmbedding]
  exact map_defaultVerticesOrderIso_symm

/-- **The end of the prism at level `0` is `s`.** The piecewise-linear homeomorphism given by the
order isomorphism `prismLevelZeroOrderIso`, from the restriction of the prism to its subcomplex
at level `0` to `s`, sends `x` to `x.1`. -/
theorem coe_ofVertexEquiv_prismLevelZeroOrderIso {A : Set (M × StdSimplex ℝ (Fin 2))}
    (hA : A = r.prism.e '' realizationPolyhedron r.prism.K (r.prismLevel 0)) :
    ⇑(PLHomeomorph.ofVertexEquiv (s := r.prism.restrict (r.prismLevel 0) (r.prismLevel_le 0) A hA)
        (t := s) r.prismLevelZeroOrderIso.toEquiv r.map_prismLevelZeroOrderIso) =
      fun x : A => (x : M × StdSimplex ℝ (Fin 2)).1 := by
  -- `rw` cannot rewrite the bijection, on which the face hypothesis depends; `simp` carries the
  -- hypothesis along.
  simp only [prismLevelZeroOrderIso_toEquiv]
  rw [PLHomeomorph.ofVertexEquiv_trans _ _ (map_prismLevelVerticesEquiv _)
      map_defaultVerticesOrderIso_symm, PLHomeomorph.coe_trans,
    coe_ofVertexEquiv_defaultVerticesOrderIso_symm,
    coe_ofVertexEquiv_prismLevelVerticesEquiv r.restrict_prismComplex_zero hA, Function.id_comp]

/-! ### Level `1` of the prism carried by a simplexwise affine injection -/

section Map

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {G : (s.ι → ℝ) → F}
  {hG : InjOn G r.complex.space}
  {haffG : ∀ σ ∈ r.complex.faces, ∃ g : (s.ι → ℝ) →ᵃ[ℝ] F, EqOn G g (convexHull ℝ (σ : Set _))}
  {N : Geometry.SimplicialComplex ℝ F}

/-- **The vertices of level `1` of the prism correspond to those of `N`.** Let `G` be injective
on the space of `r.complex` and affine on each of its closed simplices, and let `N` be the image
complex `r.complex.map G`. The vertex `(v, 1)` of the subcomplex of the prism at level `1`
corresponds to the vertex `G v` of `N`: this is `prismLevelOneOrderIso` followed by
`Vertex.orderIsoMap`, an order isomorphism for the order `Vertex.mapLinearOrder` of `N`. -/
def prismLevelOneMapOrderIso (hGN : r.complex.map G hG haffG = N) :
    @OrderIso (r.prismLevel 1).vertices (Vertex N) _
      (Vertex.mapLinearOrder r.complex hGN).toLE :=
  letI := Vertex.mapLinearOrder r.complex hGN
  r.prismLevelOneOrderIso.trans (Vertex.orderIsoMap r.complex hGN)

/-- The order isomorphism `prismLevelOneMapOrderIso` sends the vertex `p` of the subcomplex of
the prism at level `1` to `G p.1`. -/
@[simp]
theorem prismLevelOneMapOrderIso_apply_val (hGN : r.complex.map G hG haffG = N)
    (p : (r.prismLevel 1).vertices) :
    (r.prismLevelOneMapOrderIso hGN p).val = G p.val.val.1 :=
  Vertex.orderIsoMap_apply_val r.complex hGN _

/-- The bijection underlying `prismLevelOneMapOrderIso` is that of `prismLevelOneOrderIso`
followed by that of `Vertex.orderIsoMap`. -/
theorem prismLevelOneMapOrderIso_toEquiv (hGN : r.complex.map G hG haffG = N) :
    (r.prismLevelOneMapOrderIso hGN).toEquiv =
      r.prismLevelOneOrderIso.toEquiv.trans (Vertex.orderIsoMap r.complex hGN).toEquiv :=
  (rfl)

/-- **The faces of level `1` of the prism correspond to those of `N`.** The order isomorphism
`prismLevelOneMapOrderIso` carries the faces of the subcomplex of the prism at level `1`, as a
complex on its own vertices, onto those of the vertex scheme of the image complex
`N = r.complex.map G`. -/
theorem map_prismLevelOneMapOrderIso [DecidableEq (Vertex N)]
    (hGN : r.complex.map G hG haffG = N) :
    (r.prismLevel 1).toComplexOnVertices.toPreAbstractSimplicialComplex.map
        (r.prismLevelOneMapOrderIso hGN).toEquiv.toEmbedding =
      (Vertex.vertexScheme N).toPreAbstractSimplicialComplex := by
  subst hGN
  rw [prismLevelOneMapOrderIso_toEquiv, Vertex.orderIsoMap_toEquiv, Equiv.cast_refl,
    Equiv.trans_refl, Equiv.coe_toEmbedding, Equiv.coe_trans,
    ← PreAbstractSimplicialComplex.map_map, ← Equiv.coe_toEmbedding,
    map_prismLevelOneOrderIso]
  exact Vertex.map_equivMap r.complex hG haffG

end Map

end Retriangulation

end OrderedTriangulation

end SymplecticGeometry

end
