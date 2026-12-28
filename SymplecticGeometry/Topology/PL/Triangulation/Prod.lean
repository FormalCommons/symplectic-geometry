/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
public import SymplecticGeometry.Order.Prod.Lex.Basic
public import SymplecticGeometry.Topology.PL.Triangulation.Circle
public import SymplecticGeometry.Topology.Algebra.Monoid.FunOnFinite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.Topology.PL.Product
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.Topology.PL.Simplicial
import TauCeti.Analysis.Convex.Extreme
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Restrict
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Topology
import SymplecticGeometry.Algebra.BigOperators.Telescope

/-!
# Products of ordered triangulations and of piecewise-linear maps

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
(`OrderedTriangulation.Realizes.isPLMap`): this gives the projections.

If the barycentric coordinates of `x'` and `y'` are those of `x` and `y` pushed forward along
monotone maps `φ` and `ψ` of vertices, those of `(x', y')` for the product triangulation are those
of `(x, y)` pushed forward along `(a, b) ↦ (φ a, ψ b)`
(`OrderedTriangulation.prod_e_symm_val_of_mapDomain`): the pushed-forward weights have the right
marginals, their support is a face of the staircase product
(`PreAbstractSimplicialComplex.image_prodMap_mem_orderedProdLex`), so they are a point of the
realization (`TauCeti.mem_standardGeometricComplex_space_iff`), and a point of the
realization of the product is determined by its two marginals
(`OrderedTriangulation.prod_e_symm_val_eq_of_marginals`). This adapts the proof of Tau
Ceti's `AbstractSimplicialComplex.exists_realization_orderedProd`, which builds a point of the
realization of the staircase product from weights with given marginals in the same way.

For the product with the standard `1`-simplex `stdSimplex (Fin 2)` the coordinates are explicit
(`OrderedTriangulation.prod_stdSimplex_e_symm_val`): if `w` is the barycentric coordinates of
`x` and `τ = t.weights 1`, the upper vertex `(v, 1)` of `(x, t)` gets the part
`min (w v) (max 0 (τ - ∑ u > v, w u))` of `τ`, filled from the largest vertices downwards, and the
lower vertex `(v, 0)` the rest of `w v`. These weights are nonnegative, have the marginals `w` and
the weights of `t` (their upper parts telescope to `τ` by `Finset.sum_min_max_sub_sum_filter_lt`),
and an upper vertex `(u, 1)` and a lower vertex `(v, 0)` of their support have `v ≤ u`, since
every vertex above a vertex with a nonzero upper part is filled in full
(`Finset.min_max_sub_sum_filter_lt_eq_of_lt`). So the support is a chain, and a face because
its first projection is the support of `w`; then the point is determined by its marginals
(`OrderedTriangulation.prod_e_symm_val_eq_of_marginals`). The total weight at the upper
vertices is `τ`, the time coordinate of Tau Ceti's
`AbstractSimplicialComplex.orderedCylinderRealizationHomeomorph`; the formula says how this
weight is spread over the vertices.

Level `1` of the product with `Δ¹`, the coordinate vectors of the points `(x, single 1)`, is the
polyhedron of the simplices of any complex with the same polyhedron as the coordinate complex
that lie in it
(`OrderedTriangulation.space_restrictConvexHull_range_prod_stdSimplex_coord_single_one`): on
that polyhedron the total weight of the lower vertices is a nonnegative linear function, by the
second marginal, and level `1` is where it vanishes, an extreme subset (Tau Ceti's
`LinearMap.isExtreme_setOf_eq_of_le`), so
`Geometry.SimplicialComplex.space_restrictConvexHull_of_isExtreme` applies.
The first marginal sends the coordinate vector of `(x, y)` to that of `x`
(`OrderedTriangulation.marginalFst_coord`), so it is injective on level
`1`, and it carries each simplex of the coordinate complex of the product onto one of the
coordinate complex of the first factor. So a subdivision of the subcomplex on level `1` of a
subdivision of the coordinate complex of the product is carried to a subdivision of the
coordinate complex of the first factor
(`OrderedTriangulation.isSubdivision_map_marginalFst`).

For ordered triangulations `s'` of `M'` and `t'` of `N'`, a pair `fun x => (f x, g x)` of
piecewise-linear maps is piecewise linear into the product triangulation `s'.prod t'`
(`OrderedTriangulation.IsPLMap.prodMk`). With the projections, which are piecewise linear by
`OrderedTriangulation.isPLMap_fst` and `OrderedTriangulation.isPLMap_snd`, this gives the
product `Prod.map f g` of piecewise-linear maps (`OrderedTriangulation.IsPLMap.prodMap`), the
product of piecewise-linear homeomorphisms (`OrderedTriangulation.PLHomeomorph.prod`), and the
symmetry and the associator of products (`OrderedTriangulation.prodComm`,
`OrderedTriangulation.prodAssoc`). In barycentric coordinates these two are the realizations of
the simplicial isomorphisms `AbstractSimplicialComplex.orderedProdLexComm` and
`AbstractSimplicialComplex.orderedProdLexAssoc`, which keep the order of the vertices of each
simplex (`OrderedTriangulation.prodComm_e_apply`, `OrderedTriangulation.prodAssoc_e_apply`).

The content is that the identification of the realization of the staircase product with the
product of the realizations is piecewise linear in the direction from the product of the
realizations. In barycentric coordinates the other direction is the linear map that takes the
two marginals (`OrderedTriangulation.marginals`), and it is injective on the coordinate image of
the staircase product, which is the polyhedron of a finite geometric complex. So, as in the proof of
`OrderedTriangulation.IsPLMap.symm`, Tau Ceti's
`Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn` makes a left inverse of it
piecewise affine on the image, which is the product of the coordinate images of the factors.
The pair of the two coordinate maps is piecewise linear by Tau Ceti's `TauCeti.IsPLOn.prodMk`.

Subtraction on the triangulated circle `OrderedTriangulation.addCircle` of `Circle.lean` is
piecewise linear from the product triangulation: near a point, each factor is read through an
affine lift of barycentric coordinates to `ℝ`, so the difference lifts to a difference of affine
maps (`OrderedTriangulation.isPLMap_addCircle_sub`). Negation and addition follow from it.

## Main definitions

* `OrderedTriangulation.prod`: the product of two ordered triangulations.
* `OrderedTriangulation.prodComm`, `OrderedTriangulation.prodAssoc`: the symmetry and the
  associator of products, as piecewise-linear homeomorphisms.
* `OrderedTriangulation.marginalFst`, `OrderedTriangulation.marginalSnd`,
  `OrderedTriangulation.marginals`: the two marginals on the coordinate space of a product, and
  their pair, as continuous linear maps.

## Main results

* `OrderedTriangulation.realizes_fst`, `OrderedTriangulation.realizes_snd`: the projections of a
  product are realized by the projections of its vertices.
* `OrderedTriangulation.isPLMap_fst`, `OrderedTriangulation.isPLMap_snd`: the projections of a
  product are piecewise linear.
* `OrderedTriangulation.coord_prod_e_eq_marginals`: the coordinates of the two factors of a
  point of a product are the marginals of its coordinates.
* `OrderedTriangulation.marginals_coord`, `OrderedTriangulation.marginalFst_coord`,
  `OrderedTriangulation.marginalSnd_coord`: the marginals of the coordinate vector of `(x, y)` are
  the coordinate vectors of `x` and of `y`.
* `OrderedTriangulation.prod_e_symm_val_eq_of_marginals`: a point of the realization of a product
  whose marginals are the coordinates of `x` and `y` is the point of `(x, y)`.
* `OrderedTriangulation.prod_stdSimplex_e_symm_val`,
  `OrderedTriangulation.prod_stdSimplex_e_symm_val_toLex_one`,
  `OrderedTriangulation.prod_stdSimplex_e_symm_val_toLex_zero`: the barycentric coordinates of the
  product with the standard `1`-simplex.
* `OrderedTriangulation.space_restrictConvexHull_range_prod_stdSimplex_coord_single_one`: level
  `1` of the product with `Δ¹` is the polyhedron of a subcomplex of every complex with the
  polyhedron of the coordinate complex.
* `OrderedTriangulation.isSubdivision_map_marginalFst`: a subdivision of level `1` of a
  subdivision of the coordinate complex of the product with `Δ¹` is carried by the first marginal
  to a subdivision of the coordinate complex of the first factor.
* `OrderedTriangulation.prod_e_symm_val_of_mapDomain`: barycentric coordinates of a product are
  natural in monotone maps of the vertices of the factors.
* `OrderedTriangulation.IsPLMap.prodMk`: a pair of piecewise-linear maps is piecewise linear
  into the product triangulation.
* `OrderedTriangulation.IsPLMap.prodMap`: a product of piecewise-linear maps is piecewise linear
  between the product triangulations.
* `OrderedTriangulation.prodComm_e_apply`, `OrderedTriangulation.prodAssoc_e_apply`: in
  barycentric coordinates the symmetry and the associator are realizations of simplicial
  isomorphisms.
* `OrderedTriangulation.PLHomeomorph.prod`: the product of two piecewise-linear homeomorphisms,
  on `Homeomorph.prodCongr`, with `coe_prod`, `prod_symm`, `prod_trans` and `refl_prod_refl`.
* `OrderedTriangulation.isPLMap_addCircle_sub`, `OrderedTriangulation.isPLMap_addCircle_neg`,
  `OrderedTriangulation.isPLMap_addCircle_add`: subtraction, negation and addition on the circle
  are piecewise linear; `OrderedTriangulation.IsPLMap.addCircle_add`,
  `OrderedTriangulation.IsPLMap.addCircle_sub`, `OrderedTriangulation.IsPLMap.addCircle_neg`:
  so are pointwise sums, differences and negatives of piecewise-linear maps into the circle.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.7.1
-/

public section

noncomputable section

namespace SymplecticGeometry

namespace OrderedTriangulation

open Set AbstractSimplicialComplex

universe u v w u' v' w' u''

/-! ### Products of ordered triangulations -/

section Product

variable {M' : Type u} {N' : Type v} [TopologicalSpace M'] [TopologicalSpace N']

/-- The product of ordered triangulations of `M'` and `N'`: the ordered product of the
complexes, on the lexicographically ordered vertex type `s.ι ×ₗ t.ι`, triangulating `M' × N'`
through `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph` and the product of the
two triangulation homeomorphisms. The body is exposed so that the vertex type and the complex of
the product are these by definition, and `implicit_reducible` so that its vertex type unfolds to
`s.ι ×ₗ t.ι` when implicit arguments are unified. -/
@[expose, implicit_reducible]
protected def prod (s : OrderedTriangulation M') (t : OrderedTriangulation N') :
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
    (s.e.symm ((s.prod t).e y).1).val =
      Finsupp.mapDomain (fun p : s.ι ×ₗ t.ι => (ofLex p).1) y.val := by
  rw [prod_e_apply, Homeomorph.symm_apply_apply]
  exact orderedProdLexRealizationHomeomorph_fst_val _ _ _ y

/-- The second coordinate of a point of the product, read in the triangulation of `N'`, has
the second marginal of the barycentric coordinates of the point. -/
theorem symm_prod_e_snd_val (y : Realization (s.prod t).K) :
    (t.e.symm ((s.prod t).e y).2).val =
      Finsupp.mapDomain (fun p : s.ι ×ₗ t.ι => (ofLex p).2) y.val := by
  rw [prod_e_apply, Homeomorph.symm_apply_apply]
  exact orderedProdLexRealizationHomeomorph_snd_val _ _ _ y

/-- The barycentric coordinates of the first coordinate of a point `p` of `M' × N'` for `s` are
the first marginal of the barycentric coordinates of `p` for the product triangulation. -/
theorem prod_e_symm_fst_val (p : M' × N') :
    (s.e.symm p.1).val =
      Finsupp.mapDomain (fun q : s.ι ×ₗ t.ι => (ofLex q).1) ((s.prod t).e.symm p).val := by
  conv_lhs => rw [← (s.prod t).e.apply_symm_apply p]
  exact symm_prod_e_fst_val s t _

/-- The barycentric coordinates of the second coordinate of a point `p` of `M' × N'` for `t` are
the second marginal of the barycentric coordinates of `p` for the product triangulation. -/
theorem prod_e_symm_snd_val (p : M' × N') :
    (t.e.symm p.2).val =
      Finsupp.mapDomain (fun q : s.ι ×ₗ t.ι => (ofLex q).2) ((s.prod t).e.symm p).val := by
  conv_lhs => rw [← (s.prod t).e.apply_symm_apply p]
  exact symm_prod_e_snd_val s t _

/-- The first projection of the vertices realizes the first projection of `s.prod t`: the
barycentric coordinates of `p.1` for `s` are the first marginal of those of `p`. -/
theorem realizes_fst : (s.prod t).Realizes s (fun q : s.ι ×ₗ t.ι => (ofLex q).1) Prod.fst :=
  realizes_iff.mpr (prod_e_symm_fst_val s t)

/-- The second projection of the vertices realizes the second projection of `s.prod t`: the
barycentric coordinates of `p.2` for `t` are the second marginal of those of `p`. -/
theorem realizes_snd : (s.prod t).Realizes t (fun q : s.ι ×ₗ t.ι => (ofLex q).2) Prod.snd :=
  realizes_iff.mpr (prod_e_symm_snd_val s t)

/-- The first marginal on the coordinate space of `s.prod t`: it sums a vector over the second
factor, sending `c` to `fun i => ∑ j, c (toLex (i, j))`. -/
def marginalFst : (s.ι ×ₗ t.ι → ℝ) →L[ℝ] (s.ι → ℝ) :=
  FunOnFinite.continuousLinearMap ℝ ℝ fun q : s.ι ×ₗ t.ι => (ofLex q).1

/-- The second marginal on the coordinate space of `s.prod t`: it sums a vector over the first
factor, sending `c` to `fun j => ∑ i, c (toLex (i, j))`. -/
def marginalSnd : (s.ι ×ₗ t.ι → ℝ) →L[ℝ] (t.ι → ℝ) :=
  FunOnFinite.continuousLinearMap ℝ ℝ fun q : s.ι ×ₗ t.ι => (ofLex q).2

/-- The two marginals on the coordinate space of `s.prod t`, as one continuous linear map. -/
def marginals : (s.ι ×ₗ t.ι → ℝ) →L[ℝ] (s.ι → ℝ) × (t.ι → ℝ) :=
  (marginalFst s t).prod (marginalSnd s t)

theorem marginalFst_def :
    marginalFst s t = FunOnFinite.continuousLinearMap ℝ ℝ fun q : s.ι ×ₗ t.ι => (ofLex q).1 :=
  (rfl)

theorem marginalSnd_def :
    marginalSnd s t = FunOnFinite.continuousLinearMap ℝ ℝ fun q : s.ι ×ₗ t.ι => (ofLex q).2 :=
  (rfl)

theorem marginals_def : marginals s t = (marginalFst s t).prod (marginalSnd s t) :=
  (rfl)

@[simp]
theorem marginals_apply (c : s.ι ×ₗ t.ι → ℝ) :
    marginals s t c = (marginalFst s t c, marginalSnd s t c) :=
  (rfl)

/-- On a finitely supported vector, the first marginal pushes the weights forward along the
first projection of the vertices. -/
theorem marginalFst_coe (c : s.ι ×ₗ t.ι →₀ ℝ) :
    marginalFst s t ⇑c = ⇑(Finsupp.mapDomain (fun q : s.ι ×ₗ t.ι => (ofLex q).1) c) := by
  rw [marginalFst_def, FunOnFinite.continuousLinearMap_coe]

/-- On a finitely supported vector, the second marginal pushes the weights forward along the
second projection of the vertices. -/
theorem marginalSnd_coe (c : s.ι ×ₗ t.ι →₀ ℝ) :
    marginalSnd s t ⇑c = ⇑(Finsupp.mapDomain (fun q : s.ι ×ₗ t.ι => (ofLex q).2) c) := by
  rw [marginalSnd_def, FunOnFinite.continuousLinearMap_coe]

/-- The first marginal sums a vector over the second factor. -/
theorem marginalFst_apply [Fintype t.ι] (c : s.ι ×ₗ t.ι → ℝ) (i : s.ι) :
    marginalFst s t c i = ∑ j, c (toLex (i, j)) := by
  have : Fintype s.ι := Fintype.ofFinite _
  rw [marginalFst_def, FunOnFinite.coe_continuousLinearMap, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_bij' (fun q _ => (ofLex q).2) (fun j _ => toLex (i, j))
    (fun _ _ => Finset.mem_univ _) (fun j _ => by simp) (fun q hq => ?_) (fun j _ => by simp)
    (fun q hq => ?_) <;> rw [Finset.mem_filter] at hq <;> rw [← hq.2, Prod.mk.eta]
  · exact toLex_ofLex q
  · exact congrArg c (toLex_ofLex q).symm

/-- The second marginal sums a vector over the first factor. -/
theorem marginalSnd_apply [Fintype s.ι] (c : s.ι ×ₗ t.ι → ℝ) (j : t.ι) :
    marginalSnd s t c j = ∑ i, c (toLex (i, j)) := by
  have : Fintype t.ι := Fintype.ofFinite _
  rw [marginalSnd_def, FunOnFinite.coe_continuousLinearMap, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_bij' (fun q _ => (ofLex q).1) (fun i _ => toLex (i, j))
    (fun _ _ => Finset.mem_univ _) (fun i _ => by simp) (fun q hq => ?_) (fun i _ => by simp)
    (fun q hq => ?_) <;> rw [Finset.mem_filter] at hq <;> rw [← hq.2, Prod.mk.eta]
  · exact toLex_ofLex q
  · exact congrArg c (toLex_ofLex q).symm

/-- The first marginal sends the vertex `Pi.single q 1` of the coordinate space of `s.prod t` to
the vertex `Pi.single (ofLex q).1 1` of the coordinate space of `s`; at `q = toLex (i, j)` this
is `Pi.single i 1`. -/
@[simp]
theorem marginalFst_single [DecidableEq (s.ι ×ₗ t.ι)] [DecidableEq s.ι] (q : s.ι ×ₗ t.ι) :
    marginalFst s t (Pi.single q 1) = Pi.single (ofLex q).1 1 := by
  rw [marginalFst_def, FunOnFinite.coe_continuousLinearMap, FunOnFinite.linearMap_piSingle]

/-- The second marginal sends the vertex `Pi.single q 1` of the coordinate space of `s.prod t` to
the vertex `Pi.single (ofLex q).2 1` of the coordinate space of `t`; at `q = toLex (i, j)` this
is `Pi.single j 1`. -/
@[simp]
theorem marginalSnd_single [DecidableEq (s.ι ×ₗ t.ι)] [DecidableEq t.ι] (q : s.ι ×ₗ t.ι) :
    marginalSnd s t (Pi.single q 1) = Pi.single (ofLex q).2 1 := by
  rw [marginalSnd_def, FunOnFinite.coe_continuousLinearMap, FunOnFinite.linearMap_piSingle]

/-- The coordinates of the two factors of a point of the product, read in the triangulations of
`M'` and `N'`, are the image of the coordinates of the point under the two marginals. -/
theorem coord_prod_e_eq_marginals (y : Realization (s.prod t).K) :
    (s.coord ((s.prod t).e y).1, t.coord ((s.prod t).e y).2) = marginals s t y.val := by
  rw [coord_apply, coord_apply, symm_prod_e_fst_val, symm_prod_e_snd_val, marginals_apply,
    marginalFst_coe, marginalSnd_coe]

/-- The two marginals of the coordinate vector of a point `p` of `M' × N'` for `s.prod t` are the
coordinate vectors of `p.1` for `s` and of `p.2` for `t`. -/
theorem marginals_coord (p : M' × N') :
    marginals s t ((s.prod t).coord p) = (s.coord p.1, t.coord p.2) := by
  obtain ⟨y, rfl⟩ := (s.prod t).e.surjective p
  rw [coord_e_apply, coord_prod_e_eq_marginals]

/-- The first marginal of the coordinate vector of a point `p` of `M' × N'` for `s.prod t` is the
coordinate vector of `p.1` for `s`. -/
@[simp]
theorem marginalFst_coord (p : M' × N') : marginalFst s t ((s.prod t).coord p) = s.coord p.1 :=
  congrArg Prod.fst (marginals_coord s t p)

/-- The second marginal of the coordinate vector of a point `p` of `M' × N'` for `s.prod t` is
the coordinate vector of `p.2` for `t`. -/
@[simp]
theorem marginalSnd_coord (p : M' × N') : marginalSnd s t ((s.prod t).coord p) = t.coord p.2 :=
  congrArg Prod.snd (marginals_coord s t p)

/-- The two marginals are injective on the coordinate vectors of the points of `M' × N'`. -/
theorem injOn_marginals_range_coord : InjOn (marginals s t) (range (s.prod t).coord) := by
  rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ h
  rw [marginals_coord, marginals_coord, Prod.mk.injEq, coord_inj, coord_inj] at h
  rw [Prod.ext h.1 h.2]

/-- The first marginal is injective on the coordinate vectors of the points `(x, y)` with a fixed
second coordinate `y`. -/
theorem injOn_marginalFst_range_coord (y : N') :
    InjOn (marginalFst s t) (range fun x => (s.prod t).coord (x, y)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
  simp only [marginalFst_coord] at h
  rw [s.coord_injective h]

open scoped Classical in
/-- The first marginal carries each simplex of the coordinate complex of `s.prod t` onto a
simplex of the coordinate complex of `s`: it sends the vertex `Pi.single q 1` to
`Pi.single (ofLex q).1 1`, and the first projection of a simplex of the ordered product is a
simplex of `s.K`. -/
theorem image_marginalFst_mem_coordComplex_faces
    {ρ : Finset ((s.prod t).ι → ℝ)} (hρ : ρ ∈ (s.prod t).K.coordComplex.faces) :
    ρ.image (marginalFst s t) ∈ s.K.coordComplex.faces := by
  obtain ⟨ω, hω, hωρ⟩ := mem_coordComplex_faces.1 hρ
  refine mem_coordComplex_faces.2
    ⟨ω.image fun q : (s.prod t).ι => (ofLex (α := s.ι × t.ι) q).1, ?_, ?_⟩
  · have h := AbstractSimplicialComplex.image_fst_mem_of_mem_orderedProd
      (mem_orderedProdLex_iff.1 hω)
    rwa [Finset.image_image] at h
  · simp only [Finset.coe_image]
    rw [← hωρ, image_image, image_image]
    -- The vertices of `ω` have type `(s.prod t).ι`, which `simp` does not match with the
    -- vertex type `s.ι ×ₗ t.ι` of `marginalFst_single`; unification unfolds it.
    exact image_congr fun q _ => (marginalFst_single s t q).symm

/-- A point `p` of `M' × N'` corresponds, under the product triangulation `s.prod t`, to a point
of the polyhedron of the staircase product of `A` and `B` exactly when `p.1` corresponds under
`s` to a point of the polyhedron of `A` and `p.2` under `t` to a point of the polyhedron of
`B`. -/
theorem prod_e_symm_mem_realizationPolyhedron_orderedProdLex_iff (p : M' × N')
    {A : PreAbstractSimplicialComplex s.ι} {B : PreAbstractSimplicialComplex t.ι} :
    (s.prod t).e.symm p ∈ realizationPolyhedron (s.prod t).K (A.orderedProdLex B) ↔
      s.e.symm p.1 ∈ realizationPolyhedron s.K A ∧ t.e.symm p.2 ∈ realizationPolyhedron t.K B := by
  have h := (s.prod t).e.apply_symm_apply p
  rw [prod_e_apply, Prod.ext_iff] at h
  rw [← h.1, ← h.2, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  exact mem_realizationPolyhedron_orderedProdLex_iff s.K t.K _ _

/-- A point of the realization of the product is determined by its two marginals: if `c` is the
coordinate vector of a point of the realization of `s.prod t` whose two marginals are the
barycentric coordinates of `x` for `s` and of `y` for `t`, then `c` is the coordinate vector of
`(x, y)` for `s.prod t`. -/
theorem prod_e_symm_val_eq_of_marginals {x : M'} {y : N'} {c : (s.prod t).ι →₀ ℝ}
    (hc : c ∈ (standardGeometricComplex (s.prod t).K).space)
    (hfst : Finsupp.mapDomain (fun q : s.ι ×ₗ t.ι => (ofLex q).1) c = (s.e.symm x).val)
    (hsnd : Finsupp.mapDomain (fun q : s.ι ×ₗ t.ι => (ofLex q).2) c = (t.e.symm y).val) :
    ((s.prod t).e.symm (x, y)).val = c := by
  have hpt : (s.prod t).e ⟨c, hc⟩ = (x, y) := by
    refine Prod.ext (s.e.symm.injective (Subtype.ext ?_)) (t.e.symm.injective (Subtype.ext ?_))
    · rw [symm_prod_e_fst_val]
      exact hfst
    · rw [symm_prod_e_snd_val]
      exact hsnd
  rw [← hpt, Homeomorph.symm_apply_apply]

/-- The first projection of a product of ordered triangulations is piecewise linear. -/
theorem isPLMap_fst : (s.prod t).IsPLMap s Prod.fst :=
  (realizes_fst s t).isPLMap

/-- The second projection of a product of ordered triangulations is piecewise linear. -/
theorem isPLMap_snd : (s.prod t).IsPLMap t Prod.snd :=
  (realizes_snd s t).isPLMap

end Product

/-! ### Products of maps given by monotone maps of vertices -/

section VertexMapProd

variable {M : Type u} {N : Type v} {M' : Type w} {N' : Type u'} [TopologicalSpace M]
  [TopologicalSpace N] [TopologicalSpace M'] [TopologicalSpace N']

/-- **Barycentric coordinates of a product are natural in monotone maps of vertices.** Let
`φ : s.ι → s'.ι` and `ψ : t.ι → t'.ι` be monotone maps of vertices. If the barycentric
coordinates of `x'` for `s'` are those of `x` for `s` pushed forward along `φ`, and those of `y'`
for `t'` are those of `y` for `t` pushed forward along `ψ`, then the barycentric coordinates of
`(x', y')` for `s'.prod t'` are those of `(x, y)` for `s.prod t`, pushed forward along the map
`(a, b) ↦ (φ a, ψ b)` of lexicographically ordered pairs. -/
theorem prod_e_symm_val_of_mapDomain {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {s' : OrderedTriangulation M'} {t' : OrderedTriangulation N'} {φ : s.ι → s'.ι}
    {ψ : t.ι → t'.ι} (hφ : Monotone φ) (hψ : Monotone ψ) {x : M} {y : N} {x' : M'} {y' : N'}
    (hx : (s'.e.symm x').val = Finsupp.mapDomain φ (s.e.symm x).val)
    (hy : (t'.e.symm y').val = Finsupp.mapDomain ψ (t.e.symm y).val) :
    ((s'.prod t').e.symm (x', y')).val =
      Finsupp.mapDomain (fun p => toLex (φ (ofLex p).1, ψ (ofLex p).2))
        ((s.prod t).e.symm (x, y)).val := by
  set Φ : s.ι ×ₗ t.ι → s'.ι ×ₗ t'.ι := fun p => toLex (φ (ofLex p).1, ψ (ofLex p).2)
  set v := (s.prod t).e.symm (x, y)
  set w : (s'.prod t').ι →₀ ℝ := Finsupp.mapDomain Φ v.val with hw_def
  have hv := Realization.nonneg _ v
  have hw : ∀ i, 0 ≤ w i := fun i => Finsupp.mapDomain_nonneg hv i
  -- The two marginals of `w` are the coordinates of `x'` and of `y'`.
  have hfst : Finsupp.mapDomain (fun q => (ofLex q).1) w = (s'.e.symm x').val := by
    rw [hw_def, ← Finsupp.mapDomain_comp, hx, prod_e_symm_fst_val s t (x, y),
      ← Finsupp.mapDomain_comp]
    -- `(ofLex (Φ q)).1 = φ (ofLex q).1` holds by definition; `ofLex_toLex` does not fire,
    -- since the vertex type of a product triangulation is `Lex` only after unfolding.
    rfl
  have hsnd : Finsupp.mapDomain (fun q => (ofLex q).2) w = (t'.e.symm y').val := by
    rw [hw_def, ← Finsupp.mapDomain_comp, hy, prod_e_symm_snd_val s t (x, y),
      ← Finsupp.mapDomain_comp]
    rfl
  -- The support of `w` is a face of the staircase product: its projections are the supports of
  -- the coordinates of `x'` and `y'`, and `Φ` carries faces with such projections to faces.
  have hface : w.support ∈ (s'.prod t').K := by
    have h₁ := support_mem _ (s'.e.symm x')
    have h₂ := support_mem _ (t'.e.symm y')
    rw [← hfst, Finsupp.support_mapDomain_of_nonneg hw, hw_def,
      Finsupp.support_mapDomain_of_nonneg hv, Finset.image_image] at h₁
    rw [← hsnd, Finsupp.support_mapDomain_of_nonneg hw, hw_def,
      Finsupp.support_mapDomain_of_nonneg hv, Finset.image_image] at h₂
    have hvK : v.val.support ∈ s.K.toPreAbstractSimplicialComplex.orderedProdLex
        t.K.toPreAbstractSimplicialComplex := by
      rw [← orderedProdLex_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex]
      exact support_mem _ v
    rw [hw_def, Finsupp.support_mapDomain_of_nonneg hv, prod_K,
      ← mem_toPreAbstractSimplicialComplex, orderedProdLex_toPreAbstractSimplicialComplex]
    refine PreAbstractSimplicialComplex.image_prodMap_mem_orderedProdLex hφ hψ hvK ?_ ?_
    -- The projections of `Φ` agree with `φ` and `ψ` by definition, as in `hfst`.
    · exact mem_toPreAbstractSimplicialComplex.mpr h₁
    · exact mem_toPreAbstractSimplicialComplex.mpr h₂
  have hsum : w.sum (fun _ r => r) = 1 := by
    rw [hw_def, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Realization.sum_eq_one _ v
  -- By its two marginals, `w` is the coordinate vector of `(x', y')`.
  exact prod_e_symm_val_eq_of_marginals s' t'
    (TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨hw, hsum, hface⟩) hfst hsnd

end VertexMapProd

/-! ### Products of piecewise-linear maps -/

section PLMapProd

variable {M : Type u} {M' : Type v} {N' : Type w} [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace N']

/-- **A pair of piecewise-linear maps is piecewise linear into the product triangulation.** If
`f` is piecewise linear from `s` to `s'` and `g` from `s` to `t'`, then `fun x => (f x, g x)` is
piecewise linear from `s` to `s'.prod t'`. -/
theorem IsPLMap.prodMk {s : OrderedTriangulation M} {s' : OrderedTriangulation M'}
    {t' : OrderedTriangulation N'} {f : M → M'} {g : M → N'} (hf : s.IsPLMap s' f)
    (hg : s.IsPLMap t' g) : s.IsPLMap (s'.prod t') fun x => (f x, g x) := by
  -- The coordinate spaces are normed with the sup norm, which needs `Fintype` instances.
  have := Fintype.ofFinite s'.ι
  have := Fintype.ofFinite t'.ι
  have := Fintype.ofFinite (s'.prod t').ι
  obtain ⟨F, hF, hFf⟩ := isPLMap_iff.mp hf
  obtain ⟨G, hG, hGg⟩ := isPLMap_iff.mp hg
  -- The coordinate image of the product triangulation, the polyhedron of a finite complex.
  set R := range (s'.prod t').coord
  obtain ⟨L, hLfin, hL⟩ := (s'.prod t').K.exists_space_eq_range_coe
  rw [← space_coordComplex, ← range_coord] at hL
  -- The two marginals are injective on `R`: a point of the product is determined by its two
  -- factors.
  obtain ⟨H, hH⟩ : ∃ H, LeftInvOn H (marginals s' t') R :=
    ⟨_, (injOn_marginals_range_coord s' t').leftInvOn_invFunOn⟩
  have hpa := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn hLfin
    (TauCeti.isPLOn_continuousAffineMap (marginals s' t').toContinuousAffineMap _)
    (by rwa [hL])
  rw [hL] at hpa
  -- The point of the product over a point of `M`, and its coordinates.
  have hpt (x : M) :
      (F (s.coord x), G (s.coord x)) = marginals s' t' ((s'.prod t').coord (f x, g x)) := by
    rw [marginals_coord, hFf, hGg]
  refine isPLMap_iff.mpr
    ⟨H ∘ fun z => (F z, G z), hpa.isPLOn.comp (hF.prodMk hG) ?_, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, mem_range_self _, (hpt x).symm⟩
  · rw [Function.comp_apply, hpt, hH (mem_range_self _)]

/-- **A product of piecewise-linear maps is piecewise linear.** If `f` is piecewise linear from
`s` to `s'` and `g` from `t` to `t'`, then `Prod.map f g` is piecewise linear from `s.prod t` to
`s'.prod t'`. -/
theorem IsPLMap.prodMap {N : Type u'} {N'' : Type v'} [TopologicalSpace N] [TopologicalSpace N'']
    {s : OrderedTriangulation M} {t : OrderedTriangulation N} {s' : OrderedTriangulation M'}
    {t' : OrderedTriangulation N''} {f : M → M'} {g : N → N''} (hf : s.IsPLMap s' f)
    (hg : t.IsPLMap t' g) : (s.prod t).IsPLMap (s'.prod t') (Prod.map f g) :=
  (hf.comp (isPLMap_fst s t)).prodMk (hg.comp (isPLMap_snd s t))

namespace PLHomeomorph

variable {N : Type u'} {N'' : Type v'} [TopologicalSpace N] [TopologicalSpace N'']
  {s : OrderedTriangulation M} {t : OrderedTriangulation N} {s' : OrderedTriangulation M'}
  {t' : OrderedTriangulation N''}

/-- The product of two piecewise-linear homeomorphisms, a piecewise-linear homeomorphism between
the product triangulations. -/
protected def prod (f : PLHomeomorph s s') (g : PLHomeomorph t t') :
    PLHomeomorph (s.prod t) (s'.prod t') where
  toHomeomorph := f.toHomeomorph.prodCongr g.toHomeomorph
  isPLMap := f.isPLMap.prodMap g.isPLMap

@[simp]
theorem prod_toHomeomorph (f : PLHomeomorph s s') (g : PLHomeomorph t t') :
    (f.prod g).toHomeomorph = f.toHomeomorph.prodCongr g.toHomeomorph :=
  (rfl)

@[simp]
theorem coe_prod (f : PLHomeomorph s s') (g : PLHomeomorph t t') :
    ⇑(f.prod g) = Prod.map f g :=
  (rfl)

@[simp]
theorem prod_symm (f : PLHomeomorph s s') (g : PLHomeomorph t t') :
    (f.prod g).symm = f.symm.prod g.symm :=
  toHomeomorph_injective (by simp)

-- `coe_prod` is `@[simp]`, so `simp` turns `f'.prod g' (f.prod g p)` into
-- `Prod.map f' g' (Prod.map f g p)`. The lemma below composes the two `Prod.map`s into one, as
-- `prod_trans` does for the products themselves; with `self_trans_symm`, `symm_trans_self` and
-- `coe_refl` this closes the round trips such as `(f.prod g).symm (f.prod g p) = p`, for any
-- choice of inverted factors, and with the `*_cancel_right` lemmas the nested ones, such as
-- `(f'.prod g').symm (f'.prod g' (f.prod g p)) = f.prod g p`. `prodMap_comp_prodMap` does the same
-- for composites as functions, such as `⇑(f.prod g).symm ∘ ⇑(f.prod g) = id`.

/-- Applying two products of piecewise-linear homeomorphisms in turn is applying the product of
the composites. -/
@[simp]
theorem prodMap_apply_prodMap_apply {M'' : Type w'} {N''' : Type u''} [TopologicalSpace M'']
    [TopologicalSpace N'''] {s'' : OrderedTriangulation M''} {t'' : OrderedTriangulation N'''}
    (f : PLHomeomorph s s') (g : PLHomeomorph t t') (f' : PLHomeomorph s' s'')
    (g' : PLHomeomorph t' t'') (p : M × N) :
    Prod.map f' g' (Prod.map f g p) = Prod.map (f.trans f') (g.trans g') p := by
  rw [coe_trans, coe_trans, Prod.map_map]

/-- The composite of two products of piecewise-linear homeomorphisms, as functions, is the product
of the composites, as `Prod.map_comp_map` says for any maps. -/
@[simp]
theorem prodMap_comp_prodMap {M'' : Type w'} {N''' : Type u''} [TopologicalSpace M'']
    [TopologicalSpace N'''] {s'' : OrderedTriangulation M''} {t'' : OrderedTriangulation N'''}
    (f : PLHomeomorph s s') (g : PLHomeomorph t t') (f' : PLHomeomorph s' s'')
    (g' : PLHomeomorph t' t'') :
    Prod.map ⇑f' ⇑g' ∘ Prod.map ⇑f ⇑g = Prod.map ⇑(f.trans f') ⇑(g.trans g') := by
  rw [coe_trans, coe_trans, Prod.map_comp_map]

@[simp]
theorem refl_prod_refl (s : OrderedTriangulation M) (t : OrderedTriangulation N) :
    (PLHomeomorph.refl s).prod (PLHomeomorph.refl t) = PLHomeomorph.refl (s.prod t) :=
  ext fun _ => by simp

@[simp]
theorem prod_trans {M'' : Type w'} {N''' : Type u''} [TopologicalSpace M''] [TopologicalSpace N''']
    {s'' : OrderedTriangulation M''} {t'' : OrderedTriangulation N'''}
    (f : PLHomeomorph s s') (g : PLHomeomorph t t') (f' : PLHomeomorph s' s'')
    (g' : PLHomeomorph t' t'') :
    (f.prod g).trans (f'.prod g') = (f.trans f').prod (g.trans g') :=
  ext fun _ => Prod.ext (by simp) (by simp)

end PLHomeomorph

end PLMapProd

/-! ### The symmetry and the associator of products -/

section ProductIso

variable {M' : Type u} {N' : Type v} {P' : Type w} [TopologicalSpace M'] [TopologicalSpace N']
  [TopologicalSpace P'] (s : OrderedTriangulation M') (t : OrderedTriangulation N')
  (r : OrderedTriangulation P')

/-- The symmetry `M' × N' ≃ₜ N' × M'` as a piecewise-linear homeomorphism of products of ordered
triangulations: the pair of the two projections, swapped. -/
def prodComm : PLHomeomorph (s.prod t) (t.prod s) where
  toHomeomorph := Homeomorph.prodComm M' N'
  isPLMap := (isPLMap_snd s t).prodMk (isPLMap_fst s t)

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

/-- In barycentric coordinates the symmetry `prodComm s t` is the realization of the simplicial
involution `AbstractSimplicialComplex.orderedProdLexComm`, which keeps the order of the vertices
of each simplex (`AbstractSimplicialComplex.monotoneOn_orderedProdLexComm`). -/
theorem prodComm_e_apply (y : Realization (s.prod t).K) :
    prodComm s t ((s.prod t).e y) =
      (t.prod s).e ((orderedProdLexComm s.K t.K).realizationMap y) := by
  have h := orderedProdLexRealizationHomeomorph_realizationMap_comm s.K t.K
    (PreAbstractSimplicialComplex.finite_faces _) (PreAbstractSimplicialComplex.finite_faces _) y
  rw [coe_prodComm, prod_e_apply, Prod.swap_prod_mk]
  -- The complexes of the realization map are `(s.prod t).K` and `(t.prod s).K`, which are the
  -- ordered products of `h` and of the image of `y` only after unfolding
  -- `OrderedTriangulation.prod`, so neither `h` nor `prod_e_apply` on the right side can be
  -- rewritten with, and both are applied as terms.
  exact (congrArg (fun p : Realization t.K × Realization s.K => (t.e p.1, s.e p.2)) h).symm.trans
    (prod_e_apply t s _).symm

/-- The associator `(M' × N') × P' ≃ₜ M' × (N' × P')` as a piecewise-linear homeomorphism of
products of ordered triangulations, whose coordinates are composites of the projections. -/
def prodAssoc : PLHomeomorph ((s.prod t).prod r) (s.prod (t.prod r)) where
  toHomeomorph := Homeomorph.prodAssoc M' N' P'
  isPLMap := ((isPLMap_fst s t).comp (isPLMap_fst _ r)).prodMk
    (((isPLMap_snd s t).comp (isPLMap_fst _ r)).prodMk (isPLMap_snd _ r))

@[simp]
theorem prodAssoc_toHomeomorph :
    (prodAssoc s t r).toHomeomorph = Homeomorph.prodAssoc M' N' P' :=
  (rfl)

@[simp]
theorem coe_prodAssoc : ⇑(prodAssoc s t r) = Equiv.prodAssoc M' N' P' :=
  (rfl)

@[simp]
theorem coe_prodAssoc_symm :
    ⇑(prodAssoc s t r).symm = (Equiv.prodAssoc M' N' P').symm := by
  rw [← PLHomeomorph.coe_toHomeomorph_symm, prodAssoc_toHomeomorph,
    ← Homeomorph.coe_symm_toEquiv, Homeomorph.prodAssoc_toEquiv]

/-- In barycentric coordinates the associator `prodAssoc s t r` is the realization of the
simplicial isomorphism `AbstractSimplicialComplex.orderedProdLexAssoc`, whose vertex map is the
order isomorphism `Prod.Lex.prodLexAssoc` and whose inverse is
`AbstractSimplicialComplex.orderedProdLexAssocSymm`. -/
theorem prodAssoc_e_apply (y : Realization ((s.prod t).prod r).K) :
    prodAssoc s t r (((s.prod t).prod r).e y) =
      (s.prod (t.prod r)).e ((orderedProdLexAssoc s.K t.K r.K).realizationMap y) := by
  have h := orderedProdLexRealizationHomeomorph_realizationMap_assoc s.K t.K r.K
    (PreAbstractSimplicialComplex.finite_faces _) (PreAbstractSimplicialComplex.finite_faces _)
    (PreAbstractSimplicialComplex.finite_faces _) (PreAbstractSimplicialComplex.finite_faces _) y
  rw [coe_prodAssoc, prod_e_apply, prod_e_apply, Equiv.prodAssoc_apply]
  -- As in `prodComm_e_apply`, `h` and `prod_e_apply` on the right side are applied as terms.
  exact (congrArg (fun p : Realization s.K × Realization t.K × Realization r.K =>
    (s.e p.1, t.e p.2.1, r.e p.2.2)) h).symm.trans
      ((prod_e_apply s (t.prod r) _).trans (congrArg (Prod.mk _) (prod_e_apply t r _))).symm

end ProductIso

/-! ### Products with the standard `1`-simplex -/

section StdSimplexOne

variable {M' : Type u} [TopologicalSpace M'] (s : OrderedTriangulation M')

/-- **Barycentric coordinates of the product with the standard `1`-simplex.** Let `w` be the
barycentric coordinates of `x` for `s` and `τ = t.weights 1`. The coordinates of `(x, t)` for
`s.prod (stdSimplex (Fin 2))` give the upper vertex `(v, 1)` the part
`y v = min (w v) (max 0 (τ - ∑ u > v, w u))` of the mass `τ`, filled from the largest vertices
downwards, and the lower vertex `(v, 0)` the rest `w v - y v` of `w v`. The sum over the
vertices `u > v` is taken over the support of `w`, which needs no order structure on `s.ι`
beyond its linear order. -/
theorem prod_stdSimplex_e_symm_val (x : M') (t : Convexity.StdSimplex ℝ (Fin 2)) :
    ((s.prod (stdSimplex (Fin 2))).e.symm (x, t)).val =
      Finsupp.equivFunOnFinite.symm fun p : s.ι ×ₗ Fin 2 =>
        if (ofLex p).2 = 1 then
          min ((s.e.symm x).val (ofLex p).1) (max 0 (t.weights 1 -
            ∑ u ∈ (s.e.symm x).val.support with (ofLex p).1 < u, (s.e.symm x).val u))
        else (s.e.symm x).val (ofLex p).1 -
          min ((s.e.symm x).val (ofLex p).1) (max 0 (t.weights 1 -
            ∑ u ∈ (s.e.symm x).val.support with (ofLex p).1 < u, (s.e.symm x).val u)) := by
  classical
  have := Fintype.ofFinite s.ι
  set w := (s.e.symm x).val with hw_def
  set τ := t.weights 1
  set y : s.ι → ℝ := fun v => min (w v) (max 0 (τ - ∑ u ∈ w.support with v < u, w u))
    with hy_def
  set c : s.ι ×ₗ Fin 2 →₀ ℝ := Finsupp.equivFunOnFinite.symm fun p =>
    if (ofLex p).2 = 1 then y (ofLex p).1 else w (ofLex p).1 - y (ofLex p).1 with hc_def
  have hc₁ (v : s.ι) : c (toLex (v, (1 : Fin 2))) = y v := by simp [hc_def]
  have hc₀ (v : s.ι) : c (toLex (v, (0 : Fin 2))) = w v - y v := by simp [hc_def]
  have hw₀ (v : s.ι) : 0 ≤ w v := Realization.nonneg _ _ v
  -- The part `y v` vanishes off the support of `w`.
  have hy_zero (v : s.ι) (hv : w v = 0) : y v = 0 := by
    simp only [hy_def, hv]
    exact min_eq_left (le_max_left _ _)
  have hy₀ (v : s.ι) : 0 ≤ y v := le_min (hw₀ v) (le_max_left _ _)
  have hyw (v : s.ι) : y v ≤ w v := min_le_left _ _
  have hc_nonneg (p : s.ι ×ₗ Fin 2) : 0 ≤ c p := by
    rw [← toLex_ofLex p]
    obtain ⟨v, i⟩ := ofLex p
    fin_cases i
    · simpa [hc₀] using hyw v
    · simpa [hc₁] using hy₀ v
  -- The total masses of the two factors, and of the upper vertices.
  have hw_sum : ∑ v, w v = 1 := by
    rw [← Realization.sum_eq_one _ (s.e.symm x), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have ht_sum : t.weights 0 + τ = 1 := t.total_fin_two
  have hτ₀ : 0 ≤ τ := t.nonneg 1
  have hτ₁ : τ ≤ 1 := by
    have h₀ : 0 ≤ t.weights 0 := t.nonneg 0
    linarith
  -- A sum over the support of `w` of a function that vanishes off it is a sum over all vertices.
  have hsum_supp (g : s.ι → ℝ) (hg : ∀ v, w v = 0 → g v = 0) : ∑ v ∈ w.support, g v = ∑ v, g v :=
    Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hg v (Finsupp.notMem_support_iff.mp hv)
  have hy_sum : ∑ v, y v = τ := by
    rw [← hsum_supp y hy_zero, Finset.sum_min_max_sub_sum_filter_lt (fun v _ => hw₀ v) hτ₀,
      hsum_supp w fun _ h => h, hw_sum, min_eq_left hτ₁]
  -- The two marginals of `c` are `w` and the weights of `t`.
  have hfst : Finsupp.mapDomain (fun q => (ofLex q).1) c = w := by
    rw [Finsupp.mapDomain_fintype, ← toLex.sum_comp, Fintype.sum_prod_type]
    simp only [ofLex_toLex, Fin.sum_univ_two, hc₀, hc₁, ← Finsupp.single_add, sub_add_cancel]
    exact Finsupp.univ_sum_single w
  have hsnd : Finsupp.mapDomain (fun q => (ofLex q).2) c = t.weights := by
    rw [Finsupp.mapDomain_fintype, ← toLex.sum_comp, Fintype.sum_prod_type]
    ext i
    fin_cases i
    · simp [hc₀, hc₁, Finset.sum_sub_distrib, hw_sum, hy_sum]
      linarith
    · simp [hc₁, hy_sum, τ]
  have hc_sum : c.sum (fun _ r => r) = 1 := by
    rw [← Finsupp.sum_mapDomain_index (h := fun _ r => r) (fun _ => rfl) (fun _ _ _ => rfl), hfst]
    exact Realization.sum_eq_one _ _
  -- The support of `c` is a chain for the coordinatewise order: an upper vertex `(u, 1)` and a
  -- lower vertex `(v, 0)` of it have `v ≤ u`, since above `u` the mass `τ` fills every `w v`.
  have hle (u v : s.ι) (hu : y u ≠ 0) (hv : w v - y v ≠ 0) : v ≤ u := by
    by_contra! huv
    have hus : u ∈ w.support := Finsupp.mem_support_iff.mpr fun h => hu (hy_zero u h)
    have hvs : v ∈ w.support := Finsupp.mem_support_iff.mpr fun h => hv (by rw [h, hy_zero v h,
      sub_zero])
    have hyv : y v = w v :=
      Finset.min_max_sub_sum_filter_lt_eq_of_lt (fun a _ => hw₀ a) hus hvs huv hu
    exact hv (by rw [hyv, sub_self])
  have hchain : IsChain (· ≤ ·) (↑(c.support.image ofLex) : Set (s.ι × Fin 2)) := by
    intro p hp q hq _
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    rw [Finsupp.mem_support_iff, ← toLex_ofLex a] at ha
    rw [Finsupp.mem_support_iff, ← toLex_ofLex b] at hb
    generalize ofLex a = p at ha ⊢
    generalize ofLex b = q at hb ⊢
    obtain ⟨u, i⟩ := p
    obtain ⟨v, j⟩ := q
    simp only [Prod.mk_le_mk]
    fin_cases i <;> fin_cases j
    · exact (le_total u v).imp (fun h => ⟨h, le_rfl⟩) fun h => ⟨h, le_rfl⟩
    · exact Or.inl ⟨hle v u (by simpa [hc₁] using hb) (by simpa [hc₀] using ha), by simp⟩
    · exact Or.inr ⟨hle u v (by simpa [hc₁] using ha) (by simpa [hc₀] using hb), by simp⟩
    · exact (le_total u v).imp (fun h => ⟨h, le_rfl⟩) fun h => ⟨h, le_rfl⟩
  -- So the support of `c` is a face of the staircase product: its first projection is the
  -- support of `w`, since `c` is nonnegative.
  have hne : c.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => by simp [h] at hc_sum
  have hface : c.support ∈ (s.prod (stdSimplex (Fin 2))).K := by
    rw [prod_K, ← mem_toPreAbstractSimplicialComplex, orderedProdLex_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_orderedProdLex_iff,
      PreAbstractSimplicialComplex.mem_orderedProd_iff]
    refine ⟨?_, ?_, hchain⟩
    · have h := support_mem _ (s.e.symm x)
      rw [← hw_def, ← hfst, Finsupp.support_mapDomain_of_nonneg hc_nonneg] at h
      rw [Finset.image_image]
      exact mem_toPreAbstractSimplicialComplex.mpr h
    · rw [mem_toPreAbstractSimplicialComplex, stdSimplex_K,
        TauCeti.AbstractSimplicialComplex.mem_top_iff]
      simpa using hne
  refine prod_e_symm_val_eq_of_marginals s (stdSimplex (Fin 2))
    (TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨hc_nonneg, hc_sum, hface⟩) hfst ?_
  rw [coe_stdSimplex_e_symm_apply]
  exact hsnd

/-- In the product with the standard `1`-simplex, the barycentric coordinate of `(x, t)` at the
upper vertex `(v, 1)` is the part `min (w v) (max 0 (τ - ∑ u > v, w u))` of the mass
`τ = t.weights 1` that is filled from the largest vertices downwards, where `w` is the
barycentric coordinates of `x` for `s`. -/
theorem prod_stdSimplex_e_symm_val_toLex_one (x : M')
    (t : Convexity.StdSimplex ℝ (Fin 2)) (v : s.ι) :
    ((s.prod (stdSimplex (Fin 2))).e.symm (x, t)).val (toLex (v, 1) : s.ι ×ₗ Fin 2) =
      min ((s.e.symm x).val v) (max 0 (t.weights 1 -
        ∑ u ∈ (s.e.symm x).val.support with v < u, (s.e.symm x).val u)) := by
  rw [prod_stdSimplex_e_symm_val, Finsupp.coe_equivFunOnFinite_symm, ofLex_toLex,
    ite_eq_left rfl]

/-- In the product with the standard `1`-simplex, the barycentric coordinate of `(x, t)` at the
lower vertex `(v, 0)` is what remains of `w v` after the upper vertex `(v, 1)` has taken its part
`min (w v) (max 0 (τ - ∑ u > v, w u))` of `τ = t.weights 1`, where `w` is the barycentric
coordinates of `x` for `s`. -/
theorem prod_stdSimplex_e_symm_val_toLex_zero (x : M')
    (t : Convexity.StdSimplex ℝ (Fin 2)) (v : s.ι) :
    ((s.prod (stdSimplex (Fin 2))).e.symm (x, t)).val (toLex (v, 0) : s.ι ×ₗ Fin 2) =
      (s.e.symm x).val v -
        min ((s.e.symm x).val v)
          (max 0 (t.weights 1 -
            ∑ u ∈ (s.e.symm x).val.support with v < u, (s.e.symm x).val u)) := by
  rw [prod_stdSimplex_e_symm_val, Finsupp.coe_equivFunOnFinite_symm, ofLex_toLex,
    ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]

/-- **Level `1` of a product with `Δ¹` is a subcomplex.** Let `P` be a geometric complex in the
coordinate space of `s.prod (stdSimplex (Fin 2))` with the same polyhedron as the coordinate
complex, such as a subdivision of it. The simplices of `P` whose closed simplices lie in the set
of coordinate vectors of the points `(x, single 1)` cover that set. The set is cut out of the
polyhedron of `P` by the vanishing of the total weight of the lower vertices `(v, 0)`, a linear
function that is nonnegative there, so it is an extreme subset of the polyhedron: a closed
simplex whose open simplex meets it lies in it. -/
theorem space_restrictConvexHull_range_prod_stdSimplex_coord_single_one
    {P : Geometry.SimplicialComplex ℝ ((s.prod (stdSimplex (Fin 2))).ι → ℝ)}
    (hP : P.space = (s.prod (stdSimplex (Fin 2))).K.coordComplex.space) :
    (P.restrictConvexHull (range fun x =>
        (s.prod (stdSimplex (Fin 2))).coord (x, Convexity.StdSimplex.single 1))).space =
      range fun x => (s.prod (stdSimplex (Fin 2))).coord (x, Convexity.StdSimplex.single 1) := by
  -- The normed structure of the coordinate space needs a `Fintype` instance on the vertices.
  have := Fintype.ofFinite (s.prod (stdSimplex (Fin 2))).ι
  -- Minus the total weight of the lower vertices, as a linear function of the coordinates.
  set f : ((s.prod (stdSimplex (Fin 2))).ι → ℝ) →ₗ[ℝ] ℝ :=
    -(LinearMap.proj (0 : Fin 2) ∘ₗ (marginalSnd s (stdSimplex (Fin 2))).toLinearMap) with hf_def
  -- At a point of the realization it is minus the weight at `0` of its second coordinate.
  have hf (y : Realization (s.prod (stdSimplex (Fin 2))).K) :
      f y.val = -((s.prod (stdSimplex (Fin 2))).e y).2.weights 0 := by
    have h := symm_prod_e_snd_val s (stdSimplex (Fin 2)) y
    rw [coe_stdSimplex_e_symm_apply] at h
    rw [h, hf_def, LinearMap.neg_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      marginalSnd_coe, LinearMap.proj_apply]
  have hle : ∀ z ∈ P.space, f z ≤ 0 := by
    rw [hP, space_coordComplex]
    rintro _ ⟨y, rfl⟩
    rw [hf, neg_nonpos]
    exact Convexity.StdSimplex.nonneg _ 0
  -- Level `1` is where `f` vanishes on the polyhedron of `P`.
  have hrange : (range fun x => (s.prod (stdSimplex (Fin 2))).coord
        (x, Convexity.StdSimplex.single 1)) = {z ∈ P.space | f z = 0} := by
    ext z
    rw [hP, space_coordComplex]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨_, (coord_apply _ _).symm⟩, ?_⟩
      dsimp only
      rw [coord_apply, hf, Homeomorph.apply_symm_apply]
      simp
    · rintro ⟨⟨y, rfl⟩, hy⟩
      rw [hf, neg_eq_zero, ← Convexity.StdSimplex.support_weights_eq_singleton_one_iff,
        Convexity.StdSimplex.support_weights_eq_singleton] at hy
      refine ⟨((s.prod (stdSimplex (Fin 2))).e y).1, ?_⟩
      simp only [← hy, Prod.mk.eta, coord_e_apply]
  rw [hrange]
  exact Geometry.SimplicialComplex.space_restrictConvexHull_of_isExtreme
    (f.isExtreme_setOf_eq_of_le hle)

/-- **Level `1` of a product with `Δ¹`, read in the first factor.** Let `P` subdivide the
coordinate complex of `s.prod (stdSimplex (Fin 2))`, and let `M` subdivide the subcomplex of `P`
made of the simplices lying in the set of coordinate vectors of the points `(x, single 1)`. The
first marginal, which sends the coordinate vector of `(x, single 1)` to that of `x`, is injective
on the polyhedron of `M`, and the image complex of `M` under it subdivides the coordinate complex
of `s`. -/
theorem isSubdivision_map_marginalFst
    {P M : Geometry.SimplicialComplex ℝ ((s.prod (stdSimplex (Fin 2))).ι → ℝ)}
    (hP : P.IsSubdivision (s.prod (stdSimplex (Fin 2))).K.coordComplex)
    (hM : M.IsSubdivision (P.restrictConvexHull (range fun x =>
      (s.prod (stdSimplex (Fin 2))).coord (x, Convexity.StdSimplex.single 1)))) :
    (M.map (marginalFst s (stdSimplex (Fin 2)))
      ((injOn_marginalFst_range_coord s _ _).mono
        (hM.space_eq.trans
          (space_restrictConvexHull_range_prod_stdSimplex_coord_single_one s hP.space_eq)).le)
      fun _ _ => ⟨(marginalFst s (stdSimplex (Fin 2))).toLinearMap.toAffineMap,
          fun _ _ => rfl⟩).IsSubdivision s.K.coordComplex := by
  classical
  refine ⟨?_, fun τ hτ => ?_⟩
  · -- The polyhedron of `M` is level `1`, which the first marginal carries onto the coordinate
    -- vectors of the points of `s`.
    rw [Geometry.SimplicialComplex.space_map, hM.space_eq,
      space_restrictConvexHull_range_prod_stdSimplex_coord_single_one s hP.space_eq,
      ← range_comp, ← range_coord]
    exact congrArg range (funext fun x => marginalFst_coord s _ _)
  · -- A simplex of `M` lies in a simplex of `P`, hence in a simplex `ρ` of the coordinate
    -- complex of the product, and its image lies in the image of `ρ`.
    obtain ⟨σ, hσ, hστ⟩ := Geometry.SimplicialComplex.mem_map_faces.1 hτ
    obtain ⟨σ₁, hσ₁, hσσ₁⟩ := hM.exists_convexHull_subset hσ
    obtain ⟨ρ, hρ, hσ₁ρ⟩ := hP.exists_convexHull_subset
      (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hσ₁).1
    refine ⟨_, image_marginalFst_mem_coordComplex_faces s _ hρ, ?_⟩
    have hπ : IsLinearMap ℝ (marginalFst s (stdSimplex (Fin 2))) :=
      (marginalFst s (stdSimplex (Fin 2))).toLinearMap.isLinear
    rw [← hστ, Finset.coe_image, ← hπ.image_convexHull, ← hπ.image_convexHull]
    exact image_mono (hσσ₁.trans hσ₁ρ)

end StdSimplexOne

/-! ### Subtraction, negation and addition on the triangulated circle -/

/-- Subtraction on the triangulated circle is piecewise linear for the product triangulation. -/
theorem isPLMap_addCircle_sub :
    (addCircle.prod addCircle).IsPLMap addCircle fun p => p.1 - p.2 := by
  -- The two marginals of barycentric coordinates on the product, as linear maps.
  set A₁ : (Fin 3 ×ₗ Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := marginalFst addCircle addCircle
  set A₂ : (Fin 3 ×ₗ Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := marginalSnd addCircle addCircle
  have h₁ (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
      A₁ ((addCircle.prod addCircle).coord p) = addCircle.coord p.1 :=
    marginalFst_coord ..
  have h₂ (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
      A₂ ((addCircle.prod addCircle).coord p) = addCircle.coord p.2 :=
    marginalSnd_coord ..
  -- Each factor is read through an affine lift where the corresponding coordinate is positive.
  refine isPLMap_addCircle_of_locally fun p => ?_
  obtain ⟨i, hi⟩ := addCircle.exists_coord_pos p.1
  obtain ⟨j, hj⟩ := addCircle.exists_coord_pos p.2
  refine ⟨{z | 0 < A₁ z i} ∩ {z | 0 < A₂ z j},
    (isOpen_lt continuous_const ((continuous_apply i).comp A₁.continuous)).inter
      (isOpen_lt continuous_const ((continuous_apply j).comp A₂.continuous)),
    ⟨by rwa [mem_ofPred_eq, h₁], by rwa [mem_ofPred_eq, h₂]⟩,
    fun z => addCircleLift i (A₁ z) - addCircleLift j (A₂ z), ?_, fun p' hp' => ?_⟩
  · exact (TauCeti.isPLOn_continuousAffineMap
      ((addCircleLift i).comp A₁.toContinuousAffineMap -
        (addCircleLift j).comp A₂.toContinuousAffineMap) _).congr fun z _ => by simp
  · obtain ⟨hp₁, hp₂⟩ := hp'
    rw [mem_ofPred_eq, h₁] at hp₁
    rw [mem_ofPred_eq, h₂] at hp₂
    dsimp only
    rw [h₁, h₂, AddCircle.coe_sub, coe_addCircleLift_coord hp₁,
      coe_addCircleLift_coord hp₂]

/-- Negation on the triangulated circle is piecewise linear: it is `v ↦ 0 - v`. -/
theorem isPLMap_addCircle_neg : addCircle.IsPLMap addCircle fun v : AddCircle (1 : ℝ) => -v := by
  simpa only [Function.comp_def, zero_sub, id_eq] using
    isPLMap_addCircle_sub.comp ((isPLMap_const addCircle addCircle 0).prodMk (isPLMap_id _))

/-- Addition on the triangulated circle is piecewise linear for the product triangulation: it is
`(u, v) ↦ u - (-v)`. -/
theorem isPLMap_addCircle_add :
    (addCircle.prod addCircle).IsPLMap addCircle fun p => p.1 + p.2 := by
  simpa only [Function.comp_def, sub_neg_eq_add] using isPLMap_addCircle_sub.comp
    ((isPLMap_fst addCircle addCircle).prodMk (isPLMap_addCircle_neg.comp (isPLMap_snd _ _)))

section PointwiseAddCircle

variable {M : Type u} [TopologicalSpace M] {s : OrderedTriangulation M}
  {f g : M → AddCircle (1 : ℝ)}

/-- The pointwise sum of two piecewise-linear maps into the triangulated circle is piecewise
linear. -/
theorem IsPLMap.addCircle_add (hf : s.IsPLMap addCircle f) (hg : s.IsPLMap addCircle g) :
    s.IsPLMap addCircle fun x => f x + g x :=
  isPLMap_addCircle_add.comp (hf.prodMk hg)

/-- The pointwise difference of two piecewise-linear maps into the triangulated circle is
piecewise linear. -/
theorem IsPLMap.addCircle_sub (hf : s.IsPLMap addCircle f) (hg : s.IsPLMap addCircle g) :
    s.IsPLMap addCircle fun x => f x - g x :=
  isPLMap_addCircle_sub.comp (hf.prodMk hg)

/-- The pointwise negative of a piecewise-linear map into the triangulated circle is piecewise
linear. -/
theorem IsPLMap.addCircle_neg (hf : s.IsPLMap addCircle f) :
    s.IsPLMap addCircle fun x => -f x :=
  isPLMap_addCircle_neg.comp hf

end PointwiseAddCircle

end OrderedTriangulation

end SymplecticGeometry

end
end
