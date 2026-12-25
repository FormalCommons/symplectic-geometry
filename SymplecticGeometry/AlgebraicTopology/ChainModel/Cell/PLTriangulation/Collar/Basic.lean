/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Boundary
public import SymplecticGeometry.Topology.PL.Triangulation.Prism
public import SymplecticGeometry.Topology.PL.Triangulation.Simplicial
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# Collars are simplicial on a subdivision, and split the cell

Let `c : X.BoundaryCollar` be a collar of the boundary of a cell `X` and
`T : X.BoundaryPLTriangulation` a PL triangulation of the boundary. The identity of `X.boundary`
is piecewise linear from `T.triangulation` to the boundary triangulation, so `c` is also
piecewise linear from the product of `T.triangulation` with the standard `1`-simplex
(`SymplecticGeometry.PLCell.BoundaryCollar.isPLMap_prod_stdSimplex`).

Being injective, `c` is then simplicial on a finite subdivision `P` of the coordinate complex of
that product, onto an image complex `c(P)` in the coordinate space of `X.triangulation` whose
space is the set of coordinate vectors of the points of `range c`
(`SymplecticGeometry.PLCell.BoundaryCollar.exists_isSubdivision_map_space_eq`). This is
`SymplecticGeometry.OrderedTriangulation.IsPLMap.exists_isSubdivision_map_space_eq` applied to
`c`. When the boundary is empty, `P` and `c(P)` are empty.

This is the first step of Pardon's proof of [Pardon2016, Lemma 8.7.7], which makes the collar of
a cell simplicial before the cell is split along it; the statement here is the PL form of that
step, in barycentric coordinates.

Level `1` of the collar is the polyhedron of a subcomplex of `c(P)`
(`SymplecticGeometry.PLCell.BoundaryCollar.space_restrictConvexHull_map_range_apply_single_one`):
the simplices of `c(P)` that lie in the set of coordinate vectors of the points of
`c(∂X × {1})` cover it. Level `1` of the product is the polyhedron of a subcomplex of `P`
(`OrderedTriangulation.space_restrictConvexHull_range_prod_stdSimplex_coord_single_one`),
and `Geometry.SimplicialComplex.restrictConvexHull_map` carries this to the image complex
(`SymplecticGeometry.PLCell.BoundaryCollar.restrictConvexHull_map_range_apply_single_one`).

The collar then splits the cell into two subcomplexes of a common subdivision
(`SymplecticGeometry.PLCell.BoundaryCollar.exists_isSubdivision_restrictConvexHull_range_compl`).
Take the closed rest `Q` of `X`, the complement of the image of `∂X × [0, 1)`, and cut the
coordinate complex of `X` along `c(P)` by
`Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_space_subset`. In the
subdivision `L` so obtained, the simplices lying in the coordinates of `range c` subdivide
`c(P)`, and those lying in the coordinates of `Q` cover them
(`Geometry.SimplicialComplex.space_restrictConvexHull_of_isClosed`, with level `1` as the
subcomplex of `c(P)` along which `Q` meets it). The two sets cover the polyhedron of `X` and meet
exactly in level `1`
(`SymplecticGeometry.PLCell.BoundaryCollar.range_inter_compl_image_setOf_lt_one`).
This is the step of Pardon's proof of [Pardon2016, Lemma 8.7.7] that splits the cell along the
collar.

The rest of the cell is then triangulated so that level `1` is a subcomplex subdividing that
of `c(P)` (`SymplecticGeometry.PLCell.BoundaryCollar.exists_isSubdivision_space_eq_restrict_eq`).
The simplices of `L` lying in level `1` subdivide the subcomplex of `c(P)` on level `1`
(`Geometry.SimplicialComplex.IsSubdivision.restrictConvexHull`), and form a subcomplex of the
simplices of `L` lying in `Q`. A finite subdivision of the latter that keeps them exactly
(`Geometry.SimplicialComplex.IsSubdivision.exists_finite_extension`) has them as its restriction
to level `1`, in the sense of vertices. This is the step of Pardon's proof of
[Pardon2016, Lemma 8.7.7] that makes the triangulation of the rest of the cell agree with that of
the collar along level `1`.

A subdivision `N` of the subcomplex of `c(P)` on level `1`, such as the one just obtained, is
pulled back along the collar to a subdivision of the subcomplex of `P` on level `1`
(`SymplecticGeometry.PLCell.BoundaryCollar.isSubdivision_map_invFunOn`). Level `1` of the
product lies in the polyhedron of `P`, and `F` carries it onto the coordinates of
`c(∂X × {1})` (`SymplecticGeometry.PLCell.BoundaryCollar.coord_image_range_apply_single_one`),
so `Geometry.SimplicialComplex.IsSubdivision.isSubdivision_map_invFunOn_restrictConvexHull`,
which follows the steps of the proof of Tau Ceti's
`Geometry.SimplicialComplex.IsSubdivision.existsUnique_isSubdivision_map_eq`, gives the pullback;
`Geometry.SimplicialComplex.map_map_of_leftInvOn` shows that `F` carries it back onto `N`.

Read through the coordinates of the boundary, the pullback becomes a subdivision `L₁` of the
coordinate complex of `T.triangulation`
(`SymplecticGeometry.PLCell.BoundaryCollar.exists_isSubdivision_coordComplex_map_eq`). The first
marginal sends the coordinate vector of `(x, single 1)` to that of `x`, so it is injective on
level `1`, and it carries a subdivision of the subcomplex of `P` on level `1` to a subdivision of
that coordinate complex
(`OrderedTriangulation.isSubdivision_map_marginalFst`). The inverse of the
composite map from `N` to `L₁` sends the coordinate vector of `x` to that of `c (x, single 1)`,
and carries `L₁` back onto `N`.

The prism over a retriangulation `r` of `T.triangulation`, such as one with complex `L₁`,
triangulates `∂X × Δ¹` (`OrderedTriangulation.Retriangulation.prism`). The closed embedding
`c` carries it onto `range c` (`SymplecticGeometry.PLCell.BoundaryCollar.prism`), with
triangulation homeomorphism `c` composed with that of `r.prism`. Its subcomplex at level `0`
has as polyhedron the points of the boundary, `c (x, single 0) = x`, and the restriction to it
is `T.triangulation` up to the order-preserving relabelling `prismLevelZeroOrderIso` of the
vertices, under which each point goes to itself: this is the level-`0` end of the prism,
`OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_prismLevelZeroOrderIso`, read through
`c`. The inclusion of `range c` into `X` is piecewise linear, as `c` composed with the
identity from `r.prism` to the product. When the boundary is empty, all of these are statements
about empty spaces. This is the collar's side of the triangulation of a collared cell in Pardon's
proof of [Pardon2016, Lemma 8.7.7].

At level `1`, let `G` be injective on the space of `r.complex` and affine on its closed
simplices, and let it send the coordinate vector of `x` to that of `c (x, single 1)`, as the map
that `exists_isSubdivision_coordComplex_map_eq` gives does for `r.complex = L₁`. Then the
vertex `(v, 1)` of the subcomplex at level `1` corresponds to the vertex `G v` of the image
complex `N = r.complex.map G`
(`OrderedTriangulation.Retriangulation.prismLevelOneMapOrderIso`), faces correspond to faces
(`OrderedTriangulation.Retriangulation.map_prismLevelOneMapOrderIso`), and a point of level `1`
of the moved prism has as coordinate vector in `X` the point with the same barycentric
coordinates on the corresponding vertices of `N`
(`SymplecticGeometry.PLCell.BoundaryCollar.coord_eq_linearCombination_prismLevelOneMapOrderIso`):
on the level-`1` end of the prism the comparison map is the first projection
(`OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_prismLevelOneOrderIso`), and `G` keeps
barycentric coordinates (`Geometry.SimplicialComplex.Vertex.apply_linearCombination_val`). This is
the step of Pardon's proof of [Pardon2016, Lemma 8.7.7] that matches the collar with the rest of
the cell along level `1`.

## Main definitions

* `SymplecticGeometry.PLCell.BoundaryCollar.prism`: the prism over a retriangulation of
  `T.triangulation`, moved onto `range c`.

## Main results

* `SymplecticGeometry.PLCell.BoundaryCollar.isPLMap_prod_stdSimplex`: a collar is piecewise linear
  from the product of a PL triangulation of the boundary with `Δ¹`.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_isSubdivision_map_space_eq`: a collar is
  affine on the simplices of a finite subdivision `P` of that product, with image complex `c(P)`
  on the coordinates of `range c`.
* `SymplecticGeometry.PLCell.BoundaryCollar.coord_image_range_apply_single_one`: a map that
  agrees with the collar on coordinate vectors carries the coordinate vectors of level `1` of the
  product onto those of level `1` of the collar.
* `SymplecticGeometry.PLCell.BoundaryCollar.restrictConvexHull_map_range_apply_single_one`: the
  subcomplex of `c(P)` on level `1` is the image of the subcomplex of `P` on level `1`.
* `SymplecticGeometry.PLCell.BoundaryCollar.space_restrictConvexHull_map_range_apply_single_one`:
  level `1` of the collar is the polyhedron of a subcomplex of `c(P)`.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_isSubdivision_restrictConvexHull_range_compl`:
  a finite subdivision of the coordinate complex of `X` in which the collar and the rest of `X`
  are subcomplexes, meeting in level `1`, the first subdividing `c(P)`.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_isSubdivision_space_eq_restrict_eq`: a finite
  complex `R` on the coordinates of the rest `Q` of `X` whose restriction to level `1` is a
  finite subdivision `N` of the subcomplex of `c(P)` on level `1`.
* `SymplecticGeometry.PLCell.BoundaryCollar.isSubdivision_map_invFunOn`: a subdivision of the
  subcomplex of `c(P)` on level `1` pulls back along the collar to a subdivision of the
  subcomplex of `P` on level `1`, which the collar carries back onto it.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_isSubdivision_coordComplex_map_eq`: that
  pullback, read through the coordinates of the boundary, is a subdivision `L₁` of the
  coordinate complex of `T.triangulation`, and a map that sends the coordinate vector of `x` to
  that of `c (x, single 1)` carries `L₁` onto `N`.
* `SymplecticGeometry.PLCell.BoundaryCollar.coe_prism_e_apply`: the homeomorphism of the moved
  prism, followed by the inclusion into `X`, is `c` after that of `r.prism`.
* `SymplecticGeometry.PLCell.BoundaryCollar.image_prism_e_realizationPolyhedron_prismLevel`:
  level `0` or `1` of the moved prism is that level of the collar.
* `SymplecticGeometry.PLCell.BoundaryCollar.image_prism_e_realizationPolyhedron_prismLevel_zero`,
  `SymplecticGeometry.PLCell.BoundaryCollar.coe_ofVertexEquiv_prismLevelZeroOrderIso_apply`:
  level `0` of the moved prism is the boundary, triangulated by `T.triangulation`.
* `SymplecticGeometry.PLCell.BoundaryCollar.image_prism_e_realizationPolyhedron_prismLevel_one`:
  level `1` of the moved prism is the set of points `c (x, single 1)`.
* `SymplecticGeometry.PLCell.BoundaryCollar.coord_eq_linearCombination_prismLevelOneMapOrderIso`:
  level `1` of the moved prism is the image complex `N`, point by point in barycentric
  coordinates.
* `SymplecticGeometry.PLCell.BoundaryCollar.isPLMap_prism_val`: the inclusion of `range c`
  into `X` is piecewise linear from the moved prism to `X.triangulation`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

open Set

namespace SymplecticGeometry

namespace PLCell

universe u

namespace BoundaryCollar

variable {X : PLCell.{u}}

/-- A collar of the boundary of a cell is piecewise linear from the product of any PL
triangulation of the boundary with the standard `1`-simplex. -/
theorem isPLMap_prod_stdSimplex (c : X.BoundaryCollar) (T : X.BoundaryPLTriangulation) :
    (T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).IsPLMap
      X.triangulation c := by
  simpa using c.isPLMap.comp (T.isPLMap_id_symm.prodMap (OrderedTriangulation.isPLMap_id _))

/-- **A collar is simplicial on a finite subdivision.** Let `c` be a collar of the boundary of a
cell `X` and `T` a PL triangulation of the boundary. There are a finite subdivision `P` of the
coordinate complex of the product of `T.triangulation` with the standard `1`-simplex and a map
`F` of coordinate spaces that reads `c` in barycentric coordinates, is injective on the polyhedron
of `P` and affine on each of its simplices, such that the image complex `c(P) = P.map F` in the
coordinate space of `X.triangulation` has as space the set of coordinate vectors of the points of
`range c`. -/
theorem exists_isSubdivision_map_space_eq (c : X.BoundaryCollar) (T : X.BoundaryPLTriangulation) :
    ∃ (P : Geometry.SimplicialComplex ℝ
        ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ))
      (F : ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →
        (X.triangulation.ι → ℝ))
      (hF : InjOn F P.space)
      (haff : ∀ σ ∈ P.faces, ∃ g : ((T.triangulation.prod
          (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →ᵃ[ℝ]
          (X.triangulation.ι → ℝ),
        EqOn F g (convexHull ℝ (σ : Set _))),
      P.IsSubdivision
          (T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).K.coordComplex ∧
        P.faces.Finite ∧
        (∀ p, F ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).coord p) =
          X.triangulation.coord (c p)) ∧
        (P.map F hF haff).space = X.triangulation.coord '' range c :=
  (c.isPLMap_prod_stdSimplex T).exists_isSubdivision_map_space_eq c.injective

/-- A map `F` that sends the coordinate vector of each point `p` of the product of
`T.triangulation` with the standard `1`-simplex to that of `c p` carries the coordinate vectors
of the points `(x, single 1)` onto those of the points of `c(∂X × {1})`. -/
theorem coord_image_range_apply_single_one (c : X.BoundaryCollar)
    (T : X.BoundaryPLTriangulation)
    {F : ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →
      (X.triangulation.ι → ℝ)}
    (hFc : ∀ p, F ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).coord p) =
      X.triangulation.coord (c p)) :
    (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)) =
      F '' range fun x => (T.triangulation.prod
        (OrderedTriangulation.stdSimplex (Fin 2))).coord (x, Convexity.StdSimplex.single 1) := by
  simp only [← range_comp, Function.comp_def, hFc]

/-- **Level `1` of the collar is the image of level `1` of the product.** Let `P` and `F` be as
in `exists_isSubdivision_map_space_eq`. The simplices of the image complex `c(P) = P.map F` whose
closed simplices lie in the set of coordinate vectors of the points of `c(∂X × {1})` are the
images under `F` of the simplices of `P` whose closed simplices lie in the set of coordinate
vectors, for the product of `T.triangulation` with the standard `1`-simplex, of the points
`(x, single 1)`. -/
theorem restrictConvexHull_map_range_apply_single_one (c : X.BoundaryCollar)
    (T : X.BoundaryPLTriangulation)
    {P : Geometry.SimplicialComplex ℝ
      ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ)}
    {F : ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →
      (X.triangulation.ι → ℝ)}
    (hF : InjOn F P.space)
    (haff : ∀ σ ∈ P.faces, ∃ g : ((T.triangulation.prod
        (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
      EqOn F g (convexHull ℝ (σ : Set _)))
    (hP : P.IsSubdivision
      (T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).K.coordComplex)
    (hFc : ∀ p, F ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).coord p) =
      X.triangulation.coord (c p)) :
    (P.map F hF haff).restrictConvexHull
        (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)) =
      (P.restrictConvexHull (range fun x => (T.triangulation.prod
          (OrderedTriangulation.stdSimplex (Fin 2))).coord
            (x, Convexity.StdSimplex.single 1))).map F
        (hF.mono (Geometry.SimplicialComplex.space_restrictConvexHull_subset.trans
          inter_subset_left))
        fun σ hσ => haff σ (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hσ).1 := by
  -- Level `1` of the product lies in the polyhedron of `P`.
  have hLP : (range fun x => (T.triangulation.prod
      (OrderedTriangulation.stdSimplex (Fin 2))).coord (x, Convexity.StdSimplex.single 1)) ⊆
        P.space :=
    T.triangulation.space_restrictConvexHull_range_prod_stdSimplex_coord_single_one hP.space_eq ▸
      Geometry.SimplicialComplex.space_restrictConvexHull_subset.trans inter_subset_left
  -- `F` carries it onto the coordinates of `c(∂X × {1})`.
  rw [c.coord_image_range_apply_single_one T hFc]
  exact Geometry.SimplicialComplex.restrictConvexHull_map F (by rwa [union_eq_left.2 hLP]) haff

/-- **Level `1` of the collar is a subcomplex of the image complex.** Let `P` and `F` be as in
`exists_isSubdivision_map_space_eq`: `P` subdivides the coordinate complex of the product of
`T.triangulation` with the standard `1`-simplex, `F` is injective on its polyhedron, affine on
its simplices, and reads `c` in barycentric coordinates. Then the simplices of the image complex
`c(P) = P.map F` whose closed simplices lie in the set of coordinate vectors of the points of
`c(∂X × {1})` cover that set. -/
theorem space_restrictConvexHull_map_range_apply_single_one (c : X.BoundaryCollar)
    (T : X.BoundaryPLTriangulation)
    {P : Geometry.SimplicialComplex ℝ
      ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ)}
    {F : ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →
      (X.triangulation.ι → ℝ)}
    (hF : InjOn F P.space)
    (haff : ∀ σ ∈ P.faces, ∃ g : ((T.triangulation.prod
        (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
      EqOn F g (convexHull ℝ (σ : Set _)))
    (hP : P.IsSubdivision
      (T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).K.coordComplex)
    (hFc : ∀ p, F ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).coord p) =
      X.triangulation.coord (c p)) :
    ((P.map F hF haff).restrictConvexHull
        (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1))).space =
      X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1) := by
  -- Level `1` of the product is the polyhedron of a subcomplex of `P`.
  have hL := T.triangulation.space_restrictConvexHull_range_prod_stdSimplex_coord_single_one
    hP.space_eq
  -- `c(P)` restricted to level `1` is the image of this subcomplex, so its space is level `1`.
  rw [c.restrictConvexHull_map_range_apply_single_one T hF haff hP hFc,
    Geometry.SimplicialComplex.space_map, hL, c.coord_image_range_apply_single_one T hFc]

/-- **The collar and the rest of the cell as subcomplexes.** Let `P` and `F` be as in
`exists_isSubdivision_map_space_eq`, with `P` finite. There is a finite subdivision `L` of the
coordinate complex of `X.triangulation` such that

* the simplices of `L` lying in the coordinates of `range c` subdivide `c(P) = P.map F`;
* the simplices of `L` lying in the coordinates of the rest `Q` of `X` cover them, where `Q` is
  the complement of the image of the points of parameter less than `1`;
* the coordinates of `range c` and of `Q` cover the polyhedron of the coordinate complex, and
  meet exactly in the coordinates of `c(∂X × {1})`.

We take for `Q` the complement of `c(∂X × [0, 1))` rather than the closure of the complement of
`range c`: it is closed (`BoundaryCollar.isOpen_image_setOf_lt`) and meets `range c` exactly in
level `1` (`BoundaryCollar.range_inter_compl_image_setOf_lt_one`), whereas that the closure
contains level `1` would need invariance of domain. When the boundary is empty, `range c` is
empty and `Q` is all of `X`. -/
theorem exists_isSubdivision_restrictConvexHull_range_compl (c : X.BoundaryCollar)
    (T : X.BoundaryPLTriangulation)
    {P : Geometry.SimplicialComplex ℝ
      ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ)}
    {F : ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →
      (X.triangulation.ι → ℝ)}
    (hF : InjOn F P.space)
    (haff : ∀ σ ∈ P.faces, ∃ g : ((T.triangulation.prod
        (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
      EqOn F g (convexHull ℝ (σ : Set _)))
    (hP : P.IsSubdivision
      (T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).K.coordComplex)
    (hPf : P.faces.Finite)
    (hFc : ∀ p, F ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).coord p) =
      X.triangulation.coord (c p))
    (hPc : (P.map F hF haff).space = X.triangulation.coord '' range c) :
    ∃ L : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ),
      L.IsSubdivision X.triangulation.K.coordComplex ∧ L.faces.Finite ∧
      (L.restrictConvexHull (X.triangulation.coord '' range c)).IsSubdivision (P.map F hF haff) ∧
      (L.restrictConvexHull (X.triangulation.coord ''
        (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ)).space =
          X.triangulation.coord '' (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ ∧
      X.triangulation.coord '' range c ∪
          X.triangulation.coord '' (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ =
        X.triangulation.K.coordComplex.space ∧
      X.triangulation.coord '' range c ∩
          X.triangulation.coord '' (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ =
        X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1) := by
  have := Fintype.ofFinite X.triangulation.ι
  set co := X.triangulation.coord
  set Q := (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ
  -- Level `1` is the polyhedron of a subcomplex of `c(P)`.
  have hA := c.space_restrictConvexHull_map_range_apply_single_one T hF haff hP hFc
  -- The coordinates of `range c` and of `Q` cover the polyhedron and meet in level `1`.
  have hunion : co '' range c ∪ co '' Q = X.triangulation.K.coordComplex.space := by
    rw [← image_union, c.range_union_compl_image_setOf_lt_one, image_univ,
      X.triangulation.range_coord]
  have hinter :
      co '' range c ∩ co '' Q = co '' range fun x => c (x, Convexity.StdSimplex.single 1) := by
    rw [← image_inter X.triangulation.coord_injective, c.range_inter_compl_image_setOf_lt_one]
  -- `Q` is closed, so its coordinates form a closed set.
  have hQc : IsClosed (co '' Q) :=
    X.triangulation.isClosedEmbedding_coord.isClosedMap _
      c.isClosed_compl_image_setOf_lt_one
  obtain ⟨L, hLK, hLf, hLM, hLsub⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_space_subset
      (K := X.triangulation.K.coordComplex) (M := P.map F hF haff)
      X.triangulation.K.finite_faces_coordComplex
      ((Geometry.SimplicialComplex.finite_faces_map_iff ..).2 hPf)
      (by rw [hPc, ← hunion]; exact subset_union_left)
  have hL : L.space = range co := hLK.space_eq.trans X.triangulation.range_coord.symm
  have hQL := Geometry.SimplicialComplex.space_restrictConvexHull_of_isClosed hLM
    Geometry.SimplicialComplex.restrictConvexHull_le hQc
    (by
      rw [hL, hPc]
      exact (range_sdiff_image_subset co _).trans
        (image_mono (compl_subset_compl.2 (image_subset_range _ _))))
    (by rw [hA, ← hinter]; exact inter_subset_right)
    (by rw [hA, hPc, inter_comm, hinter])
  refine ⟨L, hLK, hLf, hPc ▸ hLsub, ?_, hunion, hinter⟩
  rw [hQL, hL]
  exact inter_eq_right.2 (image_subset_range _ _)

/-- **The rest of the cell, compatible with the collar along level `1`.** Let `P` and `F` be as
in `exists_isSubdivision_map_space_eq`, with `P` finite, and let `Q` be the complement in `X` of
the image of the points of parameter less than `1`. There are finite complexes `N` and `R` in the
coordinate space of `X.triangulation` such that

* `N` subdivides the subcomplex of `c(P) = P.map F` made of the simplices lying in the set of
  coordinate vectors of the points of `c(∂X × {1})`;
* the space of `R` is the set of coordinate vectors of the points of `Q`;
* the faces of `R` whose vertices lie in the coordinates of `c(∂X × {1})` are those of `N`.

When the boundary is empty, level `1` is empty, so `N` is empty and `R` triangulates `X`. -/
theorem exists_isSubdivision_space_eq_restrict_eq (c : X.BoundaryCollar)
    (T : X.BoundaryPLTriangulation)
    {P : Geometry.SimplicialComplex ℝ
      ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ)}
    {F : ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →
      (X.triangulation.ι → ℝ)}
    (hF : InjOn F P.space)
    (haff : ∀ σ ∈ P.faces, ∃ g : ((T.triangulation.prod
        (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
      EqOn F g (convexHull ℝ (σ : Set _)))
    (hP : P.IsSubdivision
      (T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).K.coordComplex)
    (hPf : P.faces.Finite)
    (hFc : ∀ p, F ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).coord p) =
      X.triangulation.coord (c p))
    (hPc : (P.map F hF haff).space = X.triangulation.coord '' range c) :
    ∃ N R : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ),
      N.faces.Finite ∧
      N.IsSubdivision ((P.map F hF haff).restrictConvexHull
        (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1))) ∧
      R.faces.Finite ∧
      R.space = X.triangulation.coord ''
        (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ ∧
      R.restrict
        (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)) = N := by
  have := Fintype.ofFinite X.triangulation.ι
  obtain ⟨L, -, hLf, hLc, hLQ, -, hinter⟩ :=
    c.exists_isSubdivision_restrictConvexHull_range_compl T hF haff hP hPf hFc hPc
  have hA := c.space_restrictConvexHull_map_range_apply_single_one T hF haff hP hFc
  set B := X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)
  -- Level `1` lies both in the coordinates of `range c` and in those of `Q`.
  have hBC := hinter ▸ inter_subset_left
  have hBQ := hinter ▸ inter_subset_right
  -- The simplices of `L` on level `1` subdivide the subcomplex of `c(P)` on level `1`.
  have hN := hLc.restrictConvexHull
    (Geometry.SimplicialComplex.restrictConvexHull_le (K := P.map F hF haff) (B := B))
  rw [hA, Geometry.SimplicialComplex.restrictConvexHull_restrictConvexHull,
    inter_eq_right.2 hBC] at hN
  -- Extend them over the simplices of `L` lying in `Q`, keeping them as they are.
  obtain ⟨R, hR, hRB, hRf⟩ := (Geometry.SimplicialComplex.IsSubdivision.refl
      (L.restrictConvexHull B)).exists_finite_extension
    (Geometry.SimplicialComplex.restrictConvexHull_mono hBQ)
    (hLf.subset Geometry.SimplicialComplex.restrictConvexHull_le)
    (hLf.subset Geometry.SimplicialComplex.restrictConvexHull_le)
  refine ⟨L.restrictConvexHull B, R, hLf.subset Geometry.SimplicialComplex.restrictConvexHull_le,
    hN, hRf, hR.space_eq.trans hLQ, ?_⟩
  rwa [hN.space_eq, hA] at hRB

open Geometry.SimplicialComplex in
/-- **Pulling a subdivision of level `1` back along the collar.** Let `P` and `F` be as in
`exists_isSubdivision_map_space_eq`, and let `N` subdivide the subcomplex of `c(P) = P.map F`
made of the simplices lying in the set of coordinate vectors of the points of `c(∂X × {1})`. The
inverse `G` of `F` on the polyhedron of `P` is injective on the polyhedron of `N` and affine on
each of its closed simplices, and the image complex `M = N.map G`

* has finitely many faces exactly when `N` has;
* subdivides the subcomplex of `P` made of the simplices lying in the set of coordinate vectors,
  for the product of `T.triangulation` with the standard `1`-simplex, of the points
  `(x, single 1)`;
* is carried back onto `N` by `F`. -/
theorem isSubdivision_map_invFunOn (c : X.BoundaryCollar)
    (T : X.BoundaryPLTriangulation)
    {P : Geometry.SimplicialComplex ℝ
      ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ)}
    {F : ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →
      (X.triangulation.ι → ℝ)}
    (hF : InjOn F P.space)
    (haff : ∀ σ ∈ P.faces, ∃ g : ((T.triangulation.prod
        (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
      EqOn F g (convexHull ℝ (σ : Set _)))
    (hP : P.IsSubdivision
      (T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).K.coordComplex)
    (hFc : ∀ p, F ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).coord p) =
      X.triangulation.coord (c p))
    {N : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ)}
    (hN : N.IsSubdivision ((P.map F hF haff).restrictConvexHull
      (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)))) :
    ((N.map (Function.invFunOn F P.space)
        ((Function.invFunOn_injOn_image F P.space).mono (hN.space_eq.trans_subset
          ((space_mono restrictConvexHull_le).trans (space_map ..).subset)))
        (hN.simplexwise_affine_invFunOn_of_le_map restrictConvexHull_le)).faces.Finite ↔
      N.faces.Finite) ∧
    (N.map (Function.invFunOn F P.space)
        ((Function.invFunOn_injOn_image F P.space).mono (hN.space_eq.trans_subset
          ((space_mono restrictConvexHull_le).trans (space_map ..).subset)))
        (hN.simplexwise_affine_invFunOn_of_le_map restrictConvexHull_le)).IsSubdivision
      (P.restrictConvexHull (range fun x => (T.triangulation.prod
        (OrderedTriangulation.stdSimplex (Fin 2))).coord (x, Convexity.StdSimplex.single 1))) ∧
    (N.map (Function.invFunOn F P.space)
        ((Function.invFunOn_injOn_image F P.space).mono (hN.space_eq.trans_subset
          ((space_mono restrictConvexHull_le).trans (space_map ..).subset)))
        (hN.simplexwise_affine_invFunOn_of_le_map restrictConvexHull_le)).map F
      (by
        rw [space_map]
        exact ((surjOn_image F P.space).rightInvOn_invFunOn.mono (hN.space_eq.trans_subset
          ((space_mono restrictConvexHull_le).trans (space_map ..).subset))).rightInvOn_image.injOn)
      (simplexwise_affine_of_leftInvOn ((surjOn_image F P.space).rightInvOn_invFunOn.mono
        (hN.space_eq.trans_subset
          ((space_mono restrictConvexHull_le).trans (space_map ..).subset)))) =
      N := by
  refine ⟨finite_faces_map_iff, ?_,
    map_map_of_leftInvOn ((surjOn_image F P.space).rightInvOn_invFunOn.mono
      (hN.space_eq.trans_subset ((space_mono restrictConvexHull_le).trans (space_map ..).subset)))⟩
  -- Level `1` of the product lies in the polyhedron of `P`, and `F` carries it onto the
  -- coordinates of `c(∂X × {1})`, so the general pullback applies.
  have hA := T.triangulation.space_restrictConvexHull_range_prod_stdSimplex_coord_single_one
    hP.space_eq
  rw [c.coord_image_range_apply_single_one T hFc] at hN
  exact hN.isSubdivision_map_invFunOn_restrictConvexHull
    (hA ▸ space_restrictConvexHull_subset.trans inter_subset_left)

open Geometry.SimplicialComplex in
/-- **The pullback of a subdivision of level `1`, read in the boundary.** Let `P` and `F` be as
in `exists_isSubdivision_map_space_eq`, and let `N` subdivide the subcomplex of `c(P) = P.map F`
made of the simplices lying in the set of coordinate vectors of the points of `c(∂X × {1})`.
There are a complex `L₁` in the coordinate space of `T.triangulation` and a map `G` from that
space to the coordinate space of `X.triangulation`, injective on the polyhedron of `L₁` and
affine on each of its closed simplices, such that

* `L₁` has finitely many faces exactly when `N` has;
* `L₁` subdivides the coordinate complex of `T.triangulation`;
* `G` sends the coordinate vector of each point `x` of the boundary to that of
  `c (x, single 1)`;
* `G` carries `L₁` onto `N`.

Here `L₁` is the image, under the first marginal, of the pullback `M` of `N` along `F`
(`isSubdivision_map_invFunOn`), and `G` is the inverse, on the polyhedron of `N`, of the map that
carries `N` onto `L₁`. When the boundary is empty, `N` and `L₁` are empty. -/
theorem exists_isSubdivision_coordComplex_map_eq (c : X.BoundaryCollar)
    (T : X.BoundaryPLTriangulation)
    {P : Geometry.SimplicialComplex ℝ
      ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ)}
    {F : ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →
      (X.triangulation.ι → ℝ)}
    (hF : InjOn F P.space)
    (haff : ∀ σ ∈ P.faces, ∃ g : ((T.triangulation.prod
        (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
      EqOn F g (convexHull ℝ (σ : Set _)))
    (hP : P.IsSubdivision
      (T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).K.coordComplex)
    (hFc : ∀ p, F ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).coord p) =
      X.triangulation.coord (c p))
    {N : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ)}
    (hN : N.IsSubdivision ((P.map F hF haff).restrictConvexHull
      (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)))) :
    ∃ (L₁ : Geometry.SimplicialComplex ℝ (T.triangulation.ι → ℝ))
      (G : (T.triangulation.ι → ℝ) → (X.triangulation.ι → ℝ)) (hG : InjOn G L₁.space)
      (haffG : ∀ σ ∈ L₁.faces, ∃ g : (T.triangulation.ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
        EqOn G g (convexHull ℝ (σ : Set _))),
      (L₁.faces.Finite ↔ N.faces.Finite) ∧ L₁.IsSubdivision T.triangulation.K.coordComplex ∧
      (∀ x, G (T.triangulation.coord x) =
        X.triangulation.coord (c (x, Convexity.StdSimplex.single 1))) ∧
      L₁.map G hG haffG = N := by
  set π := T.triangulation.marginalFst (OrderedTriangulation.stdSimplex (Fin 2))
  -- The pullback `M` of `N` along the inverse of `F` on `|P|` subdivides level `1` of `P`.
  have hNP : N.space ⊆ F '' P.space :=
    hN.space_eq.trans_subset ((space_mono restrictConvexHull_le).trans (space_map ..).subset)
  have hHinj : InjOn (Function.invFunOn F P.space) N.space :=
    (Function.invFunOn_injOn_image F P.space).mono hNP
  have hHaff := hN.simplexwise_affine_invFunOn_of_le_map restrictConvexHull_le
  have hM := (c.isSubdivision_map_invFunOn T hF haff hP hFc hN).2.1
  -- Level `1` of the product lies in the polyhedron of `P`, and is that of `M`.
  have hA := T.triangulation.space_restrictConvexHull_range_prod_stdSimplex_coord_single_one
    hP.space_eq
  have hMA := hM.space_eq.trans hA
  -- The first marginal is injective there, so its composite with the inverse of `F` is
  -- injective on the polyhedron of `N`.
  have hπ : InjOn π (Function.invFunOn F P.space '' N.space) := by
    rw [← space_map (K := N) (hf := hHinj) (haff := hHaff), hMA]
    exact T.triangulation.injOn_marginalFst_range_coord _ _
  have hinj : InjOn (π ∘ Function.invFunOn F P.space) N.space :=
    hπ.comp hHinj (mapsTo_image _ _)
  have hπaff : ∀ σ ∈ N.faces, ∃ g : (X.triangulation.ι → ℝ) →ᵃ[ℝ] (T.triangulation.ι → ℝ),
      EqOn (π ∘ Function.invFunOn F P.space) g (convexHull ℝ (σ : Set _)) := fun σ hσ => by
    obtain ⟨g, hg⟩ := hHaff σ hσ
    exact ⟨π.toLinearMap.toAffineMap.comp g, fun x hx => congrArg π (hg hx)⟩
  refine ⟨N.map (π ∘ Function.invFunOn F P.space) hinj hπaff,
    Function.invFunOn (π ∘ Function.invFunOn F P.space) N.space, _, _, finite_faces_map_iff, ?_,
    fun x => ?_, map_map_of_leftInvOn hinj.leftInvOn_invFunOn⟩
  · -- The complex is the image of `M` under the first marginal.
    rw [← map_map (K := N) (hf := hHinj) (haff := hHaff)
      (hf₂ := (T.triangulation.injOn_marginalFst_range_coord _ _).mono
        hMA.le)
      (haff₂ := fun _ _ => ⟨π.toLinearMap.toAffineMap, fun _ _ => rfl⟩)]
    exact T.triangulation.isSubdivision_map_marginalFst hP hM
  · -- The composite sends the coordinate vector of `c (x, single 1)` to that of `x`.
    have hp : (T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).coord
        (x, Convexity.StdSimplex.single 1) ∈ P.space :=
      (hA ▸ space_restrictConvexHull_subset.trans inter_subset_left) ⟨x, rfl⟩
    have hy : X.triangulation.coord (c (x, Convexity.StdSimplex.single 1)) ∈ N.space := by
      rw [hN.space_eq, c.space_restrictConvexHull_map_range_apply_single_one T hF haff hP hFc]
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
    have hx : (π ∘ Function.invFunOn F P.space)
        (X.triangulation.coord (c (x, Convexity.StdSimplex.single 1))) =
          T.triangulation.coord x := by
      rw [Function.comp_apply, ← hFc, hF.leftInvOn_invFunOn hp,
        T.triangulation.marginalFst_coord]
    rw [← hx, hinj.leftInvOn_invFunOn hy]

/-! ### The prism over a retriangulation, moved onto the image of the collar -/

section Prism

open AbstractSimplicialComplex OrderedTriangulation

variable (c : X.BoundaryCollar) {T : X.BoundaryPLTriangulation}
  (r : T.triangulation.Retriangulation)

/-- The **prism over a retriangulation, moved onto the image of a collar.** For a collar `c` of
the boundary of `X` and a retriangulation `r` of a PL triangulation `T` of the boundary, the
ordered triangulation `r.prism` of `∂X × Δ¹` carried onto `range c` by the homeomorphism that
the closed embedding `c` gives. The body is exposed, and `implicit_reducible`, so that its vertex
type and its complex are those of `r.prism` by definition. -/
@[expose, implicit_reducible]
noncomputable def prism : OrderedTriangulation (range c) :=
  r.prism.map c.isClosedEmbedding.isEmbedding.toHomeomorph

/-- The moved prism is the transport of `r.prism` along the homeomorphism onto `range c`. -/
theorem prism_def : c.prism r = r.prism.map c.isClosedEmbedding.isEmbedding.toHomeomorph :=
  (rfl)

/-- The moved prism has the complex of `r.prism`. -/
@[simp]
theorem prism_K : (c.prism r).K = r.prism.K :=
  (rfl)

/-- The triangulation homeomorphism of the moved prism is that of `r.prism` followed by the
homeomorphism onto `range c`. -/
theorem prism_e : (c.prism r).e = r.prism.e.trans c.isClosedEmbedding.isEmbedding.toHomeomorph :=
  (rfl)

/-- The triangulation homeomorphism of the prism moved onto the image of the collar, followed by
the inclusion of `range c` into `X`, is `c` composed with the triangulation homeomorphism of
`r.prism`. -/
@[simp]
theorem coe_prism_e_apply (y : Realization (c.prism r).K) :
    ((c.prism r).e y : X) = c (r.prism.e y) := by
  rw [prism_e, Homeomorph.trans_apply, Topology.IsEmbedding.toHomeomorph_apply_coe]

/-- The inverse of the triangulation homeomorphism of the prism moved onto the image of the
collar sends `c p` where `r.prism.e` sends `p`. -/
theorem prism_e_symm_apply (p : X.boundary × Convexity.StdSimplex ℝ (Fin 2)) :
    (c.prism r).e.symm ⟨c p, mem_range_self p⟩ = r.prism.e.symm p := by
  rw [prism_e, Homeomorph.symm_trans_apply]
  exact congrArg r.prism.e.symm (c.isClosedEmbedding.isEmbedding.toHomeomorph_symm_apply p)

/-- **An end of the moved prism is that level of the collar.** At level `t = 0` or `t = 1`, the
polyhedron of the subcomplex `r.prismLevel t` of the prism moved onto the image of the collar is,
under its triangulation homeomorphism, the set of points `c (x, homeomorphI.symm t)`. -/
theorem image_prism_e_realizationPolyhedron_prismLevel {t : unitInterval} (ht : t = 0 ∨ t = 1) :
    (c.prism r).e '' realizationPolyhedron (c.prism r).K (r.prismLevel t) =
      Subtype.val ⁻¹' range fun x => c (x, Convexity.StdSimplex.homeomorphI.symm t) := by
  refine (r.prism.image_map_e_realizationPolyhedron (P := r.prismLevel t) _).trans ?_
  rw [r.image_e_realizationPolyhedron_prismLevel ht]
  ext z
  obtain ⟨p, rfl⟩ := c.isClosedEmbedding.isEmbedding.toHomeomorph.surjective z
  rw [(Homeomorph.injective _).mem_set_image, mem_ofPred_eq, mem_preimage,
    Topology.IsEmbedding.toHomeomorph_apply_coe]
  refine ⟨fun hp => ⟨p.1, by rw [← hp]⟩, fun ⟨x, hx⟩ => ?_⟩
  exact (congrArg Prod.snd (c.injective hx)).symm

/-- **Level `0` of the moved prism is the boundary.** The polyhedron of the subcomplex
`r.prismLevel 0` of the prism moved onto the image of the collar is, under its triangulation
homeomorphism, the set of points of `range c` that lie in the boundary of `X`: the points
`c (x, single 0) = x`. -/
theorem image_prism_e_realizationPolyhedron_prismLevel_zero :
    (c.prism r).e '' realizationPolyhedron (c.prism r).K (r.prismLevel 0) =
      Subtype.val ⁻¹' X.boundary := by
  simpa [c.apply_single_zero] using
    c.image_prism_e_realizationPolyhedron_prismLevel r (t := 0) (Or.inl rfl)

/-- **Level `1` of the moved prism is level `1` of the collar.** The polyhedron of the subcomplex
`r.prismLevel 1` of the prism moved onto the image of the collar is, under its triangulation
homeomorphism, the set of points `c (x, single 1)`. -/
theorem image_prism_e_realizationPolyhedron_prismLevel_one :
    (c.prism r).e '' realizationPolyhedron (c.prism r).K (r.prismLevel 1) =
      Subtype.val ⁻¹' range fun x => c (x, Convexity.StdSimplex.single 1) := by
  simpa using c.image_prism_e_realizationPolyhedron_prismLevel r (t := 1) (Or.inr rfl)

/-- **Level `0` of the moved prism is `T`.** The piecewise-linear homeomorphism given by the
order isomorphism `prismLevelZeroOrderIso`, from the restriction of the prism moved onto the
image of the collar to its subcomplex at level `0` to `T.triangulation`, sends each point to
itself, a point of the boundary. -/
theorem coe_ofVertexEquiv_prismLevelZeroOrderIso_apply {A : Set (range c)}
    (hA : A = (c.prism r).e '' realizationPolyhedron (c.prism r).K (r.prismLevel 0)) (z : A) :
    ((PLHomeomorph.ofVertexEquiv
        (s := (c.prism r).restrict (r.prismLevel 0) (r.prismLevel_le 0) A hA)
        (t := T.triangulation) r.prismLevelZeroOrderIso.toEquiv r.map_prismLevelZeroOrderIso z :
          X.boundary) : X) = ((z : range c) : X) := by
  set h := c.isClosedEmbedding.isEmbedding.toHomeomorph
  have hw : h.symm z ∈ r.prism.e '' realizationPolyhedron r.prism.K (r.prismLevel 0) :=
    (r.prism.mem_iff_map_mem (P := r.prismLevel 0) rfl h hA _).mpr
      (by rw [h.apply_symm_apply]; exact z.property)
  rw [r.prism.ofVertexEquiv_map_restrict_apply (r.prismLevel_le 0) rfl h hA,
    r.coe_ofVertexEquiv_prismLevelZeroOrderIso rfl]
  have h0 : (h.symm z).2 = Convexity.StdSimplex.single 0 :=
    (Set.ext_iff.mp r.image_e_realizationPolyhedron_prismLevel_zero _).mp hw
  conv_rhs => rw [← h.apply_symm_apply z, Topology.IsEmbedding.toHomeomorph_apply_coe,
    ← Prod.mk.eta (p := h.symm z), h0, c.apply_single_zero]

/-- **Level `1` of the moved prism is `N`, point by point.** Let `G` be injective on the space of
`r.complex` and affine on each of its closed simplices, let it send the coordinate vector of each
point `x` of the boundary to that of `c (x, single 1)`, and let `N` be the image complex
`r.complex.map G`. Then a point `z` of the polyhedron of the subcomplex `r.prismLevel 1` of the
prism moved onto the image of the collar has as coordinate vector in `X.triangulation` the point
of the coordinate space with the barycentric coordinates of `z` in the restriction to that
subcomplex, put on the corresponding vertices of `N` along `prismLevelOneMapOrderIso`. -/
theorem coord_eq_linearCombination_prismLevelOneMapOrderIso
    {G : (T.triangulation.ι → ℝ) → (X.triangulation.ι → ℝ)} {hG : InjOn G r.complex.space}
    {haffG : ∀ σ ∈ r.complex.faces, ∃ g : (T.triangulation.ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
      EqOn G g (convexHull ℝ (σ : Set _))}
    {N : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ)}
    (hGN : r.complex.map G hG haffG = N)
    (hGc : ∀ x, G (T.triangulation.coord x) =
      X.triangulation.coord (c (x, Convexity.StdSimplex.single 1)))
    {A : Set (range c)}
    (hA : A = (c.prism r).e '' realizationPolyhedron (c.prism r).K (r.prismLevel 1)) (z : A) :
    X.triangulation.coord ((z : range c) : X) =
      Finsupp.linearCombination ℝ Geometry.SimplicialComplex.Vertex.val
        (Finsupp.mapDomain (r.prismLevelOneMapOrderIso hGN)
          (((c.prism r).restrict (r.prismLevel 1) (r.prismLevel_le 1) A hA).e.symm z).val) := by
  set h := c.isClosedEmbedding.isEmbedding.toHomeomorph
  set w := ((c.prism r).restrict (r.prismLevel 1) (r.prismLevel_le 1) A hA).e.symm z
  -- The point of `∂X × Δ¹` over `z` lies on level `1` of `r.prism`.
  have hw : h.symm z ∈ r.prism.e '' realizationPolyhedron r.prism.K (r.prismLevel 1) :=
    (r.prism.mem_iff_map_mem (P := r.prismLevel 1) rfl h hA _).mpr
      (by rw [h.apply_symm_apply]; exact z.property)
  have h1 : (h.symm z).2 = Convexity.StdSimplex.single 1 :=
    (Set.ext_iff.mp r.image_e_realizationPolyhedron_prismLevel_one _).mp hw
  -- Its first coordinate has, in `r`, the barycentric coordinates `w` moved to the vertices of `r`.
  set Φ := PLHomeomorph.ofVertexEquiv
    (s := (c.prism r).restrict (r.prismLevel 1) (r.prismLevel_le 1) A hA)
    (t := r.toOrderedTriangulation) r.prismLevelOneOrderIso.toEquiv r.map_prismLevelOneOrderIso
  have hΦ : Φ z = (h.symm z).1 := by
    rw [r.prism.ofVertexEquiv_map_restrict_apply (r.prismLevel_le 1) rfl h hA,
      r.coe_ofVertexEquiv_prismLevelOneOrderIso rfl]
  set y := r.toOrderedTriangulation.e.symm (Φ z)
  have hy : y.val = Finsupp.mapDomain r.prismLevelOneOrderIso w.val :=
    PLHomeomorph.e_symm_ofVertexEquiv_apply_val _ _ _
  -- The coordinate vector of the first coordinate in `T` is the point with these coordinates.
  have hT : T.triangulation.coord (h.symm z).1 =
      Finsupp.linearCombination ℝ Geometry.SimplicialComplex.Vertex.val y.val := by
    rw [← hΦ, ← r.toOrderedTriangulation.e.apply_symm_apply (Φ z),
      r.coord_toOrderedTriangulation_e_apply,
      Geometry.SimplicialComplex.Vertex.realizationToAmbient_realizationHomeomorph]
  -- `G` carries it to the coordinate vector of `z`, and keeps barycentric coordinates.
  have hz : ((z : range c) : X) = c ((h.symm z).1, Convexity.StdSimplex.single 1) := by
    conv_lhs => rw [← h.apply_symm_apply (z : range c)]
    rw [Topology.IsEmbedding.toHomeomorph_apply_coe, ← h1]
  subst hGN
  rw [hz, ← hGc, hT,
    Geometry.SimplicialComplex.Vertex.apply_linearCombination_val (hf := hG) (haff := haffG) y, hy,
    ← Finsupp.mapDomain_comp]
  exact congrArg _ (congrArg (Finsupp.mapDomain · _) (funext fun p =>
    Geometry.SimplicialComplex.Vertex.ext (by simp)))

/-- **The moved prism is piecewise linear into `X`.** The inclusion of the image of the collar
into `X` is piecewise linear from the prism moved onto the image of the collar to the
triangulation of `X`: it is `c` read through the transport, and `c` is piecewise linear from the
product of `T.triangulation` with `Δ¹`, which the identity of `∂X × Δ¹` reaches piecewise linearly
from `r.prism`. -/
theorem isPLMap_prism_val : (c.prism r).IsPLMap X.triangulation Subtype.val := by
  rw [prism_def, isPLMap_map_left_iff,
    show Subtype.val ∘ c.isClosedEmbedding.isEmbedding.toHomeomorph = c from
      funext (Topology.IsEmbedding.toHomeomorph_apply_coe _)]
  exact (c.isPLMap_prod_stdSimplex T).comp r.isPLMap_id_prism

end Prism

end BoundaryCollar

end PLCell

end SymplecticGeometry

end
