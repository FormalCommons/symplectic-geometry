/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Boundary
public import SymplecticGeometry.Topology.PL.Triangulation.Prod
public import SymplecticGeometry.Topology.PL.Triangulation.Simplicial
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Restrict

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
(`OrderedTriangulation.space_restrictConvexHull_range_prod_stdSimplex_e_symm_single_one`),
and `Geometry.SimplicialComplex.restrictConvexHull_map` carries this to the image complex.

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

## Main results

* `SymplecticGeometry.PLCell.BoundaryCollar.isPLMap_prod_stdSimplex`: a collar is piecewise linear
  from the product of a PL triangulation of the boundary with `Δ¹`.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_isSubdivision_map_space_eq`: a collar is
  affine on the simplices of a finite subdivision `P` of that product, with image complex `c(P)`
  on the coordinates of `range c`.
* `SymplecticGeometry.PLCell.BoundaryCollar.space_restrictConvexHull_map_range_apply_single_one`:
  level `1` of the collar is the polyhedron of a subcomplex of `c(P)`.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_isSubdivision_restrictConvexHull_range_compl`:
  a finite subdivision of the coordinate complex of `X` in which the collar and the rest of `X`
  are subcomplexes, meeting in level `1`, the first subdividing `c(P)`.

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
        (∀ p, F ((T.triangulation.prod
          (OrderedTriangulation.stdSimplex (Fin 2))).e.symm p).val =
            (X.triangulation.e.symm (c p)).val) ∧
        (P.map F hF haff).space =
          range fun p => ((X.triangulation.e.symm (c p)).val : X.triangulation.ι → ℝ) :=
  (c.isPLMap_prod_stdSimplex T).exists_isSubdivision_map_space_eq c.injective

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
    (hFc : ∀ p, F ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).e.symm p).val =
      (X.triangulation.e.symm (c p)).val) :
    ((P.map F hF haff).restrictConvexHull (range fun x =>
        ((X.triangulation.e.symm (c (x, Convexity.StdSimplex.single 1))).val :
          X.triangulation.ι → ℝ))).space =
      range fun x => ((X.triangulation.e.symm (c (x, Convexity.StdSimplex.single 1))).val :
        X.triangulation.ι → ℝ) := by
  -- Level `1` of the product is the polyhedron of a subcomplex of `P`.
  have hL := T.triangulation.space_restrictConvexHull_range_prod_stdSimplex_e_symm_single_one
    hP.space_eq
  have hLP : (range fun x => (((T.triangulation.prod
      (OrderedTriangulation.stdSimplex (Fin 2))).e.symm
        (x, Convexity.StdSimplex.single 1)).val : _ → ℝ)) ⊆ P.space :=
    hL ▸ Geometry.SimplicialComplex.space_restrictConvexHull_subset.trans inter_subset_left
  -- `F` carries it onto the coordinates of `c(∂X × {1})`.
  have hB : (range fun x => ((X.triangulation.e.symm (c (x, Convexity.StdSimplex.single 1))).val :
      X.triangulation.ι → ℝ)) = F '' range fun x =>
        (((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).e.symm
          (x, Convexity.StdSimplex.single 1)).val : _ → ℝ) := by
    rw [← range_comp]
    exact congrArg range (funext fun x => (hFc _).symm)
  rw [hB, Geometry.SimplicialComplex.restrictConvexHull_map F (by rwa [union_eq_left.2 hLP]) haff,
    Geometry.SimplicialComplex.space_map, hL]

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
    (hFc : ∀ p, F ((T.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).e.symm p).val =
      (X.triangulation.e.symm (c p)).val)
    (hPc : (P.map F hF haff).space =
      range fun p => ((X.triangulation.e.symm (c p)).val : X.triangulation.ι → ℝ)) :
    ∃ L : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ),
      L.IsSubdivision X.triangulation.K.coordComplex ∧ L.faces.Finite ∧
      (L.restrictConvexHull (range fun p =>
        ((X.triangulation.e.symm (c p)).val : X.triangulation.ι → ℝ))).IsSubdivision
          (P.map F hF haff) ∧
      (L.restrictConvexHull ((fun z => ((X.triangulation.e.symm z).val : X.triangulation.ι → ℝ)) ''
        (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ)).space =
          (fun z => ((X.triangulation.e.symm z).val : X.triangulation.ι → ℝ)) ''
            (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ ∧
      (range fun p => ((X.triangulation.e.symm (c p)).val : X.triangulation.ι → ℝ)) ∪
          (fun z => ((X.triangulation.e.symm z).val : X.triangulation.ι → ℝ)) ''
            (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ =
        X.triangulation.K.coordComplex.space ∧
      (range fun p => ((X.triangulation.e.symm (c p)).val : X.triangulation.ι → ℝ)) ∩
          (fun z => ((X.triangulation.e.symm z).val : X.triangulation.ι → ℝ)) ''
            (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ =
        range fun x => ((X.triangulation.e.symm (c (x, Convexity.StdSimplex.single 1))).val :
          X.triangulation.ι → ℝ) := by
  -- Level `1` is the polyhedron of a subcomplex of `c(P)`.
  have hA := c.space_restrictConvexHull_map_range_apply_single_one T hF haff hP hFc
  have := Fintype.ofFinite X.triangulation.ι
  set co : X → (X.triangulation.ι → ℝ) := fun z => (X.triangulation.e.symm z).val
  set Q := (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ
  have hco_inj : Function.Injective co := fun a b h =>
    X.triangulation.e.symm.injective (Subtype.ext (DFunLike.coe_injective h))
  have hrange : range co = X.triangulation.K.coordComplex.space := by
    rw [AbstractSimplicialComplex.space_coordComplex]
    exact X.triangulation.e.symm.surjective.range_comp fun y => (y.val : X.triangulation.ι → ℝ)
  have hC : (range fun p => co (c p)) = co '' range c := range_comp co c
  -- The coordinates of `range c` and of `Q` cover the polyhedron and meet in level `1`.
  have hunion : co '' range c ∪ co '' Q = range co := by
    rw [← image_union, ← image_univ (f := co)]
    refine congrArg _ (eq_univ_of_forall fun z => ?_)
    by_cases hz : z ∈ range c
    exacts [Or.inl hz, Or.inr fun ⟨q, _, hq⟩ => hz ⟨q, hq⟩]
  have hinter :
      co '' range c ∩ co '' Q = range fun x => co (c (x, Convexity.StdSimplex.single 1)) := by
    rw [← image_inter hco_inj, c.range_inter_compl_image_setOf_lt_one]
    exact (range_comp co _).symm
  -- `Q` is closed in the compact space `X`, so its coordinates form a closed set.
  have hQc : IsClosed (co '' Q) := by
    have := X.triangulation.compactSpace
    exact ((c.isOpen_image_setOf_lt le_rfl).isClosed_compl.isCompact.image
      ((AbstractSimplicialComplex.continuous_realization_coe _).comp
        X.triangulation.e.symm.continuous)).isClosed
  obtain ⟨L, hLK, hLf, hLM, hLsub⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_space_subset
      (K := X.triangulation.K.coordComplex) (M := P.map F hF haff)
      X.triangulation.K.finite_faces_coordComplex
      ((Geometry.SimplicialComplex.finite_faces_map_iff ..).2 hPf)
      (by rw [hPc, hC, ← hrange, ← hunion]; exact subset_union_left)
  have hL : L.space = range co := hLK.space_eq.trans hrange.symm
  have hQL := Geometry.SimplicialComplex.space_restrictConvexHull_of_isClosed hLM
    Geometry.SimplicialComplex.restrictConvexHull_le hQc
    (by
      rw [hL, hPc, hC]
      rintro _ ⟨⟨z, rfl⟩, hz⟩
      exact ⟨z, fun ⟨q, _, hq⟩ => hz ⟨z, ⟨q, hq⟩, rfl⟩, rfl⟩)
    (by rw [hA, ← hinter]; exact inter_subset_right)
    (by rw [hA, hPc, hC, inter_comm, hinter])
  refine ⟨L, hLK, hLf, hPc ▸ hLsub, ?_, by rw [hC, hunion, hrange], by rw [hC, hinter]⟩
  rw [hQL, hL]
  exact inter_eq_right.2 (image_subset_range _ _)

end BoundaryCollar

end PLCell

end SymplecticGeometry

end
