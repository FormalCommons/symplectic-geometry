/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Basic
public import SymplecticGeometry.Geometry.Convex.ConvexSpace.BoundaryCollar

/-!
# The standard simplices are collared

Let `ι` be a nonempty finite linear order with `N` elements. The map
`κ = Convexity.StdSimplex.boundaryCollar : Δ × Δ¹ → Δ` moves the mass `τ = t.weights 1`, taken
from the weights of `x` from the largest vertex downwards, half of the way to the barycenter `b`.
Read in the barycentric coordinates of the staircase product triangulation of `Δ × Δ¹`
(`SymplecticGeometry.OrderedTriangulation.prod_stdSimplex_e_symm_val`), whose upper vertex
`(v, 1)` gets exactly that mass taken at `v`, the map `κ` is the linear map that sends the vertex
`(v, 0)` to `v` and the vertex `(v, 1)` to `v / 2 + b / 2`. So it is piecewise linear
(`Convexity.StdSimplex.isPLMap_boundaryCollar`).

The boundary of the cell `SymplecticGeometry.PLCell.stdSimplex ι`, the union of its proper closed
strata, is the set `Convexity.StdSimplex.boundary ι` of points with some zero weight
(`SymplecticGeometry.PLCell.boundary_stdSimplex`). Restricted to it, `κ` is piecewise linear for
the product of the boundary triangulation with `Δ¹`, as the inclusion of the boundary is, and it
is injective and a topological collar on `∂Δ × [0, 1)` by
`Convexity.StdSimplex.injective_boundaryCollar` and `Convexity.StdSimplex.isCollar_boundaryCollar`.
This is the collar `SymplecticGeometry.PLCell.stdSimplexBoundaryCollar` of the boundary of the
standard simplex.

Every face of a standard simplex is isomorphic to a standard simplex
(`SymplecticGeometry.PLCell.stdSimplexFaceIso`), and collars are carried along isomorphisms of
cells (`SymplecticGeometry.PLCell.Iso.nonempty_boundaryCollar_iff`). So the standard simplices
are collared (`SymplecticGeometry.PLCell.isCollared_stdSimplex`,
`SymplecticGeometry.PLCell.isCollared_simplex`): for them, the collaring theorem of PL topology
[RourkeSanderson1972, Chapter 2] holds with an explicit collar.

## Main definitions

* `SymplecticGeometry.PLCell.stdSimplexBoundaryCollar`: the collar of the boundary of the
  standard simplex.

## Main results

* `Convexity.StdSimplex.isPLMap_boundaryCollar`: the map `κ` is piecewise linear.
* `SymplecticGeometry.PLCell.boundary_stdSimplex`: the boundary of the standard simplex is the set
  of its points with some zero weight.
* `SymplecticGeometry.PLCell.isCollared_stdSimplex`, `SymplecticGeometry.PLCell.isCollared_simplex`:
  the standard simplices are collared.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open CategoryTheory Set

universe u

namespace Convexity.StdSimplex

open SymplecticGeometry

variable {ι : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- **The collar of the boundary of the standard simplex is piecewise linear** for the staircase
product of the triangulations of `Δ` and `Δ¹`: in barycentric coordinates it is the linear map that
sends the vertex `(v, 0)` to `v` and the vertex `(v, 1)` to the midpoint of `v` and the
barycenter. -/
theorem isPLMap_boundaryCollar :
    ((OrderedTriangulation.stdSimplex ι).prod (OrderedTriangulation.stdSimplex (Fin 2))).IsPLMap
      (OrderedTriangulation.stdSimplex ι) boundaryCollar := by
  have : Finite ((OrderedTriangulation.stdSimplex ι).ι ×ₗ Fin 2) :=
    inferInstanceAs (Finite (ι × Fin 2))
  -- The linear map of coordinates: `(v, 0) ↦ v` and `(v, 1) ↦ v / 2 + b / 2`.
  obtain ⟨F, hF⟩ : ∃ F : ((OrderedTriangulation.stdSimplex ι).ι ×ₗ Fin 2 → ℝ) →L[ℝ] (ι → ℝ),
      ∀ c v, F c v = c (toLex (v, 0)) + c (toLex (v, 1)) / 2 +
        (∑ u : ι, c (toLex (u, 1))) / (2 * Fintype.card ι) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun c v => c (toLex (v, 0)) + c (toLex (v, 1)) / 2 +
          (∑ u : ι, c (toLex (u, 1))) / (2 * Fintype.card ι)
        map_add' := fun c d => by
          ext v
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          ring
        map_smul' := fun a c => by
          ext v
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
          ring }, fun _ _ => by
        rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]⟩
  refine OrderedTriangulation.isPLMap_iff.mpr
    ⟨F, TauCeti.isPLOn_continuousAffineMap F.toContinuousAffineMap _, fun y => ?_⟩
  obtain ⟨⟨x, t⟩, rfl⟩ : ∃ p, ((OrderedTriangulation.stdSimplex ι).prod
      (OrderedTriangulation.stdSimplex (Fin 2))).e.symm p = y :=
    ⟨_, Homeomorph.symm_apply_apply _ _⟩
  -- The coordinate of `(x, t)` at the upper vertex `(u, 1)` is the mass `collarUpperWeight` taken
  -- at `u`: the sum over the vertices above `u` in the support of the weights of `x` is the sum
  -- over all vertices above `u`.
  have h1 (u : ι) := (OrderedTriangulation.prod_stdSimplex_e_symm_val_toLex_one
      (OrderedTriangulation.stdSimplex ι) x t u).trans <|
    show _ = collarUpperWeight (ι := ι) (t.weights 1) x.weights u by
      rw [OrderedTriangulation.coe_stdSimplex_e_symm_apply, collarUpperWeight_def]
      congr 3
      refine Finset.sum_subset (fun w hw => ?_) fun w hw hw' => ?_
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ (α := ι) w, (Finset.mem_filter.mp hw).2⟩
      · exact Finsupp.notMem_support_iff.mp fun h =>
          hw' (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hw).2⟩)
  have h0 (v : ι) := (OrderedTriangulation.prod_stdSimplex_e_symm_val_toLex_zero
      (OrderedTriangulation.stdSimplex ι) x t v).trans <|
    show _ = x.weights v - collarUpperWeight (t.weights 1) x.weights v by
      rw [← h1, OrderedTriangulation.prod_stdSimplex_e_symm_val_toLex_one,
        OrderedTriangulation.coe_stdSimplex_e_symm_apply]
  have ht0 : 0 ≤ t.weights 0 := t.nonneg 0
  have ht1 : 0 ≤ t.weights 1 := t.nonneg 1
  have hsum : ∑ u, collarUpperWeight (t.weights 1) x.weights u = t.weights 1 := by
    rw [sum_collarUpperWeight_of_isUpperSet ht1 x.nonneg
      (by rw [Finset.coe_univ]; exact isUpperSet_univ), total_of_fintype, min_eq_left]
    linarith [t.total_fin_two]
  rw [Homeomorph.apply_symm_apply, OrderedTriangulation.coord_apply,
    OrderedTriangulation.coe_stdSimplex_e_symm_apply]
  ext v
  rw [hF, h0, h1, weights_boundaryCollar_apply (ι := ι), collarWeight_def (ι := ι)]
  simp only [h1, hsum]
  ring
end Convexity.StdSimplex

namespace SymplecticGeometry

namespace PLCell

variable {ι : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- The boundary of the standard simplex, the union of its proper closed strata, is the set of
its points with some zero weight. -/
theorem boundary_stdSimplex : (stdSimplex ι).boundary = Convexity.StdSimplex.boundary ι := by
  ext x
  rw [mem_boundary_iff, Ne, stdSimplex_stratum_eq_iff, coe_top_stdSimplex,
    Finset.eq_univ_iff_forall, Convexity.StdSimplex.mem_boundary_iff]
  simp only [Finsupp.mem_support_iff, not_forall, not_not]

variable (ι) in
/-- **The collar of the boundary of the standard simplex**: the map
`Convexity.StdSimplex.boundaryCollar`, which moves the mass `t.weights 1` of a point of the
boundary, taken from its largest vertices downwards, half of the way to the barycenter. -/
def stdSimplexBoundaryCollar : (stdSimplex ι).BoundaryCollar where
  toFun p := Convexity.StdSimplex.boundaryCollar (p.1.val, p.2)
  isPLMap' := Convexity.StdSimplex.isPLMap_boundaryCollar.comp
    ((stdSimplex ι).isPLMap_boundary_val.prodMap (OrderedTriangulation.isPLMap_id _))
  injective' p q h := by
    have hb (x : (stdSimplex ι).boundary) : x.val ∈ Convexity.StdSimplex.boundary ι :=
      boundary_stdSimplex (ι := ι) ▸ x.property
    have := Convexity.StdSimplex.injective_boundaryCollar (ι := ι)
      (a₁ := (⟨p.1.val, hb p.1⟩, p.2)) (a₂ := (⟨q.1.val, hb q.1⟩, q.2)) h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  isCollar' := by
    -- The boundary of the cell is `Convexity.StdSimplex.boundary ι`, as a set of points.
    have key : ∀ B : Set (Convexity.StdSimplex ℝ ι), B = Convexity.StdSimplex.boundary ι →
        TauCeti.IsCollar (Subtype.val : B → Convexity.StdSimplex ℝ ι) fun p =>
          Convexity.StdSimplex.boundaryCollar (p.1.val, Convexity.StdSimplex.homeomorphI.symm
            (inclusion Ico_subset_Icc_self p.2)) := by
      rintro _ rfl
      exact Convexity.StdSimplex.isCollar_boundaryCollar
    exact key _ boundary_stdSimplex

/-- The collar of the boundary of the standard simplex maps `(x, t)` to
`Convexity.StdSimplex.boundaryCollar (x, t)`. -/
@[simp]
theorem stdSimplexBoundaryCollar_apply
    (p : (stdSimplex ι).boundary × Convexity.StdSimplex ℝ (Fin 2)) :
    stdSimplexBoundaryCollar ι p = Convexity.StdSimplex.boundaryCollar (p.1.val, p.2) :=
  (rfl)

variable (ι) in
/-- **The standard simplex on a nonempty finite linear order is collared**: each of its faces is
isomorphic to a standard simplex, whose boundary has the collar `stdSimplexBoundaryCollar`. -/
theorem isCollared_stdSimplex : (stdSimplex ι).IsCollared := isCollared_iff.mpr fun V =>
  (Iso.nonempty_boundaryCollar_iff (stdSimplexFaceIso V)).mpr ⟨stdSimplexBoundaryCollar V.val⟩

/-- **The standard `n`-simplex is collared.** -/
theorem isCollared_simplex (n : ℕ) : (simplex.{u} n).IsCollared :=
  isCollared_stdSimplex _

end PLCell

end SymplecticGeometry

end
