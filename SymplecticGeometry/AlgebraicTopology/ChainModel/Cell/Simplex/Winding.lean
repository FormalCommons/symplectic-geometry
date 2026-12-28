/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import SymplecticGeometry.Topology.PL.Triangulation.Circle
public import Mathlib.Topology.ContinuousMap.Defs
import SymplecticGeometry.Topology.PL.Triangulation.StdSimplex

/-!
# Piecewise-linear maps of the standard `1`-simplex to the circle of a given winding number

For an integer `d`, the map `SymplecticGeometry.PLCell.winding d` from the standard `1`-simplex
`PLCell.simplex 1` to the circle `AddCircle 1` sends a point with weight `t` on the second vertex
to the class of `d * t`. It is piecewise linear for the triangulation of the simplex and the
triangulation `OrderedTriangulation.addCircle` of the circle, and sends both vertices to `0`. Its
lift `SymplecticGeometry.PLCell.windingLift d`, the continuous real function `t ↦ d * t`, starts
at `0` at the first vertex and ends at `d` at the second, so the loop that `winding d` traces
winds `d` times around the circle.

Such maps change the winding of a circle-valued map on the boundary of a `2`-simplex by a
prescribed integer along one edge, while keeping it piecewise linear and fixed at the vertices.

## Main definitions

* `SymplecticGeometry.PLCell.windingLift d`: the continuous map `t ↦ d * t` from the standard
  `1`-simplex to `ℝ`, `t` being the weight of the second vertex.
* `SymplecticGeometry.PLCell.winding d`: its image in the circle `AddCircle 1`.

## Main results

* `SymplecticGeometry.PLCell.isPLMap_winding`: `winding d` is piecewise linear.
* `SymplecticGeometry.PLCell.winding_single_zero`, `SymplecticGeometry.PLCell.winding_single_one`:
  it sends both vertices to `0`.
* `SymplecticGeometry.PLCell.windingLift_single_zero`,
  `SymplecticGeometry.PLCell.windingLift_single_one`: its lift `windingLift d` runs from `0` to
  `d`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

namespace PLCell

universe u

/-- The linear form `z ↦ d * z 1` on the coordinate space of the standard `1`-simplex. -/
private def windingForm (d : ℤ) : (ULift.{u} (Fin 2) → ℝ) →ᴬ[ℝ] ℝ :=
  ((d : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ULift.{u} (Fin 2) => ℝ)
    (ULift.up 1)).toContinuousAffineMap

private theorem windingForm_apply (d : ℤ) (z : ULift.{u} (Fin 2) → ℝ) :
    windingForm d z = d * z (ULift.up 1) := by
  simp [windingForm]

/-- The lift to `ℝ` of the winding map of degree `d` on the standard `1`-simplex: the continuous
map `t ↦ d * t`, where `t` is the weight of a point on the second vertex. -/
def windingLift (d : ℤ) : C(simplex.{u} 1, ℝ) where
  toFun x := d * Convexity.StdSimplex.weights x (ULift.up 1)
  continuous_toFun := by
    have h : (fun x : simplex.{u} 1 => (d : ℝ) * Convexity.StdSimplex.weights x (ULift.up 1)) =
        windingForm d ∘ (simplex.{u} 1).triangulation.coord := by
      ext x
      dsimp only [simplex_triangulation]
      rw [Function.comp_apply, windingForm_apply, OrderedTriangulation.stdSimplex_coord_apply]
    rw [h]
    exact (windingForm d).continuous.comp (simplex.{u} 1).triangulation.continuous_coord

/-- `windingLift d` multiplies the weight of the second vertex by `d`. -/
@[simp]
theorem windingLift_apply (d : ℤ) (x : simplex.{u} 1) :
    windingLift d x = d * Convexity.StdSimplex.weights x (ULift.up 1) :=
  (rfl)

/-- `windingLift d` is `0` at the first vertex of the standard `1`-simplex. -/
theorem windingLift_single_zero (d : ℤ) :
    windingLift d (Convexity.StdSimplex.single (ULift.up 0) : simplex.{u} 1) = 0 := by
  simp

/-- `windingLift d` is `d` at the second vertex of the standard `1`-simplex. -/
theorem windingLift_single_one (d : ℤ) :
    windingLift d (Convexity.StdSimplex.single (ULift.up 1) : simplex.{u} 1) = d := by
  simp

/-- The **winding map** of degree `d` on the standard `1`-simplex: the point with weight `t` on
the second vertex goes to the class of `d * t` in the circle `AddCircle 1`. Its lift
`windingLift d` runs from `0` to `d`, so it winds `d` times around the circle. -/
def winding (d : ℤ) (x : simplex.{u} 1) : AddCircle (1 : ℝ) :=
  (windingLift d x : AddCircle (1 : ℝ))

/-- `winding d` is the image of its lift `windingLift d` in the circle. -/
theorem winding_apply (d : ℤ) (x : simplex.{u} 1) :
    winding d x = (windingLift d x : AddCircle (1 : ℝ)) :=
  (rfl)

/-- `winding d` sends the first vertex of the standard `1`-simplex to `0`. -/
@[simp]
theorem winding_single_zero (d : ℤ) :
    winding d (Convexity.StdSimplex.single (ULift.up 0) : simplex.{u} 1) = 0 := by
  rw [winding_apply, windingLift_single_zero, AddCircle.coe_zero]

/-- `winding d` sends the second vertex of the standard `1`-simplex to `0`. -/
@[simp]
theorem winding_single_one (d : ℤ) :
    winding d (Convexity.StdSimplex.single (ULift.up 1) : simplex.{u} 1) = 0 := by
  rw [winding_apply, windingLift_single_one, AddCircle.coe_eq_zero_iff]
  exact ⟨d, by simp⟩

/-- The winding map of degree `d` is piecewise linear from the standard `1`-simplex, with its
triangulation, to the triangulated circle `OrderedTriangulation.addCircle`. -/
theorem isPLMap_winding (d : ℤ) :
    (simplex.{u} 1).triangulation.IsPLMap OrderedTriangulation.addCircle (winding d) := by
  have h : winding.{u} d = fun x => (windingForm d ((simplex.{u} 1).triangulation.coord x) :
      AddCircle (1 : ℝ)) := by
    ext x
    dsimp only [simplex_triangulation]
    rw [winding_apply, windingLift_apply, windingForm_apply,
      OrderedTriangulation.stdSimplex_coord_apply]
  rw [h]
  exact OrderedTriangulation.isPLMap_addCircle_of_isPLOn
    (TauCeti.isPLOn_continuousAffineMap (windingForm d) _)

/-- The winding map of degree `d` is continuous. -/
theorem continuous_winding (d : ℤ) : Continuous (winding.{u} d) :=
  (isPLMap_winding d).continuous

end PLCell

end SymplecticGeometry

end
