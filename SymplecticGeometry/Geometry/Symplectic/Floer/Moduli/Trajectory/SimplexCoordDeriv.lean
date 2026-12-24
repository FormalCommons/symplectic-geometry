/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory
import Mathlib.Analysis.Calculus.TangentCone.Pi
import SymplecticGeometry.Analysis.Convex.OrderPolytope

/-!
# The simplex coordinate as a function of the starting points of the flow lines

A flow line on the simplex is determined by its point at time `0`, so the simplex coordinate
`TrajectoryDomain.simplexCoord` of a trajectory domain `D` at a point `z` of its punctured domain
is a function of the starting points `c : Fin (D.length + 1) → Fin n → ℝ` of the flow lines of
its cylinders. This file names that function and gives its derivative within the product of the
simplices. Only the starting point of the cylinder that carries `z`, or to which the tree of
spheres of `z` is attached, enters.

## Main definitions

* `Floer.TrajectoryDomain.simplexCoordThrough D z`: the function
  `c ↦ D.simplexCoord (fun i ↦ SimplexFlowLine.through (c i) _) z`, set to `0` off the product of
  the simplices, as `Floer.JHSimplex.flowStructure` is.
* `Floer.TrajectoryDomain.simplexCoordDeriv D c₀ z`: the continuous linear map that sends the
  directions `ċ` of the starting points to the derivative within the simplex of
  `simplexFlow n s` at `c₀ i`, applied to `ċ i`, for the index `i` and the time `s` of `z`, read
  along the cylinders (`TrajectoryDomain.alongCylinders`).

## Main results

* `Floer.TrajectoryDomain.hasFDerivWithinAt_simplexCoordThrough`: at every point `c₀` of the
  product of the simplices, `D.simplexCoordThrough z` has derivative `D.simplexCoordDeriv c₀ z`
  within that product; it is the only one there
  (`Floer.TrajectoryDomain.fderivWithin_simplexCoordThrough`), since the product of the
  simplices is convex with nonempty interior.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open Set TauCeti

namespace SymplecticGeometry.Floer.TrajectoryDomain

variable (D : TrajectoryDomain) {n : ℕ}

/-! ### The simplex coordinate as a function of the starting points -/

open Classical in
/-- **The simplex coordinate as a function of the starting points of the flow lines**, at a point
`z` of the punctured domain: for starting points `c i` in the simplex, the simplex coordinate at
`z` of the flow lines through them; it is `0` when some `c i` lies off the simplex. -/
noncomputable def simplexCoordThrough (z : D.punctured) (c : Fin (D.length + 1) → Fin n → ℝ) :
    Fin n → ℝ :=
  if hc : ∀ i, c i ∈ orderPolytope (Fin n) then
    D.simplexCoord (fun i ↦ SimplexFlowLine.through (c i) (hc i)) z
  else 0

open Classical in
theorem simplexCoordThrough_def (z : D.punctured) (c : Fin (D.length + 1) → Fin n → ℝ) :
    D.simplexCoordThrough z c = if hc : ∀ i, c i ∈ orderPolytope (Fin n) then
      D.simplexCoord (fun i ↦ SimplexFlowLine.through (c i) (hc i)) z
    else 0 :=
  (rfl)

theorem simplexCoordThrough_of_mem (z : D.punctured) {c : Fin (D.length + 1) → Fin n → ℝ}
    (hc : ∀ i, c i ∈ orderPolytope (Fin n)) :
    D.simplexCoordThrough z c =
      D.simplexCoord (fun i ↦ SimplexFlowLine.through (c i) (hc i)) z := by
  rw [simplexCoordThrough_def, dite_eq_left_of_eq_true (eq_true hc)]

theorem simplexCoordThrough_of_exists_notMem (z : D.punctured)
    {c : Fin (D.length + 1) → Fin n → ℝ} (hc : ∃ i, c i ∉ orderPolytope (Fin n)) :
    D.simplexCoordThrough z c = 0 := by
  rw [simplexCoordThrough_def, dite_eq_right_of_eq_false (eq_false (not_forall.2 hc))]

/-- At the starting points of flow lines `ℓ`, the simplex coordinate as a function of the starting
points is the simplex coordinate of `ℓ`. -/
@[simp]
theorem simplexCoordThrough_apply_zero (z : D.punctured)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) :
    D.simplexCoordThrough z (fun i ↦ ℓ i 0) = D.simplexCoord ℓ z := by
  rw [simplexCoordThrough_of_mem _ _ fun i ↦ (ℓ i).apply_mem_orderPolytope 0]
  simp only [SimplexFlowLine.through_apply_zero_self]

/-- On the product of the simplices, the simplex coordinate as a function of the starting points
`c` is the family of curves `s ↦ simplexFlow n s (c i)` read along the cylinders. -/
theorem simplexCoordThrough_eq_alongCylinders (z : D.punctured)
    {c : Fin (D.length + 1) → Fin n → ℝ} (hc : ∀ i, c i ∈ orderPolytope (Fin n)) :
    D.simplexCoordThrough z c = D.alongCylinders (fun i s ↦ simplexFlow n s (c i)) z := by
  rw [simplexCoordThrough_of_mem _ _ hc, simplexCoord_eq_alongCylinders_simplexFlow]
  simp only [SimplexFlowLine.through_apply_zero]

/-! ### Its derivative -/

/-- **The derivative of the simplex coordinate in the starting points of the flow lines**, at
starting points `c₀` and a point `z` of the punctured domain: the map that sends directions `ċ` of
the starting points to the derivative within the simplex of the flow `simplexFlow n s` at `c₀ i`,
applied to `ċ i`, where `i` is the cylinder that carries `z`, or to which the tree of spheres of
`z` is attached, and `s` is the first cylindrical coordinate there. For `c₀` in the product of the
simplices it is the derivative of `D.simplexCoordThrough z` within that product
(`hasFDerivWithinAt_simplexCoordThrough`). -/
noncomputable def simplexCoordDeriv (c₀ : Fin (D.length + 1) → Fin n → ℝ) (z : D.punctured) :
    (Fin (D.length + 1) → Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
  D.alongCylinders (fun i s ↦
    (fderivWithin ℝ (simplexFlow n s) (orderPolytope (Fin n)) (c₀ i)).comp
      (ContinuousLinearMap.proj i)) z

theorem simplexCoordDeriv_def (c₀ : Fin (D.length + 1) → Fin n → ℝ) (z : D.punctured) :
    D.simplexCoordDeriv c₀ z = D.alongCylinders (fun i s ↦
      (fderivWithin ℝ (simplexFlow n s) (orderPolytope (Fin n)) (c₀ i)).comp
        (ContinuousLinearMap.proj i)) z :=
  (rfl)

/-- At the point with coordinates `(s, t)` of the cylinder `i`, the derivative of the simplex
coordinate in the starting points is the derivative within the simplex of `simplexFlow n s` at
`c₀ i`, applied to the direction of the cylinder `i`. -/
@[simp]
theorem simplexCoordDeriv_cylinderPoint (c₀ : Fin (D.length + 1) → Fin n → ℝ)
    (i : Fin (D.length + 1)) (p : ℝ × ℝ) (ċ : Fin (D.length + 1) → Fin n → ℝ) :
    D.simplexCoordDeriv c₀ (D.cylinderPoint i p) ċ =
      fderivWithin ℝ (simplexFlow n p.1) (orderPolytope (Fin n)) (c₀ i) (ċ i) := by
  rw [simplexCoordDeriv_def, alongCylinders_cylinderPoint, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- At the point `y` of a component `w` that is not a cylinder, the derivative of the simplex
coordinate in the starting points is that of the flow at the first cylindrical coordinate of the
point of attachment of `w`, at the starting point of the cylinder to which `w` is attached,
applied to the direction of that cylinder. -/
@[simp]
theorem simplexCoordDeriv_spherePoint (c₀ : Fin (D.length + 1) → Fin n → ℝ) {w : D.V}
    (hw : w ∉ range D.cylinders) (y : OnePoint ℂ) (ċ : Fin (D.length + 1) → Fin n → ℝ) :
    D.simplexCoordDeriv c₀ (D.spherePoint hw y) ċ =
      fderivWithin ℝ (simplexFlow n (OnePoint.cylinderCoord (D.attachmentPoint w)).1)
        (orderPolytope (Fin n)) (c₀ (D.attachedIndex w)) (ċ (D.attachedIndex w)) := by
  rw [simplexCoordDeriv_def, alongCylinders_spherePoint, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- **The derivative of the simplex coordinate in the starting points of the flow lines.** At
starting points `c₀` in the product of the simplices, the simplex coordinate at `z` as a function
of the starting points has derivative `D.simplexCoordDeriv c₀ z` within that product. -/
theorem hasFDerivWithinAt_simplexCoordThrough (z : D.punctured)
    {c₀ : Fin (D.length + 1) → Fin n → ℝ} (hc₀ : ∀ i, c₀ i ∈ orderPolytope (Fin n)) :
    HasFDerivWithinAt (D.simplexCoordThrough z) (D.simplexCoordDeriv c₀ z)
      (univ.pi fun _ ↦ orderPolytope (Fin n)) c₀ := by
  -- at a fixed time and a fixed cylinder, the flow of the starting point of that cylinder
  have key (i : Fin (D.length + 1)) (s : ℝ) :
      HasFDerivWithinAt (fun c : Fin (D.length + 1) → Fin n → ℝ ↦ simplexFlow n s (c i))
        ((fderivWithin ℝ (simplexFlow n s) (orderPolytope (Fin n)) (c₀ i)).comp
          (ContinuousLinearMap.proj i)) (univ.pi fun _ ↦ orderPolytope (Fin n)) c₀ := by
    have hd : DifferentiableOn ℝ (simplexFlow n s) (orderPolytope (Fin n)) :=
      (contDiffOn_simplexFlow_comp (k := 1) (τ := fun _ ↦ s) contDiffOn_const contDiffOn_id
        (mapsTo_id _)).differentiableOn one_ne_zero
    exact (hd (c₀ i) (hc₀ i)).hasFDerivWithinAt.comp c₀ (hasFDerivWithinAt_apply i _ _)
      fun c hc ↦ hc i (mem_univ i)
  have h : HasFDerivWithinAt (fun c : Fin (D.length + 1) → Fin n → ℝ ↦
      D.alongCylinders (fun i s ↦ simplexFlow n s (c i)) z) (D.simplexCoordDeriv c₀ z)
      (univ.pi fun _ ↦ orderPolytope (Fin n)) c₀ := by
    rcases D.exists_cylinderPoint_eq_or_exists_spherePoint_eq z with
      ⟨i, p, rfl⟩ | ⟨w, hw, y, rfl⟩
    · simp only [alongCylinders_cylinderPoint, simplexCoordDeriv_def]
      exact key i p.1
    · simp only [alongCylinders_spherePoint, simplexCoordDeriv_def]
      exact key _ _
  exact h.congr (fun c hc ↦ D.simplexCoordThrough_eq_alongCylinders z fun i ↦ hc i (mem_univ i))
    (D.simplexCoordThrough_eq_alongCylinders z hc₀)

/-- At starting points `c₀` in the product of the simplices, `D.simplexCoordDeriv c₀ z` is the
derivative within that product of the simplex coordinate at `z` as a function of the starting
points: the product is convex with nonempty interior, so this derivative is unique. -/
theorem fderivWithin_simplexCoordThrough (z : D.punctured)
    {c₀ : Fin (D.length + 1) → Fin n → ℝ} (hc₀ : ∀ i, c₀ i ∈ orderPolytope (Fin n)) :
    fderivWithin ℝ (D.simplexCoordThrough z) (univ.pi fun _ ↦ orderPolytope (Fin n)) c₀ =
      D.simplexCoordDeriv c₀ z :=
  (D.hasFDerivWithinAt_simplexCoordThrough z hc₀).fderivWithin
    ((UniqueDiffOn.pi (h := fun _ _ ↦
      uniqueDiffOn_convex convex_orderPolytope interior_orderPolytope_nonempty)) _
      fun i _ ↦ hc₀ i)

end SymplecticGeometry.Floer.TrajectoryDomain

end
