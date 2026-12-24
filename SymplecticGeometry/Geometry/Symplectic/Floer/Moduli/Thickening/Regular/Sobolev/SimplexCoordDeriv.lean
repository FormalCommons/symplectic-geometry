/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Pi
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Analysis.Convex.OrderPolytope

/-!
# The velocity of the simplex coordinate in the directions of the flow lines

Let `x` be a thickened Floer trajectory. The flow line of its cylinder `i` is determined by its
point `c i` at time `0`, and the simplex coordinate of the punctured domain at a point `z` is the
point of the flow line of the cylinder that carries `z`, or to which the tree of spheres of `z` is
attached, at the first cylindrical coordinate `s` there. As a function of the starting points
`c : Fin (x.domain.length + 1) → Fin n → ℝ`, this file gives its derivative within the product of
the simplices, at the starting points of the flow lines of `x`. A
variation of `x` moves the starting points along `τ ↦ v.c τ`, so the velocity of the simplex
coordinate along the variation is this derivative applied to `deriv v.c 0`. The linearization of
the thickened operator ([Pardon2016], §10 and Appendix C) sees the motion of the flow lines
through this velocity, which is linear in the directions `deriv v.c 0`.

## Main definitions

* `Floer.ThickenedTrajectory.simplexCoordDeriv x z`: the continuous linear map that sends the
  directions `ċ` of the starting points of the flow lines to the derivative within the simplex
  of `simplexFlow n s` at `x.flowLine i 0`, applied to `ċ i`, for the index `i` and the time `s`
  of `z`, read along the cylinders (`TrajectoryDomain.alongCylinders`).

## Main results

* `Floer.TrajectoryDomain.simplexCoord_eq_alongCylinders_simplexFlow`: the simplex coordinate of
  flow lines `ℓ` reads the explicit flow `simplexFlow n s` of the points `ℓ i 0` along the
  cylinders.
* `Floer.ThickenedTrajectory.hasFDerivWithinAt_simplexCoord_through`: the map
  `c ↦ x.domain.simplexCoord (fun i ↦ SimplexFlowLine.through (c i) _) z` has derivative
  `x.simplexCoordDeriv z` within the product of the simplices at
  `fun i ↦ x.flowLine i 0`, which is the only derivative there
  (`Floer.ThickenedTrajectory.fderivWithin_simplexCoord_through`): the product of the simplices
  is convex with nonempty interior.
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_simplexCoord_flowLine`: along a variation `v`,
  the velocity at `0` of the simplex coordinate of `v.flowLine τ` at `z` is
  `x.simplexCoordDeriv z (deriv v.c 0)`.
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_displacement` and
  `Floer.ThickenedTrajectory.Variation.mfderiv_displacement_apply_one`: the velocity at `0` of
  the displacement of a variation at `z` is the pair of the velocity of `τ ↦ v.u τ z`, read as a
  vector of `E`, and `x.simplexCoordDeriv z (deriv v.c 0)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain) {n : ℕ}

/-- **The simplex coordinate through the explicit flow.** The simplex coordinate given by flow
lines `ℓ` is the family of curves `s ↦ simplexFlow n s (ℓ i 0)` read along the cylinders. -/
theorem simplexCoord_eq_alongCylinders_simplexFlow (ℓ : Fin (D.length + 1) → SimplexFlowLine n)
    (z : D.punctured) :
    D.simplexCoord ℓ z = D.alongCylinders (fun i s ↦ simplexFlow n s (ℓ i 0)) z := by
  rcases D.exists_cylinderPoint_eq_or_exists_spherePoint_eq z with
    ⟨i, p, rfl⟩ | ⟨w, hw, y, rfl⟩
  · rw [simplexCoord_cylinderPoint, alongCylinders_cylinderPoint, SimplexFlowLine.coe_curve_apply,
      SimplexFlowLine.apply_eq_simplexFlow]
  · rw [simplexCoord_spherePoint, alongCylinders_spherePoint, SimplexFlowLine.coe_curve_apply,
      SimplexFlowLine.apply_eq_simplexFlow]

end TrajectoryDomain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

variable (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-! ### The derivative of the simplex coordinate in the starting points -/

/-- **The derivative of the simplex coordinate in the starting points of the flow lines**, at a
point `z` of the punctured domain: the map that sends directions `ċ i` of the points at time `0`
of the flow lines of `x` to the derivative within the simplex of the flow `simplexFlow n s` at
`x.flowLine i 0`, applied to `ċ i`, where `i` is the cylinder that carries `z`, or to which the
tree of spheres of `z` is attached, and `s` is the first cylindrical coordinate there. It is the
derivative of the simplex coordinate at `z` in the starting points
(`hasFDerivWithinAt_simplexCoord_through`); only the direction `ċ i` of that cylinder enters. -/
noncomputable def simplexCoordDeriv (z : x.domain.punctured) :
    (Fin (x.domain.length + 1) → Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
  x.domain.alongCylinders (fun i s ↦
    (fderivWithin ℝ (simplexFlow n s) (orderPolytope (Fin n)) (x.flowLine i 0)).comp
      (ContinuousLinearMap.proj i)) z

theorem simplexCoordDeriv_def (z : x.domain.punctured) :
    x.simplexCoordDeriv z = x.domain.alongCylinders (fun i s ↦
      (fderivWithin ℝ (simplexFlow n s) (orderPolytope (Fin n)) (x.flowLine i 0)).comp
        (ContinuousLinearMap.proj i)) z :=
  (rfl)

/-- At the point with coordinates `(s, t)` of the cylinder `i`, the derivative of the simplex
coordinate in the starting points is the derivative within the simplex of `simplexFlow n s` at
`x.flowLine i 0`, applied to the direction of the cylinder `i`. -/
@[simp]
theorem simplexCoordDeriv_cylinderPoint (i : Fin (x.domain.length + 1)) (p : ℝ × ℝ)
    (ċ : Fin (x.domain.length + 1) → Fin n → ℝ) :
    x.simplexCoordDeriv (x.domain.cylinderPoint i p) ċ =
      fderivWithin ℝ (simplexFlow n p.1) (orderPolytope (Fin n)) (x.flowLine i 0) (ċ i) := by
  rw [simplexCoordDeriv_def, TrajectoryDomain.alongCylinders_cylinderPoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- At the point `y` of a component `w` that is not a cylinder, the derivative of the simplex
coordinate in the starting points is that of the flow at the first cylindrical coordinate of the
point of attachment of `w`, applied to the direction of the cylinder to which `w` is attached. -/
@[simp]
theorem simplexCoordDeriv_spherePoint {w : x.domain.V} (hw : w ∉ range x.domain.cylinders)
    (y : OnePoint ℂ) (ċ : Fin (x.domain.length + 1) → Fin n → ℝ) :
    x.simplexCoordDeriv (x.domain.spherePoint hw y) ċ =
      fderivWithin ℝ (simplexFlow n (OnePoint.cylinderCoord (x.domain.attachmentPoint w)).1)
        (orderPolytope (Fin n)) (x.flowLine (x.domain.attachedIndex w) 0)
        (ċ (x.domain.attachedIndex w)) := by
  rw [simplexCoordDeriv_def, TrajectoryDomain.alongCylinders_spherePoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- The simplex coordinate at `z` of the flow lines through the points `c i`, read through the
explicit flow, has derivative `x.simplexCoordDeriv z` within the product of the simplices at the
starting points of the flow lines of `x`. -/
theorem hasFDerivWithinAt_alongCylinders_simplexFlow (z : x.domain.punctured) :
    HasFDerivWithinAt (fun c : Fin (x.domain.length + 1) → Fin n → ℝ ↦
        x.domain.alongCylinders (fun i s ↦ simplexFlow n s (c i)) z)
      (x.simplexCoordDeriv z) (univ.pi fun _ ↦ orderPolytope (Fin n))
      (fun i ↦ x.flowLine i 0) := by
  -- at a fixed time and a fixed cylinder, the flow of the starting point of that cylinder
  have key (i : Fin (x.domain.length + 1)) (s : ℝ) :
      HasFDerivWithinAt (fun c : Fin (x.domain.length + 1) → Fin n → ℝ ↦ simplexFlow n s (c i))
        ((fderivWithin ℝ (simplexFlow n s) (orderPolytope (Fin n)) (x.flowLine i 0)).comp
          (ContinuousLinearMap.proj i)) (univ.pi fun _ ↦ orderPolytope (Fin n))
        (fun i ↦ x.flowLine i 0) := by
    have hd : DifferentiableOn ℝ (simplexFlow n s) (orderPolytope (Fin n)) :=
      (contDiffOn_simplexFlow_comp (k := 1) (τ := fun _ ↦ s) contDiffOn_const contDiffOn_id
        (mapsTo_id _)).differentiableOn one_ne_zero
    exact (hd (x.flowLine i 0) ((x.flowLine i).apply_mem_orderPolytope 0)).hasFDerivWithinAt.comp
      (fun i ↦ x.flowLine i 0) (hasFDerivWithinAt_apply i _ _) fun c hc ↦ hc i (mem_univ i)
  rcases x.domain.exists_cylinderPoint_eq_or_exists_spherePoint_eq z with
    ⟨i, p, rfl⟩ | ⟨w, hw, y, rfl⟩
  · simp only [TrajectoryDomain.alongCylinders_cylinderPoint, simplexCoordDeriv_def]
    exact key i p.1
  · simp only [TrajectoryDomain.alongCylinders_spherePoint, simplexCoordDeriv_def]
    exact key _ _

open Classical in
/-- **The derivative of the simplex coordinate in the starting points of the flow lines.** At a
point `z` of the punctured domain, the simplex coordinate of the flow lines through the points
`c i` of the simplex, `c ↦ x.domain.simplexCoord (fun i ↦ SimplexFlowLine.through (c i) _) z`
(set to `0` off the product of the simplices), has derivative `x.simplexCoordDeriv z` within the
product of the simplices at the starting points `fun i ↦ x.flowLine i 0` of the flow lines of
`x`. -/
theorem hasFDerivWithinAt_simplexCoord_through (z : x.domain.punctured) :
    HasFDerivWithinAt (fun c : Fin (x.domain.length + 1) → Fin n → ℝ ↦
        if hc : ∀ i, c i ∈ orderPolytope (Fin n) then
          x.domain.simplexCoord (fun i ↦ SimplexFlowLine.through (c i) (hc i)) z
        else 0)
      (x.simplexCoordDeriv z) (univ.pi fun _ ↦ orderPolytope (Fin n))
      (fun i ↦ x.flowLine i 0) := by
  have hc (c : Fin (x.domain.length + 1) → Fin n → ℝ)
      (hc : c ∈ univ.pi fun _ ↦ orderPolytope (Fin n)) :
      (if hc : ∀ i, c i ∈ orderPolytope (Fin n) then
          x.domain.simplexCoord (fun i ↦ SimplexFlowLine.through (c i) (hc i)) z
        else 0) = x.domain.alongCylinders (fun i s ↦ simplexFlow n s (c i)) z := by
    have hc' : ∀ i, c i ∈ orderPolytope (Fin n) := fun i ↦ hc i (mem_univ i)
    rw [dite_eq_left_of_eq_true (eq_true hc'),
      TrajectoryDomain.simplexCoord_eq_alongCylinders_simplexFlow]
    simp only [SimplexFlowLine.through_apply_zero]
  exact (x.hasFDerivWithinAt_alongCylinders_simplexFlow z).congr hc
    (hc _ fun i _ ↦ (x.flowLine i).apply_mem_orderPolytope 0)

open Classical in
/-- The derivative of the simplex coordinate in the starting points is the only one within the
product of the simplices, which is convex with nonempty interior. -/
theorem fderivWithin_simplexCoord_through (z : x.domain.punctured) :
    fderivWithin ℝ (fun c : Fin (x.domain.length + 1) → Fin n → ℝ ↦
        if hc : ∀ i, c i ∈ orderPolytope (Fin n) then
          x.domain.simplexCoord (fun i ↦ SimplexFlowLine.through (c i) (hc i)) z
        else 0)
      (univ.pi fun _ ↦ orderPolytope (Fin n)) (fun i ↦ x.flowLine i 0) =
      x.simplexCoordDeriv z :=
  (x.hasFDerivWithinAt_simplexCoord_through z).fderivWithin
    ((UniqueDiffOn.pi (h := fun _ _ ↦
      uniqueDiffOn_convex convex_orderPolytope interior_orderPolytope_nonempty)) _
      fun i _ ↦ (x.flowLine i).apply_mem_orderPolytope 0)

/-! ### Along a variation -/

namespace Variation

variable {x} (v : x.Variation)

/-- **The velocity of the simplex coordinate along a variation.** At a point `z` of the punctured
domain, the simplex coordinate of the flow lines `v.flowLine τ` has velocity
`x.simplexCoordDeriv z (deriv v.c 0)` at `τ = 0`. -/
theorem hasDerivAt_simplexCoord_flowLine (z : x.domain.punctured) :
    HasDerivAt (fun τ ↦ x.domain.simplexCoord (v.flowLine τ) z)
      (x.simplexCoordDeriv z (deriv v.c 0)) 0 := by
  have hv : HasDerivAt v.c (deriv v.c 0) 0 :=
    (v.contDiff_c.differentiable (by simp) 0).hasDerivAt
  have h := (v.c_zero ▸ x.hasFDerivWithinAt_alongCylinders_simplexFlow z).comp_hasDerivAt
    (l := fun c : Fin (x.domain.length + 1) → Fin n → ℝ ↦
      x.domain.alongCylinders (fun i s ↦ simplexFlow n s (c i)) z) 0 hv
    (.of_forall fun τ i _ ↦ v.mem_orderPolytope τ i)
  refine h.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)
  simp only [Function.comp_apply, TrajectoryDomain.simplexCoord_eq_alongCylinders_simplexFlow,
    flowLine_apply_zero]

/-- At a point `z` of the punctured domain, the derivative at `0` of the simplex coordinate of
the flow lines of a variation is `x.simplexCoordDeriv z (deriv v.c 0)`. -/
theorem deriv_simplexCoord_flowLine (z : x.domain.punctured) :
    deriv (fun τ ↦ x.domain.simplexCoord (v.flowLine τ) z) 0 =
      x.simplexCoordDeriv z (deriv v.c 0) :=
  (v.hasDerivAt_simplexCoord_flowLine z).deriv

/-- **The velocity of the displacement of a variation.** At a point `z` of the punctured domain,
the displacement `v.displacement z` has velocity at `0` the pair of the velocity of
`τ ↦ v.u τ z`, read as a vector of `E`, and `x.simplexCoordDeriv z (deriv v.c 0)`. -/
theorem hasDerivAt_displacement (z : x.domain.punctured) :
    HasDerivAt (v.displacement z)
      ((mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 : ℝ →L[ℝ] E) 1,
        x.simplexCoordDeriv z (deriv v.c 0)) 0 := by
  have hu : MDifferentiableAt 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 :=
    (v.contMDiff_u_apply z).mdifferentiableAt (by simp)
  have hD : HasFDerivAt (fun τ ↦ chartDisplacement I (x.u z) (v.u τ z))
      (mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 : ℝ →L[ℝ] E) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hasMFDerivAt_chartDisplacement_comp I hu (by rw [u_zero]))
  have h1 : HasDerivAt (fun τ ↦ chartDisplacement I (x.u z) (v.u τ z))
      ((mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 : ℝ →L[ℝ] E) 1) 0 := hasFDerivAt_iff_hasDerivAt.1 hD
  refine (h1.prodMk ((v.hasDerivAt_simplexCoord_flowLine z).sub_const
    (x.domain.simplexCoord x.flowLine z))).congr_of_eventuallyEq
      (.of_forall fun τ ↦ v.displacement_def z τ)

/-- The velocity at `0` of the displacement of a variation at `z`, as a derivative of a map
between manifolds, is the pair of the velocity of `τ ↦ v.u τ z`, read as a vector of `E`, and
`x.simplexCoordDeriv z (deriv v.c 0)`. -/
theorem mfderiv_displacement_apply_one (z : x.domain.punctured) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (v.displacement z) 0 1 =
      ((mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 : ℝ →L[ℝ] E) 1,
        x.simplexCoordDeriv z (deriv v.c 0)) := by
  rw [mfderiv_eq_fderiv, (v.hasDerivAt_displacement z).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_symm_apply]
  -- the vector `1` is a tangent vector of `ℝ` at `0`, a synonym of `ℝ` that the lemma
  -- cannot be rewritten at, so it is applied with its types given
  exact ContinuousLinearMap.toSpanSingleton_apply_one (R₁ := ℝ) (M₁ := E × (Fin n → ℝ)) _

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
