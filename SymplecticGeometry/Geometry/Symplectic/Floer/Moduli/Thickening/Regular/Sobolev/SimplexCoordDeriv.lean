/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.SimplexCoordDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The velocity of the simplex coordinate in the directions of the flow lines

Let `v` be a variation of a thickened Floer trajectory `x`. It moves the starting points of the
flow lines along `τ ↦ v.c τ`, so by the chain rule the velocity at `0` of the simplex coordinate
of the flow lines `v.flowLine τ` at a point `z` is the derivative of the simplex coordinate in
the starting points (`Floer.TrajectoryDomain.simplexCoordDeriv`), at the starting points of the
flow lines of `x`, applied to `deriv v.c 0`. The linearization of the thickened operator
([Pardon2016], §10 and Appendix C) sees the motion of the flow lines through this velocity, which
is linear in the directions `deriv v.c 0`.

## Main results

* `Floer.ThickenedTrajectory.Variation.hasDerivAt_simplexCoord_flowLine`: along a variation `v`,
  the velocity at `0` of the simplex coordinate of `v.flowLine τ` at `z` is
  `x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) z (deriv v.c 0)`.
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_displacement_simplexCoordDeriv` and
  `Floer.ThickenedTrajectory.Variation.mfderiv_displacement_apply_one`: the velocity at `0` of
  the displacement of a variation at `z` is the pair of the velocity of `τ ↦ v.u τ z`, read as a
  vector of `E`, and `x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) z (deriv v.c 0)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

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
variable {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace Variation

variable (v : x.Variation)

/-- **The velocity of the simplex coordinate along a variation.** At a point `z` of the punctured
domain, the simplex coordinate of the flow lines `v.flowLine τ` has velocity
`x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) z (deriv v.c 0)` at `τ = 0`. -/
theorem hasDerivAt_simplexCoord_flowLine (z : x.domain.punctured) :
    HasDerivAt (fun τ ↦ x.domain.simplexCoord (v.flowLine τ) z)
      (x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) z (deriv v.c 0)) 0 := by
  have hv : HasDerivAt v.c (deriv v.c 0) 0 :=
    (v.contDiff_c.differentiable (by simp) 0).hasDerivAt
  have h := (v.c_zero ▸ x.domain.hasFDerivWithinAt_simplexCoordThrough z
    fun i ↦ (x.flowLine i).apply_mem_orderPolytope 0).comp_hasDerivAt 0 hv
    (.of_forall fun τ i _ ↦ v.mem_orderPolytope τ i)
  refine (v.c_zero ▸ h).congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)
  simp only [Function.comp_apply, ← TrajectoryDomain.simplexCoordThrough_apply_zero,
    flowLine_apply_zero]

/-- At a point `z` of the punctured domain, the derivative at `0` of the simplex coordinate of
the flow lines of a variation is
`x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) z (deriv v.c 0)`. -/
theorem deriv_simplexCoord_flowLine (z : x.domain.punctured) :
    deriv (fun τ ↦ x.domain.simplexCoord (v.flowLine τ) z) 0 =
      x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) z (deriv v.c 0) :=
  (v.hasDerivAt_simplexCoord_flowLine z).deriv

/-- **The velocity of the displacement of a variation.** At a point `z` of the punctured domain,
the displacement `v.displacement z` has velocity at `0` the pair of the velocity of
`τ ↦ v.u τ z`, read as a vector of `E`, and
`x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) z (deriv v.c 0)`. -/
theorem hasDerivAt_displacement_simplexCoordDeriv (z : x.domain.punctured) :
    HasDerivAt (v.displacement z)
      ((mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 : ℝ →L[ℝ] E) 1,
        x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) z (deriv v.c 0)) 0 := by
  rw [← v.deriv_simplexCoord_flowLine]
  exact v.hasDerivAt_displacement z

/-- The velocity at `0` of the displacement of a variation at `z`, as a derivative of a map
between manifolds, is the pair of the velocity of `τ ↦ v.u τ z`, read as a vector of `E`, and
`x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) z (deriv v.c 0)`. -/
theorem mfderiv_displacement_apply_one (z : x.domain.punctured) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (v.displacement z) 0 1 =
      ((mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 : ℝ →L[ℝ] E) 1,
        x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) z (deriv v.c 0)) := by
  rw [mfderiv_eq_fderiv, (v.hasDerivAt_displacement_simplexCoordDeriv z).hasFDerivAt.fderiv]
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
