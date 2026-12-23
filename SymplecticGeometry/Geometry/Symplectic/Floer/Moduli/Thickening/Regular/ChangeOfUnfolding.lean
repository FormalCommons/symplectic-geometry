/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.ChangeOfUnfolding
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Cylinder
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Sphere

/-!
# Regularity of a thickened trajectory does not depend on the unfoldings

The linearizations `Floer.ThickenedTrajectory.cylinderLinearization` and
`Floer.ThickenedTrajectory.sphereLinearization` of a thickened Floer trajectory `x`, and so its
regularity `Floer.ThickenedTrajectory.IsRegularAt`, are built from a family `w` of unfoldings of
the charts at the points `x.b α`. This file shows that the choice of `w` does not change them.

## Main results

* `Floer.ThickenedTrajectory.cylinderLinearization_eq_of_unfoldings` and
  `Floer.ThickenedTrajectory.sphereLinearization_eq_of_unfoldings`: along a variation, the
  linearizations for two families of unfoldings are equal.
* `Floer.ThickenedTrajectory.isRegularAt_iff_of_unfoldings`: `x` is regular for one family of
  unfoldings exactly when it is regular for another.

## Proof

Each linearization is also that of the thickened operator with Pardon's moving terms
(`Variation.sectionLinearization_movingCylinderOperator`,
`Variation.sectionDeriv_movingSphereOperator`). Along a variation the moving terms of the two
families agree for `τ` near `0` (`Variation.eventually_movingPullback_eq`), and a linearization at
`0` depends only on the germ of the family there (`TauCeti.sectionLinearization_congr`,
`StableMap.sectionDeriv_congr_of_eventuallyEq`).

The proof adapts those of
`SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_regPerturbation_eq` and
`SymplecticGeometry.StableMap.ThickenedMap.isRegularAt_regPerturbation_iff` from thickened stable
maps to thickened Floer trajectories.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti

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
  {x : ThickenedTrajectory σ p q β h 𝔰 A} (w w' : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The linearization on a cylinder does not depend on the unfoldings**: along a variation `v`
of `x`, at the point of coordinates `z` of the cylinder `i`, the linearizations for two families
`w` and `w'` of unfoldings of the charts at the points `x.b α` are equal. -/
theorem cylinderLinearization_eq_of_unfoldings (v : x.Variation)
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.cylinderLinearization w v i z = x.cylinderLinearization w' v i z := by
  rw [← v.sectionLinearization_movingCylinderOperator w, ←
    v.sectionLinearization_movingCylinderOperator w']
  congr 1
  apply sectionLinearization_congr
  filter_upwards [v.eventually_movingPullback_eq w w'] with τ hτ
  rw [movingCylinderOperator_def, movingCylinderOperator_def]
  congr 1
  funext α
  congr 2
  funext z'
  rw [hτ α (v.e τ α)]

/-- **The linearization on a sphere does not depend on the unfoldings**: along a variation `v` of
`x`, at the point `z` of a component `a` that is not a cylinder, the linearizations for two
families `w` and `w'` of unfoldings of the charts at the points `x.b α` are equal. -/
theorem sphereLinearization_eq_of_unfoldings (v : x.Variation) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.sphereLinearization w v ha z = x.sphereLinearization w' v ha z := by
  rw [← v.sectionDeriv_movingSphereOperator w, ← v.sectionDeriv_movingSphereOperator w']
  refine StableMap.sectionDeriv_congr_of_eventuallyEq ?_
  filter_upwards [v.eventually_movingPullback_eq w w'] with τ hτ
  rw [movingSphereOperator_def, movingSphereOperator_def]
  congr 1
  funext α
  congr 2
  funext z'
  rw [hτ α (v.e τ α)]

/-- **Regularity of a thickened trajectory does not depend on the unfoldings**: for two families
`w` and `w'` of unfoldings of the charts at the points `x.b α`, `x` is regular for `w` exactly
when it is regular for `w'`. -/
theorem isRegularAt_iff_of_unfoldings : x.IsRegularAt w ↔ x.IsRegularAt w' := by
  simp only [isRegularAt_iff, cylinderLinearization_eq_of_unfoldings w w',
    sphereLinearization_eq_of_unfoldings w w']

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
