/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Following

/-!
# The moving term does not depend on the unfoldings near a thickened trajectory

The moving term `SymplecticGeometry.Floer.ThickenedTrajectory.movingPullback x w α` of a datum
`α` of a thickened Floer trajectory `x` is built from a family `w` of unfoldings of the charts at
the points `x.b α`. This file shows that, along a variation of `x`, the choice of `w` does not
matter near `x`:

* `SymplecticGeometry.Floer.ThickenedTrajectory.Variation.eventually_movingPullback_eq`: for two
  families `w` and `w'` of unfoldings and a variation `v` of `x`, for `τ` near `0` the moving
  terms of every datum and every vector at the map `v.u τ` and the simplex coordinate of the flow
  lines `v.flowLine τ` are the same for `w` and for `w'`.

For `τ` near `0` the pair follows the extra marks for both families
(`ThickenedTrajectory.Variation.eventually_followsMarks`), and its followed marks for `w` tend
to the extra marks (`ThickenedTrajectory.Variation.exists_continuousAt_followedMarks_eq`). That
is what the change of unfolding for the moving pullback,
`SymplecticGeometry.CurveChart.Unfolding.eventually_movingPullback_eq`, needs; the moving term
is that moving pullback for the constant map at the target point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup Set TauCeti TauCeti.NodalGluing Filter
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
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace Variation

variable (v : x.Variation) (w w' : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The moving terms of two families of unfoldings agree near a thickened trajectory.** For a
variation `v` of `x` and two families `w` and `w'` of unfoldings of the charts at the points
`x.b α`, for `τ` near `0`, the moving terms (`ThickenedTrajectory.movingPullback`) of every datum
and every vector at the map `v.u τ` and the simplex coordinate of the flow lines `v.flowLine τ`
are the same for `w` and for `w'`. -/
theorem eventually_movingPullback_eq :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ (α : A) (e : α.val.2.E),
      x.movingPullback w α e (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) =
        x.movingPullback w' α e (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) := by
  refine eventually_all.2 fun α ↦ ?_
  obtain ⟨ζ, hζ0, hζc, hζ⟩ := v.exists_continuousAt_followedMarks_eq w α
  filter_upwards [(w α).eventually_movingPullback_eq (I := I) (M := M) (w' α) hζ0 hζc hζ
    (v.eventually_followsMarks w' α)] with τ hτ e
  funext z y
  exact congrFun (hτ _ _) z

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
