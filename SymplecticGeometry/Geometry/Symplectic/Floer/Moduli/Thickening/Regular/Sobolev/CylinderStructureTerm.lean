/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.HamiltonianDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.StructureDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FlowHamiltonianDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereStructureDeriv

/-!
# The motion of the structure and the Hamiltonian on a cylinder of a variation

Let `v` be a variation of a thickened Floer trajectory `x`. On the cylinder `i`, the thickened
operator `TrajectoryDomain.cylinderOperatorOfTerms` of `v` at time `τ` uses the structure
`J_τ = σ.J ((v.flowLine τ i).curve s)` and the Hamiltonian `σ.flowLineHamiltonian (v.flowLine τ i)`
of the flow line of the cylinder at that time, both of which move with `τ`. Differentiating the
operator at `τ = 0`, the motion of these two data contributes, at the point of coordinates
`z = (s, t)` and with `q = x.u (cylinderPoint i z)`, the vector
`J̇ (∂ₜ u - X_H(q) + S (0, 1)) - J_q Ẋ`, where `J̇` and `Ẋ` are the derivatives at `τ = 0` of the
structure at `q` and of the Hamiltonian vector field at `q`
(`Floer.ThickenedTrajectory.Variation.hasDerivAt_toEndomorphism_J_flowLine`,
`Floer.ThickenedTrajectory.Variation.hasDerivAt_hamiltonianVectorField_flowLine`), `S` is the sum
of the regular terms of `x` and `J_q`, `X_H` are the structure and the Hamiltonian vector field of
`x.flowLine i`. This file names this vector and shows that it vanishes near both ends of the
cylinder.

## Main definitions

* `Floer.ThickenedTrajectory.Variation.cylinderStructureTerm`: the vector above, written with the
  structure, the Hamiltonian and the velocity `∂ₜ` as `TauCeti.SmoothTwoForm.floerOperator` writes
  them in `TrajectoryDomain.cylinderOperatorOfTerms`.

## Main results

* `Floer.ThickenedTrajectory.Variation.cylinderStructureTerm_eq_zero`: the vector is `0` at every
  point where `J̇` and `Ẋ` both vanish.
* `Floer.ThickenedTrajectory.Variation.eventually_cylinderStructureTerm_eq_zero_atTop`,
  `Floer.ThickenedTrajectory.Variation.eventually_cylinderStructureTerm_eq_zero_atBot`: the vector
  is `0` at `(s, t)` for `s` (respectively `-s`) large, uniformly in `t`, since `J̇` and `Ẋ` vanish
  there (`Floer.ThickenedTrajectory.Variation.eventually_flowStructureDeriv_eq_zero_atTop`,
  `Floer.ThickenedTrajectory.Variation.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atTop`
  and their versions at `-∞`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Filter TauCeti TauCeti.Manifold
open scoped Manifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory.Variation

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A} (v : x.Variation)
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The motion of the structure and the Hamiltonian on a cylinder of a variation.** At the point
of coordinates `z` of the cylinder `i`, with `q = x.u (cylinderPoint i z)`, the vector
`J̇ (∂ₜ u - X_H(q) + S (0, 1)) - J_q Ẋ` of `T_q M`, where
`J̇ = σ.flowStructureDeriv z.1 q (x.flowLine i 0) (deriv v.c 0 i)` is the derivative of the
structure at `q` along the variation, `Ẋ` the derivative
`σ.flowHamiltonianVectorFieldDeriv z.1 z.2 q (x.flowLine i 0) (deriv v.c 0 i)` of the Hamiltonian
vector field at `q`, `J_q` and `X_H` the structure and the Hamiltonian vector field of
`x.flowLine i` at `z`, `∂ₜ u` the velocity of `t ↦ x.u (cylinderPoint i (z.1, t))` at `z.2`, and
`S` the sum of the regular terms of `x` at `z`. -/
def cylinderStructureTerm (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    TangentSpace I (x.u (x.domain.cylinderPoint i z)) :=
  -- `J̇` is valued in `E` and `J_q` in the tangent space, which `-` does not identify by
  -- itself, so the type of the difference is given.
  HSub.hSub (α := TangentSpace I (x.u (x.domain.cylinderPoint i z)))
    (σ.flowStructureDeriv z.1 (x.u (x.domain.cylinderPoint i z)) (x.flowLine i 0) (deriv v.c 0 i)
      (curveVelocity I (fun t ↦ x.u (x.domain.cylinderPoint i (z.1, t))) z.2 -
        ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) z)
          (x.u (x.domain.cylinderPoint i z)) +
        (∑ α, x.regCylinderTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) i z) (0, 1)))
    ((σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))
      (σ.flowHamiltonianVectorFieldDeriv z.1 z.2 (x.u (x.domain.cylinderPoint i z))
        (x.flowLine i 0) (deriv v.c 0 i)))

theorem cylinderStructureTerm_def (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    v.cylinderStructureTerm w i z =
      HSub.hSub (α := TangentSpace I (x.u (x.domain.cylinderPoint i z)))
        (σ.flowStructureDeriv z.1 (x.u (x.domain.cylinderPoint i z)) (x.flowLine i 0)
          (deriv v.c 0 i)
          (curveVelocity I (fun t ↦ x.u (x.domain.cylinderPoint i (z.1, t))) z.2 -
            ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) z)
              (x.u (x.domain.cylinderPoint i z)) +
            (∑ α, x.regCylinderTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) i z)
              (0, 1)))
        ((σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))
          (σ.flowHamiltonianVectorFieldDeriv z.1 z.2 (x.u (x.domain.cylinderPoint i z))
            (x.flowLine i 0) (deriv v.c 0 i))) :=
  (rfl)

/-- The motion of the structure and the Hamiltonian on a cylinder vanishes at every point where
both the derivative of the structure and that of the Hamiltonian vector field vanish. -/
theorem cylinderStructureTerm_eq_zero {i : Fin (x.domain.length + 1)} {z : ℝ × ℝ}
    (hJ : σ.flowStructureDeriv z.1 (x.u (x.domain.cylinderPoint i z)) (x.flowLine i 0)
      (deriv v.c 0 i) = 0)
    (hX : σ.flowHamiltonianVectorFieldDeriv z.1 z.2 (x.u (x.domain.cylinderPoint i z))
      (x.flowLine i 0) (deriv v.c 0 i) = 0) :
    v.cylinderStructureTerm w i z = 0 := by
  rw [cylinderStructureTerm_def, hJ, hX]
  -- The zero vectors of `E` and of the tangent space agree only by definition, so `rw` cannot
  -- use `zero_apply` and `map_zero` here.
  exact sub_eq_zero.2 ((zero_apply _).trans (map_zero _).symm)

/-- **The motion of the structure and the Hamiltonian vanishes near `+∞`.** For `s` large, the
vector `v.cylinderStructureTerm w i (s, t)` is `0`, for every `t`. -/
theorem eventually_cylinderStructureTerm_eq_zero_atTop (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atTop, ∀ t, v.cylinderStructureTerm w i (s, t) = 0 := by
  filter_upwards [v.eventually_flowStructureDeriv_eq_zero_atTop i,
    v.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atTop i] with s hJ hX t
  exact v.cylinderStructureTerm_eq_zero w (hJ _) (hX _ _)

/-- **The motion of the structure and the Hamiltonian vanishes near `-∞`.** For `-s` large, the
vector `v.cylinderStructureTerm w i (s, t)` is `0`, for every `t`. -/
theorem eventually_cylinderStructureTerm_eq_zero_atBot (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atBot, ∀ t, v.cylinderStructureTerm w i (s, t) = 0 := by
  filter_upwards [v.eventually_flowStructureDeriv_eq_zero_atBot i,
    v.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atBot i] with s hJ hX t
  exact v.cylinderStructureTerm_eq_zero w (hJ _) (hX _ _)

end ThickenedTrajectory.Variation

end Floer

end SymplecticGeometry

end
