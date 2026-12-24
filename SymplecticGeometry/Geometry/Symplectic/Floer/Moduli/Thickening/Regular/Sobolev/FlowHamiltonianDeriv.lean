/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.HamiltonianDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineVariation

/-!
# The Hamiltonian vector field of a flow line along a variation of a thickened Floer trajectory

Let `v` be a variation of a thickened Floer trajectory `x`. On the cylinder `i`, the Floer equation
uses the Hamiltonian vector field of `σ.flowLineHamiltonian (v.flowLine τ i)`, which moves with
the parameter `τ` of the variation, since the flow line of the cylinder starts at `v.c τ i`. This
file computes the derivative of this vector field in `τ` at `τ = 0`, and shows that it vanishes
near both ends of the cylinder. It is the Hamiltonian counterpart of
`Floer.ThickenedTrajectory.Variation.hasDerivAt_toEndomorphism_J_flowLine`, in the sibling file
`SphereStructureDeriv`, and its proofs follow those of that file.

## Main results

* `Floer.ThickenedTrajectory.Variation.hasDerivAt_hamiltonianVectorField_flowLine`: at a point `y`
  of `M`, the Hamiltonian vector field at `y` of the Hamiltonian along the flow line of the
  cylinder `i` at `(s₀, t)` has derivative
  `σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.c 0 i)` at `τ = 0`. It is
  the chain rule, `Floer.JHSimplex.hasFDerivWithinAt_flowHamiltonianVectorField` composed with
  `τ ↦ v.c τ i`, which stays in the simplex. `deriv_hamiltonianVectorField_flowLine` gives the
  derivative itself.
* `Floer.ThickenedTrajectory.Variation.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atTop`,
  `Floer.ThickenedTrajectory.Variation.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atBot`:
  this derivative is `0` for `s₀` (respectively `-s₀`) large, uniformly in `t` and `y`. The flow
  lines of a variation keep their vertices, so near `τ = 0` and for `|s₀|` large the Hamiltonian
  along them is that of a vertex
  (`Floer.JHSimplex.eventually_flowLineHamiltonian_eq_prod_atTop`, and its version at `-∞`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Filter Set TauCeti
open scoped Manifold Topology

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

/-- Along a variation, the Hamiltonian vector field at a point `y` of `M` of the Hamiltonian along
the flow line of a cylinder at `(s₀, t)` is the Hamiltonian vector field along the flow lines of
the simplex at the starting point `v.c τ i`. -/
theorem hamiltonianVectorField_flowLine_eq_flowHamiltonianVectorField (τ : ℝ)
    (i : Fin (x.domain.length + 1)) (s₀ t : ℝ) (y : M) :
    ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine τ i) (s₀, t)) y =
      σ.flowHamiltonianVectorField s₀ t y (v.c τ i) := by
  rw [JHSimplex.flowHamiltonianVectorField_of_mem σ s₀ t y (v.mem_orderPolytope τ i),
    flowLine_def]

/-- **The derivative of the Hamiltonian vector field of a flow line along a variation.** At a
point `y` of `M`, the Hamiltonian vector field at `y` of the Hamiltonian along the flow line of the
cylinder `i` at `(s₀, t)` has derivative
`σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.c 0 i)` at `τ = 0`. -/
theorem hasDerivAt_hamiltonianVectorField_flowLine (i : Fin (x.domain.length + 1)) (s₀ t : ℝ)
    (y : M) :
    HasDerivAt
      (fun τ ↦ ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine τ i) (s₀, t)) y)
      (σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.c 0 i)) 0 := by
  have hcτ : HasDerivAt (fun τ ↦ v.c τ i) (deriv v.c 0 i) 0 :=
    hasDerivAt_pi.1 ((v.contDiff_c.differentiable (by simp)).differentiableAt.hasDerivAt) i
  have hF := σ.hasFDerivWithinAt_flowHamiltonianVectorField s₀ t y (v.mem_orderPolytope 0 i)
  have h := (hF.comp_hasDerivWithinAt 0 hcτ.hasDerivWithinAt
    fun τ _ ↦ v.mem_orderPolytope τ i).hasDerivAt Filter.univ_mem
  rw [show v.c 0 i = x.flowLine i 0 by rw [v.c_zero]] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
    v.hamiltonianVectorField_flowLine_eq_flowHamiltonianVectorField τ i s₀ t y)

/-- The derivative at `τ = 0` of the Hamiltonian vector field at `y` of the Hamiltonian along the
flow line of the cylinder `i` of a variation at `(s₀, t)` is
`σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.c 0 i)`. -/
theorem deriv_hamiltonianVectorField_flowLine (i : Fin (x.domain.length + 1)) (s₀ t : ℝ)
    (y : M) :
    deriv (fun τ ↦ ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine τ i) (s₀, t)) y)
        0 =
      σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.c 0 i) :=
  (v.hasDerivAt_hamiltonianVectorField_flowLine i s₀ t y).deriv

/-- **The derivative of the Hamiltonian vector field of a flow line along a variation vanishes
near `+∞`.** For `s₀` large, the derivative at `τ = 0` of the Hamiltonian vector field at `y` of
the Hamiltonian along the flow line of the cylinder `i` at `(s₀, t)` is `0`, for every `t` and
`y`. -/
theorem eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atTop
    (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s₀ in atTop, ∀ t y,
      σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.c 0 i) = 0 := by
  have h := σ.eventually_flowLineHamiltonian_eq_prod_atTop (ℓ := fun τ ↦ v.flowLine τ i)
    (τ₀ := 0) (v.contDiff_flowLine_apply_zero i).continuous.continuousAt
    (Eventually.of_forall fun τ ↦ by rw [endVertex_flowLine, endVertex_flowLine])
  rw [Filter.prod_comm, eventually_map] at h
  filter_upwards [h.curry] with s₀ hs t y
  refine (v.hasDerivAt_hamiltonianVectorField_flowLine i s₀ t y).unique
    ((hasDerivAt_const (F := E) 0 (ω.hamiltonianVectorField
      (-σ.vertexH (v.flowLine 0 i).endVertex t) y)).congr_of_eventuallyEq
      (hs.mono fun τ hτ ↦ ?_))
  simp only [Prod.swap_prod_mk] at hτ
  simp only [hτ t]
  -- The two sides differ only in reading `TangentSpace I y` as `E`.
  rfl

/-- **The derivative of the Hamiltonian vector field of a flow line along a variation vanishes
near `-∞`.** For `-s₀` large, the derivative at `τ = 0` of the Hamiltonian vector field at `y` of
the Hamiltonian along the flow line of the cylinder `i` at `(s₀, t)` is `0`, for every `t` and
`y`. -/
theorem eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atBot
    (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s₀ in atBot, ∀ t y,
      σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.c 0 i) = 0 := by
  have h := σ.eventually_flowLineHamiltonian_eq_prod_atBot (ℓ := fun τ ↦ v.flowLine τ i)
    (τ₀ := 0) (v.contDiff_flowLine_apply_zero i).continuous.continuousAt
    (Eventually.of_forall fun τ ↦ by rw [startVertex_flowLine, startVertex_flowLine])
  rw [Filter.prod_comm, eventually_map] at h
  filter_upwards [h.curry] with s₀ hs t y
  refine (v.hasDerivAt_hamiltonianVectorField_flowLine i s₀ t y).unique
    ((hasDerivAt_const (F := E) 0 (ω.hamiltonianVectorField
      (-σ.vertexH (v.flowLine 0 i).startVertex t) y)).congr_of_eventuallyEq
      (hs.mono fun τ hτ ↦ ?_))
  simp only [Prod.swap_prod_mk] at hτ
  simp only [hτ t]
  -- The two sides differ only in reading `TangentSpace I y` as `E`.
  rfl

end ThickenedTrajectory.Variation

end Floer

end SymplecticGeometry

end
