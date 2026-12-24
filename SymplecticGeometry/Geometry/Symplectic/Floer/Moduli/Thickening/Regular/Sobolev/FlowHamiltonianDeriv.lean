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
`FlowStructureDeriv`, and its proofs follow those of that file.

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
  along them is minus the Hamiltonian of the end (or start) vertex, and the vector field has
  derivative `0` in `τ`
  (`Floer.JHSimplex.eventually_hasFDerivAt_hamiltonianVectorField_flowLineHamiltonian_atTop`, and
  its version at `-∞`); the claim follows by uniqueness of the derivative.
* `Floer.ThickenedTrajectory.Variation.contMDiff_hamiltonianVectorField_flowLine`: the same
  Hamiltonian vector field, as a section of the tangent bundle of `M` over `ℝ × M`, is smooth
  jointly in `τ` and the point `y` of `M`. It is
  `Floer.JHSimplex.contMDiffOn_flowHamiltonianVectorField` composed with `(τ, y) ↦ (v.c τ i, y)`.
  It is the Hamiltonian counterpart of
  `Floer.ThickenedTrajectory.Variation.contMDiffAt_inCoordinates_toEndomorphism_J_flowLine`.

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
  filter_upwards [σ.eventually_hasFDerivAt_hamiltonianVectorField_flowLineHamiltonian_atTop
    (ℓ := fun τ ↦ v.flowLine τ i) (τ₀ := 0)
    (v.contDiff_flowLine_apply_zero i).continuous.continuousAt
    (Eventually.of_forall fun τ ↦ by rw [endVertex_flowLine, endVertex_flowLine])]
    with s₀ hs t y
  have h := (v.hasDerivAt_hamiltonianVectorField_flowLine i s₀ t y).unique (hs t y).hasDerivAt
  rw [zero_apply] at h
  -- `h` is an equality in the tangent space at `y`, which is `E` by definition.
  exact h

/-- **The derivative of the Hamiltonian vector field of a flow line along a variation vanishes
near `-∞`.** For `-s₀` large, the derivative at `τ = 0` of the Hamiltonian vector field at `y` of
the Hamiltonian along the flow line of the cylinder `i` at `(s₀, t)` is `0`, for every `t` and
`y`. -/
theorem eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atBot
    (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s₀ in atBot, ∀ t y,
      σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.c 0 i) = 0 := by
  filter_upwards [σ.eventually_hasFDerivAt_hamiltonianVectorField_flowLineHamiltonian_atBot
    (ℓ := fun τ ↦ v.flowLine τ i) (τ₀ := 0)
    (v.contDiff_flowLine_apply_zero i).continuous.continuousAt
    (Eventually.of_forall fun τ ↦ by rw [startVertex_flowLine, startVertex_flowLine])]
    with s₀ hs t y
  have h := (v.hasDerivAt_hamiltonianVectorField_flowLine i s₀ t y).unique (hs t y).hasDerivAt
  rw [zero_apply] at h
  -- `h` is an equality in the tangent space at `y`, which is `E` by definition.
  exact h

/-- **Joint smoothness of the Hamiltonian vector field of a flow line along a variation.** As a
section of the tangent bundle of `M` over `ℝ × M`, the Hamiltonian vector field at `y` of the
Hamiltonian along the flow line of the cylinder `i` of the variation at the parameter `τ`, at
`(s₀, t)`, is smooth jointly in `τ` and `y`. -/
theorem contMDiff_hamiltonianVectorField_flowLine (i : Fin (x.domain.length + 1)) (s₀ t : ℝ) :
    ContMDiff (𝓘(ℝ).prod I) I.tangent (⊤ : ℕ∞) fun p : ℝ × M ↦
      (⟨p.2, ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine p.1 i) (s₀, t)) p.2⟩ :
        TangentBundle I M) := by
  have hc : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ, Fin n → ℝ).prod I) (⊤ : ℕ∞)
      fun p : ℝ × M ↦ (v.c p.1 i, p.2) :=
    ((contDiff_pi.1 v.contDiff_c i).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ((σ.contMDiffOn_flowHamiltonianVectorField s₀ t).comp_contMDiff hc
    fun p ↦ ⟨v.mem_orderPolytope p.1 i, mem_univ _⟩).congr fun p ↦ ?_
  rw [Function.comp_apply, v.hamiltonianVectorField_flowLine_eq_flowHamiltonianVectorField]

end ThickenedTrajectory.Variation

end Floer

end SymplecticGeometry

end
