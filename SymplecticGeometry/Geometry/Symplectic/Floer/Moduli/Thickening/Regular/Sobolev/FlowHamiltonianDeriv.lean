/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.HamiltonianDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Hamiltonian vector field of a flow line along a variation of a thickened Floer trajectory

Let `v` be a variation of a thickened Floer trajectory `x`. On the cylinder `i`, the Floer equation
uses the Hamiltonian vector field of `σ.flowLineHamiltonian (v.flowLine τ i)`, which moves with
the parameter `τ` of the variation, since the flow line of the cylinder starts at `v.χ τ i`. This
file computes the derivative of this vector field in `τ` at `τ = 0`. It is the Hamiltonian
counterpart of `Floer.ThickenedTrajectory.Variation.hasDerivAt_toEndomorphism_J_flowLine`, in the
sibling file
`FlowStructureDeriv`, and its proofs follow those of that file.

## Main results

* `Floer.ThickenedTrajectory.Variation.hasDerivAt_hamiltonianVectorField_flowLine`: at a point `y`
  of `M`, the Hamiltonian vector field at `y` of the Hamiltonian along the flow line of the
  cylinder `i` at `(s₀, t)` has derivative
  `σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.χ 0 i)` at `τ = 0`. It is
  the chain rule, `Floer.JHSimplex.hasFDerivWithinAt_flowHamiltonianVectorField` composed with
  `τ ↦ v.χ τ i`, which stays in the simplex. `deriv_hamiltonianVectorField_flowLine` gives the
  derivative itself.
* `Floer.ThickenedTrajectory.Variation.contMDiff_hamiltonianVectorField_flowLine`: the same
  Hamiltonian vector field, as a section of the tangent bundle of `M` over `ℝ × M`, is smooth
  jointly in `τ` and the point `y` of `M`. It is
  `Floer.JHSimplex.contMDiffOn_flowHamiltonianVectorField` composed with `(τ, y) ↦ (v.χ τ i, y)`.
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
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory.Variation

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A} (v : x.Variation)

/-- Along a variation, the Hamiltonian vector field at a point `y` of `M` of the Hamiltonian along
the flow line of a cylinder at `(s₀, t)` is the Hamiltonian vector field along the flow lines of
the simplex at the starting point `v.χ τ i`. -/
theorem hamiltonianVectorField_flowLine_eq_flowHamiltonianVectorField (τ : ℝ)
    (i : Fin (x.domain.length + 1)) (s₀ t : ℝ) (y : M) :
    ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine τ i) (s₀, t)) y =
      σ.flowHamiltonianVectorField s₀ t y (v.χ τ i) := by
  rw [JHSimplex.flowHamiltonianVectorField_of_mem σ s₀ t y (v.mem_orderPolytope τ i),
    flowLine_def]

/-- **The derivative of the Hamiltonian vector field of a flow line along a variation.** At a
point `y` of `M`, the Hamiltonian vector field at `y` of the Hamiltonian along the flow line of the
cylinder `i` at `(s₀, t)` has derivative
`σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.χ 0 i)` at `τ = 0`. -/
theorem hasDerivAt_hamiltonianVectorField_flowLine (i : Fin (x.domain.length + 1)) (s₀ t : ℝ)
    (y : M) :
    HasDerivAt
      (fun τ ↦ ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine τ i) (s₀, t)) y)
      (σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.χ 0 i)) 0 := by
  have hcτ : HasDerivAt (fun τ ↦ v.χ τ i) (deriv v.χ 0 i) 0 :=
    hasDerivAt_pi.1 ((v.contDiff_χ.differentiable (by simp)).differentiableAt.hasDerivAt) i
  have hF := σ.hasFDerivWithinAt_flowHamiltonianVectorField s₀ t y (v.mem_orderPolytope 0 i)
  have h := (hF.comp_hasDerivWithinAt 0 hcτ.hasDerivWithinAt
    fun τ _ ↦ v.mem_orderPolytope τ i).hasDerivAt Filter.univ_mem
  rw [show v.χ 0 i = x.flowLine i 0 by rw [v.χ_zero]] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
    v.hamiltonianVectorField_flowLine_eq_flowHamiltonianVectorField τ i s₀ t y)

/-- The derivative at `τ = 0` of the Hamiltonian vector field at `y` of the Hamiltonian along the
flow line of the cylinder `i` of a variation at `(s₀, t)` is
`σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.χ 0 i)`. -/
theorem deriv_hamiltonianVectorField_flowLine (i : Fin (x.domain.length + 1)) (s₀ t : ℝ)
    (y : M) :
    deriv (fun τ ↦ ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine τ i) (s₀, t)) y)
        0 =
      σ.flowHamiltonianVectorFieldDeriv s₀ t y (x.flowLine i 0) (deriv v.χ 0 i) :=
  (v.hasDerivAt_hamiltonianVectorField_flowLine i s₀ t y).deriv

/-- **Joint smoothness of the Hamiltonian vector field of a flow line along a variation.** As a
section of the tangent bundle of `M` over `ℝ × M`, the Hamiltonian vector field at `y` of the
Hamiltonian along the flow line of the cylinder `i` of the variation at the parameter `τ`, at
`(s₀, t)`, is smooth jointly in `τ` and `y`. -/
theorem contMDiff_hamiltonianVectorField_flowLine (i : Fin (x.domain.length + 1)) (s₀ t : ℝ) :
    ContMDiff (𝓘(ℝ).prod I) I.tangent (⊤ : ℕ∞) fun p : ℝ × M ↦
      (⟨p.2, ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine p.1 i) (s₀, t)) p.2⟩ :
        TangentBundle I M) := by
  have hc : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ, Fin n → ℝ).prod I) (⊤ : ℕ∞)
      fun p : ℝ × M ↦ (v.χ p.1 i, p.2) :=
    ((contDiff_pi.1 v.contDiff_χ i).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ((σ.contMDiffOn_flowHamiltonianVectorField s₀ t).comp_contMDiff hc
    fun p ↦ ⟨v.mem_orderPolytope p.1 i, mem_univ _⟩).congr fun p ↦ ?_
  rw [Function.comp_apply, v.hamiltonianVectorField_flowLine_eq_flowHamiltonianVectorField]

end ThickenedTrajectory.Variation

end Floer

end SymplecticGeometry

end
