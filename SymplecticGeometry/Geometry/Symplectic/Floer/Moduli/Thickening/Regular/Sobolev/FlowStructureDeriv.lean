/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.StructureDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity

/-!
# The structure of a flow line along a variation of a thickened Floer trajectory

Let `v` be a variation of a thickened Floer trajectory `x`. On a sphere of `x` attached to the
cylinder `i` at a point with coordinate `s₀`, the thickened equation uses the structure
`σ.J ((v.flowLine τ i).curve s₀)` of the flow line of the cylinder at that time, which moves with
the parameter `τ` of the variation. This file gives what the comparison of the linearization on
the spheres with a real Cauchy–Riemann operator needs of this motion. The statements hold for
every cylinder `i` and every time `s₀`; on a sphere `a` they are used with
`i = x.domain.attachedIndex a` and `s₀ = (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1`.

## Main results

* `Floer.ThickenedTrajectory.Variation.hasDerivAt_toEndomorphism_J_flowLine`: at a point `q` of
  `M`, the structure `(σ.J ((v.flowLine τ i).curve s₀)).toEndomorphism q` has derivative
  `σ.flowStructureDeriv s₀ q (x.flowLine i 0) (deriv v.χ 0 i)` at `τ = 0`: the derivative of the
  structure along the flow lines in the starting point (`Floer.JHSimplex.flowStructureDeriv`),
  in the direction in which the variation moves the starting point of the flow line of the
  cylinder. It is the chain rule, `Floer.JHSimplex.hasFDerivWithinAt_flowStructure` composed with
  `τ ↦ v.χ τ i`, which stays in the simplex. `deriv_toEndomorphism_J_flowLine` gives the
  derivative itself.
* `Floer.ThickenedTrajectory.Variation.contMDiffAt_inCoordinates_toEndomorphism_J_flowLine`: the
  structure `σ.J ((v.flowLine τ i).curve s₀)` at `y`, read in the tangent coordinates at `q₀`, is
  smooth in `(τ, y)` at every point `(τ₀, y₀)` with `y₀` in the source of the chart at `q₀`.
  Through `mdifferentiableAt`, this is the hypothesis on the moving structure in
  `StableMap.sectionDeriv_eq_sectionDeriv_add_smul_mfderiv_comp`, with the parameter `τ`. It
  follows from `Floer.JHSimplex.contMDiffAt_inCoordinates_toEndomorphism_J_comp`, since the point
  at time `s₀` of the flow line is smooth in `τ`
  (`Floer.ThickenedTrajectory.Variation.contDiff_flowLine_apply`, which rests on
  `Floer.contDiffOn_simplexFlow_comp`).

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
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory.Variation

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A} (v : x.Variation)

/-- Along a variation, the structure of the flow line of a cylinder at a fixed time, at a point
of `M`, is the structure along the flow lines of the simplex at the starting point `v.χ τ i`. -/
theorem toEndomorphism_J_flowLine_eq_flowStructure (τ : ℝ) (i : Fin (x.domain.length + 1))
    (s₀ : ℝ) (y : M) :
    (σ.J ((v.flowLine τ i).curve s₀)).toEndomorphism y = σ.flowStructure s₀ y (v.χ τ i) := by
  rw [JHSimplex.flowStructure_of_mem σ s₀ y (v.mem_orderPolytope τ i), flowLine_def]

/-- **The derivative of the structure of a flow line along a variation.** At a point `y` of `M`,
the structure at `y` of the point at time `s₀` of the flow line of the cylinder `i` has
derivative `σ.flowStructureDeriv s₀ y (x.flowLine i 0) (deriv v.χ 0 i)` at `τ = 0`. -/
theorem hasDerivAt_toEndomorphism_J_flowLine (i : Fin (x.domain.length + 1)) (s₀ : ℝ) (y : M) :
    HasDerivAt (fun τ ↦ (σ.J ((v.flowLine τ i).curve s₀)).toEndomorphism y)
      (σ.flowStructureDeriv s₀ y (x.flowLine i 0) (deriv v.χ 0 i)) 0 := by
  have hcτ : HasDerivAt (fun τ ↦ v.χ τ i) (deriv v.χ 0 i) 0 :=
    hasDerivAt_pi.1 ((v.contDiff_χ.differentiable (by simp)).differentiableAt.hasDerivAt) i
  have hF := σ.hasFDerivWithinAt_flowStructure s₀ y (v.mem_orderPolytope 0 i)
  have h := (hF.comp_hasDerivWithinAt 0 hcτ.hasDerivWithinAt
    fun τ _ ↦ v.mem_orderPolytope τ i).hasDerivAt Filter.univ_mem
  rw [show v.χ 0 i = x.flowLine i 0 by rw [v.χ_zero]] at h
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ v.toEndomorphism_J_flowLine_eq_flowStructure τ i s₀ y)

/-- The derivative at `τ = 0` of the structure at `y` of the point at time `s₀` of the flow line
of the cylinder `i` of a variation is `σ.flowStructureDeriv s₀ y (x.flowLine i 0) (deriv v.χ 0 i)`.
-/
theorem deriv_toEndomorphism_J_flowLine (i : Fin (x.domain.length + 1)) (s₀ : ℝ) (y : M) :
    deriv (fun τ ↦ (σ.J ((v.flowLine τ i).curve s₀)).toEndomorphism y) 0 =
      σ.flowStructureDeriv s₀ y (x.flowLine i 0) (deriv v.χ 0 i) :=
  (v.hasDerivAt_toEndomorphism_J_flowLine i s₀ y).deriv

/-- **Joint smoothness of the structure of a flow line along a variation, in tangent
coordinates.** The structure `σ.J ((v.flowLine τ i).curve s₀)` at `y`, read in the tangent
coordinates at `q₀`, is smooth in `(τ, y)` at `(τ₀, y₀)` for every parameter `τ₀` and every point
`y₀` of the source of the chart at `q₀`, in particular at `(0, q₀)`. -/
theorem contMDiffAt_inCoordinates_toEndomorphism_J_flowLine (i : Fin (x.domain.length + 1))
    (s₀ : ℝ) (q₀ : M) (τ₀ : ℝ) {y₀ : M} (hy₀ : y₀ ∈ (extChartAt I q₀).source) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) (⊤ : ℕ∞)
      (fun y : ℝ × M ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) q₀
        y.2 q₀ y.2 ((σ.J ((v.flowLine y.1 i).curve s₀)).toEndomorphism y.2)) (τ₀, y₀) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ ((v.flowLine τ i).curve s₀ : Fin n → ℝ)) := by
    simp only [SimplexFlowLine.coe_curve_apply]
    exact (v.contDiff_flowLine_apply i).comp (contDiff_id.prodMk contDiff_const)
  exact σ.contMDiffAt_inCoordinates_toEndomorphism_J_comp hg q₀ τ₀ hy₀

end ThickenedTrajectory.Variation

end Floer

end SymplecticGeometry

end
