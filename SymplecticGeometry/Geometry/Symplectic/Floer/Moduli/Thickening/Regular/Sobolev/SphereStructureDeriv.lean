/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.StructureDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineVariation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds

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
  `σ.flowStructureDeriv s₀ q (x.flowLine i 0) (deriv v.c 0 i)` at `τ = 0`: the derivative of the
  structure along the flow lines in the starting point (`Floer.JHSimplex.flowStructureDeriv`),
  in the direction in which the variation moves the starting point of the flow line of the
  cylinder. It is the chain rule, `Floer.JHSimplex.hasFDerivWithinAt_flowStructure` composed with
  `τ ↦ v.c τ i`, which stays in the simplex. `deriv_toEndomorphism_J_flowLine` gives the
  derivative itself.
* `Floer.ThickenedTrajectory.Variation.eventually_flowStructureDeriv_eq_zero_atTop`,
  `Floer.ThickenedTrajectory.Variation.eventually_flowStructureDeriv_eq_zero_atBot`: this
  derivative is `0` for `s₀` (respectively `-s₀`) large, uniformly in the point of `M`. The flow
  lines of a variation keep their vertices, so near `τ = 0` and for `|s₀|` large the structure
  along them is that of a vertex (`Floer.JHSimplex.eventually_J_eq_vertexJ_prod_atTop`, and its
  version at `-∞`).
* `Floer.ThickenedTrajectory.Variation.contDiffAt_almostComplexInChartAt_J_flowLine`: the family
  `(τ, y) ↦ σ.J ((v.flowLine τ i).curve s₀)` at `y`, read in the chart at `q`
  (`TauCeti.Floer.almostComplexInChartAt`), is smooth at every point of `ℝ` times the target of
  the chart, in particular at `(0, extChartAt I q q)`. It follows from
  `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`, since the point at time `s₀` of the
  flow line is smooth in `τ` (`Floer.ThickenedTrajectory.Variation.contDiff_flowLine_apply`, which
  rests on `Floer.contDiffOn_simplexFlow_comp`).
* `Floer.ThickenedTrajectory.Variation.contMDiffAt_inCoordinates_toEndomorphism_J_flowLine`: the
  same structure at `y`, read in the tangent coordinates at `q₀`, is smooth in `(τ, y)` at every
  point `(τ₀, y₀)` with `y₀` in the source of the chart at `q₀`. Through `mdifferentiableAt`, this
  is the hypothesis on the moving structure in
  `StableMap.sectionDeriv_eq_sectionDeriv_add_smul_mfderiv_comp`, with the parameter `τ`. It
  follows from the above and
  `TauCeti.Floer.contMDiffAt_inCoordinates_of_contDiffAt_almostComplexInChartAt`.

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

/-- Along a variation, the structure of the flow line of a cylinder at a fixed time, at a point
of `M`, is the structure along the flow lines of the simplex at the starting point `v.c τ i`. -/
theorem toEndomorphism_J_flowLine_eq_flowStructure (τ : ℝ) (i : Fin (x.domain.length + 1))
    (s₀ : ℝ) (y : M) :
    (σ.J ((v.flowLine τ i).curve s₀)).toEndomorphism y = σ.flowStructure s₀ y (v.c τ i) := by
  rw [JHSimplex.flowStructure_of_mem σ s₀ y (v.mem_orderPolytope τ i), flowLine_def]

/-- **The derivative of the structure of a flow line along a variation.** At a point `y` of `M`,
the structure at `y` of the point at time `s₀` of the flow line of the cylinder `i` has
derivative `σ.flowStructureDeriv s₀ y (x.flowLine i 0) (deriv v.c 0 i)` at `τ = 0`. -/
theorem hasDerivAt_toEndomorphism_J_flowLine (i : Fin (x.domain.length + 1)) (s₀ : ℝ) (y : M) :
    HasDerivAt (fun τ ↦ (σ.J ((v.flowLine τ i).curve s₀)).toEndomorphism y)
      (σ.flowStructureDeriv s₀ y (x.flowLine i 0) (deriv v.c 0 i)) 0 := by
  have hcτ : HasDerivAt (fun τ ↦ v.c τ i) (deriv v.c 0 i) 0 :=
    hasDerivAt_pi.1 ((v.contDiff_c.differentiable (by simp)).differentiableAt.hasDerivAt) i
  have hF := σ.hasFDerivWithinAt_flowStructure s₀ y (v.mem_orderPolytope 0 i)
  have h := (hF.comp_hasDerivWithinAt 0 hcτ.hasDerivWithinAt
    fun τ _ ↦ v.mem_orderPolytope τ i).hasDerivAt Filter.univ_mem
  rw [show v.c 0 i = x.flowLine i 0 by rw [v.c_zero]] at h
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ v.toEndomorphism_J_flowLine_eq_flowStructure τ i s₀ y)

/-- The derivative at `τ = 0` of the structure at `y` of the point at time `s₀` of the flow line
of the cylinder `i` of a variation is `σ.flowStructureDeriv s₀ y (x.flowLine i 0) (deriv v.c 0 i)`.
-/
theorem deriv_toEndomorphism_J_flowLine (i : Fin (x.domain.length + 1)) (s₀ : ℝ) (y : M) :
    deriv (fun τ ↦ (σ.J ((v.flowLine τ i).curve s₀)).toEndomorphism y) 0 =
      σ.flowStructureDeriv s₀ y (x.flowLine i 0) (deriv v.c 0 i) :=
  (v.hasDerivAt_toEndomorphism_J_flowLine i s₀ y).deriv

/-- **The derivative of the structure of a flow line along a variation vanishes near `+∞`.** For
`s₀` large, the derivative at `τ = 0` of the structure at `y` of the point at time `s₀` of the
flow line of the cylinder `i` is `0`, for every `y`. -/
theorem eventually_flowStructureDeriv_eq_zero_atTop (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s₀ in Filter.atTop, ∀ y : M,
      σ.flowStructureDeriv s₀ y (x.flowLine i 0) (deriv v.c 0 i) = 0 := by
  have h := σ.eventually_J_eq_vertexJ_prod_atTop (ℓ := fun τ ↦ v.flowLine τ i) (τ₀ := 0)
    (v.contDiff_flowLine_apply_zero i).continuous.continuousAt
    (Filter.Eventually.of_forall fun τ ↦ by rw [endVertex_flowLine, endVertex_flowLine])
  rw [Filter.prod_comm, Filter.eventually_map] at h
  filter_upwards [h.curry] with s₀ hs y
  refine (v.hasDerivAt_toEndomorphism_J_flowLine i s₀ y).unique
    (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (F := E →L[ℝ] E) 0
      ((σ.vertexJ (v.flowLine 0 i).endVertex).toEndomorphism y))
      (hs.mono fun τ hτ ↦ ?_))
  simp only [Prod.swap_prod_mk] at hτ
  simp only [hτ]
  -- The two sides differ only in reading `TangentSpace I y` as `E`.
  rfl

/-- **The derivative of the structure of a flow line along a variation vanishes near `-∞`.** For
`-s₀` large, the derivative at `τ = 0` of the structure at `y` of the point at time `s₀` of the
flow line of the cylinder `i` is `0`, for every `y`. -/
theorem eventually_flowStructureDeriv_eq_zero_atBot (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s₀ in Filter.atBot, ∀ y : M,
      σ.flowStructureDeriv s₀ y (x.flowLine i 0) (deriv v.c 0 i) = 0 := by
  have h := σ.eventually_J_eq_vertexJ_prod_atBot (ℓ := fun τ ↦ v.flowLine τ i) (τ₀ := 0)
    (v.contDiff_flowLine_apply_zero i).continuous.continuousAt
    (Filter.Eventually.of_forall fun τ ↦ by rw [startVertex_flowLine, startVertex_flowLine])
  rw [Filter.prod_comm, Filter.eventually_map] at h
  filter_upwards [h.curry] with s₀ hs y
  refine (v.hasDerivAt_toEndomorphism_J_flowLine i s₀ y).unique
    (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (F := E →L[ℝ] E) 0
      ((σ.vertexJ (v.flowLine 0 i).startVertex).toEndomorphism y))
      (hs.mono fun τ hτ ↦ ?_))
  simp only [Prod.swap_prod_mk] at hτ
  simp only [hτ]
  -- The two sides differ only in reading `TangentSpace I y` as `E`.
  rfl

/-- **Joint smoothness of the structure of a flow line along a variation, in a chart.** The
family `(τ, y) ↦ σ.J ((v.flowLine τ i).curve s₀)` at `y`, read in the chart at `q₀`, is smooth at
`(τ₀, z)` for every parameter `τ₀` and every point `z` of the target of the chart; in particular
at `(0, extChartAt I q₀ q₀)`. -/
theorem contDiffAt_almostComplexInChartAt_J_flowLine (i : Fin (x.domain.length + 1)) (s₀ : ℝ)
    (q₀ : M) (τ₀ : ℝ) {z : E} (hz : z ∈ (extChartAt I q₀).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I q₀
      fun τ y ↦ (σ.J ((v.flowLine τ i).curve s₀)).almostComplexStructureAt y) (τ₀, z) := by
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ ↦ ((v.flowLine τ i).curve s₀ : Fin n → ℝ)) univ := by
    simp only [SimplexFlowLine.coe_curve_apply]
    exact ((v.contDiff_flowLine_apply i).comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  exact (σ.contDiffOn_almostComplexInChartAt_J_comp hg q₀).contDiffAt
    (prod_mem_nhds Filter.univ_mem ((isOpen_extChartAt_target q₀).mem_nhds hz))

/-- **Joint smoothness of the structure of a flow line along a variation, in tangent
coordinates.** The structure `σ.J ((v.flowLine τ i).curve s₀)` at `y`, read in the tangent
coordinates at `q₀`, is smooth in `(τ, y)` at `(τ₀, y₀)` for every parameter `τ₀` and every point
`y₀` of the source of the chart at `q₀`, in particular at `(0, q₀)`. -/
theorem contMDiffAt_inCoordinates_toEndomorphism_J_flowLine (i : Fin (x.domain.length + 1))
    (s₀ : ℝ) (q₀ : M) (τ₀ : ℝ) {y₀ : M} (hy₀ : y₀ ∈ (extChartAt I q₀).source) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) (⊤ : ℕ∞)
      (fun y : ℝ × M ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) q₀
        y.2 q₀ y.2 ((σ.J ((v.flowLine y.1 i).curve s₀)).toEndomorphism y.2)) (τ₀, y₀) := by
  refine (TauCeti.Floer.contMDiffAt_inCoordinates_of_contDiffAt_almostComplexInChartAt hy₀
    (v.contDiffAt_almostComplexInChartAt_J_flowLine i s₀ q₀ τ₀
      ((extChartAt I q₀).map_source hy₀))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    LinearMap.toContinuousLinearMap_coe]

end ThickenedTrajectory.Variation

end Floer

end SymplecticGeometry

end
