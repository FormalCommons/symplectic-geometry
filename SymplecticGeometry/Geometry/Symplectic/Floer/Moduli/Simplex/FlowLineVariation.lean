/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.Deriv.Const

/-!
# Families of flow lines on a simplex with fixed vertices

A variation of a Floer trajectory over a simplex moves the flow line of each cylinder,
`Floer.SimplexFlowLine.through (c τ) _`, through a family `c τ` of points of the simplex, while
the start and end vertices of the line stay fixed, so that the breaking and the orbits at the
ends do not change. This file gives the derivative of the curves of such a family in the
parameter and its decay at both ends.

The flow acts on each coordinate by `simplexFlowCoord s`, which is not linear in the initial
value. On `(-1, 1)` it is `y ↦ (2 / π) arctan (e tan (π y / 2))`, with `e = exp (-π² s)`, whose
derivative is `e / (cos² (π y / 2) + e² sin² (π y / 2))`. This tends to `0` as `s → ∞` for every
such `y`, and as `s → -∞` for `y ∈ (0, 1)` (`Floer.hasDerivAt_simplexFlowCoord_right`,
`Floer.tendsto_deriv_simplexFlowCoord_atTop`, `Floer.tendsto_deriv_simplexFlowCoord_atBot`, in
`Simplex.Flow`). A family of lines with fixed vertices has the same coordinates equal to `0` and
to `1` near each parameter (`Floer.SimplexFlowLine.startVertex_eq_startVertex_iff`,
`Floer.SimplexFlowLine.endVertex_eq_endVertex_iff`, in `Simplex.FlowLine`), and those
coordinates do not move. The other coordinates lie in `(0, 1)`, where the chain rule applies. So
the derivative in the parameter of the point at time `s` of the line tends to `0` as `s → ±∞`.

The vanishing of the derivatives of the Floer data along the flow lines for `|s|` large, in
every direction of the simplex, needs no fixed vertices:
`Floer.JHSimplex.eventually_flowStructureDeriv_eq_zero_atTop` (in `Simplex.StructureDeriv`),
`Floer.JHSimplex.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atTop` (in
`Simplex.HamiltonianDeriv`) and their versions at `-∞`, which rest on
`Floer.SimplexFlowLine.eventually_eventually_curveThrough_atTop` and its version at `-∞`.

The smoothness of the curves in the parameter and the time is `Floer.contDiffOn_simplexFlow_comp`,
and that of the Floer data along them is
`Floer.JHSimplex.contDiffOn_almostComplexInChartAt_uncurry_cylinderJ` and
`Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt`; these hold for
any smooth family of points of the simplex, with or without fixed vertices. A constant line, and
every line for `n = 0`, does not move (`Floer.SimplexFlowLine.eq_of_startVertex_eq_endVertex`, and
the instance `Subsingleton (Floer.SimplexFlowLine 0)`, both in `Simplex.FlowLine`).

## Main results

* `Floer.SimplexFlowLine.hasDerivAt_apply_of_eventually_endVertex_eq`: the derivative in the
  parameter of the point at time `s` of a family of flow lines whose end vertex is fixed.
* `Floer.SimplexFlowLine.tendsto_deriv_apply_atTop`,
  `Floer.SimplexFlowLine.tendsto_deriv_apply_atBot`: its decay as `s → ±∞`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families
  of Floer data indexed by simplices.
-/

public section

open Filter Set TauCeti Real
open scoped Topology

namespace SymplecticGeometry

namespace Floer

namespace SimplexFlowLine

variable {n : ℕ}

/-! ### Families of flow lines with fixed vertices -/

section Family

variable {X : Type*} [TopologicalSpace X] {ℓ : X → SimplexFlowLine n} {τ₀ : X}

/-- In a family of flow lines whose end vertex is that at `τ₀` near `τ₀`, a coordinate equal to
`1` at `τ₀` is `1` on every line near `τ₀`, at every time. -/
theorem eventually_apply_eq_one (he : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).endVertex = (ℓ τ₀).endVertex)
    {k : Fin n} (hk : ℓ τ₀ 0 k = 1) : ∀ᶠ τ in 𝓝 τ₀, ∀ s, ℓ τ s k = 1 := by
  filter_upwards [he] with τ hτ s
  rwa [apply_eq_one_iff, endVertex_eq_endVertex_iff.1 hτ]

/-- In a family of flow lines whose start vertex is that at `τ₀` near `τ₀`, a coordinate equal
to `0` at `τ₀` is `0` on every line near `τ₀`, at every time. -/
theorem eventually_apply_eq_zero (hs : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).startVertex = (ℓ τ₀).startVertex)
    {k : Fin n} (hk : ℓ τ₀ 0 k = 0) : ∀ᶠ τ in 𝓝 τ₀, ∀ s, ℓ τ s k = 0 := by
  have h0 (τ : X) : 0 ≤ ℓ τ 0 k := ((ℓ τ).apply_mem_Icc 0 k).1
  filter_upwards [hs] with τ hτ s
  have h := startVertex_eq_startVertex_iff.1 hτ k
  rw [(h0 τ).lt_iff_ne', (h0 τ₀).lt_iff_ne', ne_eq, ne_eq, not_iff_not] at h
  rw [apply_eq_zero_iff, h, hk]

end Family

/-! ### The derivative of a family of flow lines in the parameter -/

section Deriv

variable {ℓ : ℝ → SimplexFlowLine n} {τ₀ : ℝ}

/-- **The derivative of a family of flow lines in the parameter.** If the point at time `0` of
the line at `τ` has derivative `c'` at `τ₀`, and the end vertex is that at `τ₀` near `τ₀`, then
the point at time `s` has derivative `(deriv (simplexFlowCoord s) (ℓ τ₀ 0 k) * c' k)_k` at
`τ₀`. A coordinate equal to `1` at `τ₀` stays `1` near `τ₀`, so there `c' k = 0`, and the
entry is `0`. -/
theorem hasDerivAt_apply_of_eventually_endVertex_eq {c' : Fin n → ℝ}
    (hc : HasDerivAt (fun τ ↦ ℓ τ 0) c' τ₀)
    (he : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).endVertex = (ℓ τ₀).endVertex) (s : ℝ) :
    HasDerivAt (fun τ ↦ ℓ τ s) (fun k ↦ deriv (simplexFlowCoord s) (ℓ τ₀ 0 k) * c' k) τ₀ := by
  refine hasDerivAt_pi.2 fun k ↦ ?_
  have hck : HasDerivAt (fun τ ↦ ℓ τ 0 k) (c' k) τ₀ := hasDerivAt_pi.1 hc k
  have hk := (ℓ τ₀).apply_mem_Icc 0 k
  by_cases h : ℓ τ₀ 0 k = 1
  · have hev := eventually_apply_eq_one he h
    rw [hck.eq_zero_of_eventually_const (hev.mono fun _ hτ ↦ hτ 0), mul_zero]
    exact (hasDerivAt_const τ₀ (1 : ℝ)).congr_of_eventuallyEq (hev.mono fun _ hτ ↦ hτ s)
  have hy : ℓ τ₀ 0 k ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hk.1], lt_of_le_of_ne hk.2 h⟩
  refine ((hasDerivAt_simplexFlowCoord_right s hy).differentiableAt.hasDerivAt.comp τ₀
    hck).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [apply_eq_simplexFlow (ℓ τ) s, simplexFlow_apply]

/-- **Decay at `∞` of the derivative of a family of flow lines.** If the point at time `0` of the
line at `τ` is differentiable at `τ₀`, and the end vertex is that at `τ₀` near `τ₀`, then the
derivative at `τ₀` of the point at time `s` tends to `0` as `s → ∞`. -/
theorem tendsto_deriv_apply_atTop (hc : DifferentiableAt ℝ (fun τ ↦ ℓ τ 0) τ₀)
    (he : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).endVertex = (ℓ τ₀).endVertex) :
    Tendsto (fun s ↦ deriv (fun τ ↦ ℓ τ s) τ₀) atTop (𝓝 0) := by
  refine Tendsto.congr (fun s ↦
    (hasDerivAt_apply_of_eventually_endVertex_eq hc.hasDerivAt he s).deriv.symm) ?_
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  have hk := (ℓ τ₀).apply_mem_Icc 0 k
  by_cases h : ℓ τ₀ 0 k = 1
  · simp [(hasDerivAt_pi.1 hc.hasDerivAt k).eq_zero_of_eventually_const
      ((eventually_apply_eq_one he h).mono fun _ hτ ↦ hτ 0)]
  simpa using (tendsto_deriv_simplexFlowCoord_atTop
    ⟨by linarith [hk.1], lt_of_le_of_ne hk.2 h⟩).mul_const (deriv (fun τ ↦ ℓ τ 0) τ₀ k)

/-- **Decay at `-∞` of the derivative of a family of flow lines.** If the point at time `0` of
the line at `τ` is differentiable at `τ₀`, and both vertices are those at `τ₀` near `τ₀`, then
the derivative at `τ₀` of the point at time `s` tends to `0` as `s → -∞`. -/
theorem tendsto_deriv_apply_atBot (hc : DifferentiableAt ℝ (fun τ ↦ ℓ τ 0) τ₀)
    (hs : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).startVertex = (ℓ τ₀).startVertex)
    (he : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).endVertex = (ℓ τ₀).endVertex) :
    Tendsto (fun s ↦ deriv (fun τ ↦ ℓ τ s) τ₀) atBot (𝓝 0) := by
  refine Tendsto.congr (fun s ↦
    (hasDerivAt_apply_of_eventually_endVertex_eq hc.hasDerivAt he s).deriv.symm) ?_
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  have hk := (ℓ τ₀).apply_mem_Icc 0 k
  have hck := hasDerivAt_pi.1 hc.hasDerivAt k
  by_cases h1 : ℓ τ₀ 0 k = 1
  · simp [hck.eq_zero_of_eventually_const ((eventually_apply_eq_one he h1).mono fun _ hτ ↦ hτ 0)]
  by_cases h0 : ℓ τ₀ 0 k = 0
  · simp [hck.eq_zero_of_eventually_const ((eventually_apply_eq_zero hs h0).mono fun _ hτ ↦ hτ 0)]
  simpa using (tendsto_deriv_simplexFlowCoord_atBot
    ⟨lt_of_le_of_ne hk.1 (Ne.symm h0), lt_of_le_of_ne hk.2 h1⟩).mul_const
    (deriv (fun τ ↦ ℓ τ 0) τ₀ k)

end Deriv

end SimplexFlowLine

end Floer

end SymplecticGeometry

end
