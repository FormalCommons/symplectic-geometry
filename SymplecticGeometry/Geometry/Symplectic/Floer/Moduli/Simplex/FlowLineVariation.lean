/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import SymplecticGeometry.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Calculus.Deriv.Const

/-!
# Families of flow lines on a simplex with fixed vertices

A variation of a Floer trajectory over a simplex moves the flow line of each cylinder,
`Floer.SimplexFlowLine.through (c τ) _`, through a family `c τ` of points of the simplex, while
the start and end vertices of the line stay fixed, so that the breaking and the orbits at the
ends do not change. This file gives what such a family needs: the derivative of the curves in the
parameter and its decay at both ends, and the behaviour of the Floer data along the family.

The flow acts on each coordinate by `simplexFlowCoord s`, which is not linear in the initial
value. On `(-1, 1)` it is `y ↦ (2 / π) arctan (e tan (π y / 2))`, with `e = exp (-π² s)`, whose
derivative is `e / (cos² (π y / 2) + e² sin² (π y / 2))`
(`Floer.hasDerivAt_simplexFlowCoord_right`). This tends to `0` as `s → ∞` for every such `y`, and
as `s → -∞` for `y ∈ (0, 1)`. A family of lines with fixed vertices has the same coordinates
equal to `0` and to `1` near each parameter (`Floer.SimplexFlowLine.startVertex_eq_startVertex_iff`,
`Floer.SimplexFlowLine.endVertex_eq_endVertex_iff`), and those coordinates do not move. The other
coordinates lie in `(0, 1)`, where the chain rule applies. So the derivative in the parameter of
the point at time `s` of the line tends to `0` as `s → ±∞`.

Near a parameter the family also converges to its end vertices uniformly in the parameter: the
moving coordinates stay away from `1` (from `0`) near the parameter, and the flow is monotone in
the initial value. Since the Floer data `σ` are constant near each vertex, `σ.J` and
`σ.flowLineHamiltonian` along the family are, for `|s|` large and the parameter near the given
one, equal to the data at the end vertex. In particular their derivatives in the parameter vanish
there.

The smoothness of the curves in the parameter and the time is `Floer.contDiffOn_simplexFlow_comp`,
and that of the Floer data along them is
`Floer.JHSimplex.contDiffOn_almostComplexInChartAt_uncurry_cylinderJ` and
`Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt`; these hold for
any smooth family of points of the simplex, with or without fixed vertices. A constant line, and
every line for `n = 0`, does not move (`Floer.SimplexFlowLine.eq_of_startVertex_eq_endVertex`, and
the instance `Subsingleton (Floer.SimplexFlowLine 0)`).

## Main results

* `Floer.hasDerivAt_simplexFlowCoord_right`, `Floer.tendsto_deriv_simplexFlowCoord_atTop`,
  `Floer.tendsto_deriv_simplexFlowCoord_atBot`: the derivative of the flow on a coordinate in the
  initial value, and its decay.
* `Floer.SimplexFlowLine.hasDerivAt_apply_of_eventually_endVertex_eq`: the derivative in the
  parameter of the point at time `s` of a family of flow lines whose end vertex is fixed.
* `Floer.SimplexFlowLine.tendsto_deriv_apply_atTop`,
  `Floer.SimplexFlowLine.tendsto_deriv_apply_atBot`: its decay as `s → ±∞`.
* `Floer.SimplexFlowLine.tendsto_prod_atTop`, `Floer.SimplexFlowLine.tendsto_prod_atBot`: the
  convergence to the end vertices, uniform near a parameter.
* `Floer.JHSimplex.eventually_J_eq_vertexJ_prod_atTop`,
  `Floer.JHSimplex.eventually_flowLineHamiltonian_eq_prod_atTop` and their versions at `-∞`: the
  Floer data along the family near the ends, and
  `Floer.JHSimplex.eventually_hasFDerivAt_flowLineHamiltonian_atTop`,
  `Floer.JHSimplex.eventually_hasFDerivAt_flowLineHamiltonian_atBot`: the derivative of the
  Hamiltonian in the parameter is `0` for `|s|` large.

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

/-! ### The derivative of the flow in the initial value -/

/-- The derivative of the flow on a coordinate, `simplexFlowCoord s`, at an initial value
`y ∈ (-1, 1)`: it is `e / (cos² (π y / 2) + e² sin² (π y / 2))` for `e = exp (-π² s)`. -/
theorem hasDerivAt_simplexFlowCoord_right (s : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (simplexFlowCoord s)
      (exp (-π ^ 2 * s) / (cos (π * y / 2) ^ 2 + exp (-π ^ 2 * s) ^ 2 * sin (π * y / 2) ^ 2))
      y := by
  have hc : cos (π * y / 2) ≠ 0 := (cos_pos_of_mem_Ioo (pi_mul_div_two_mem_Ioo_of_mem_Ioo hy)).ne'
  have ht := (hasDerivAt_tan hc).comp y (((hasDerivAt_id y).const_mul π).div_const 2)
  have hd := ((ht.const_mul (exp (-π ^ 2 * s))).arctan).const_mul (2 / π)
  -- on the open set `(-1, 1)` the flow is given by the formula for initial values other than `1`
  have heq : simplexFlowCoord s =ᶠ[𝓝 y]
      fun y ↦ 2 / π * arctan (exp (-π ^ 2 * s) * tan (π * y / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact simplexFlowCoord_of_ne_one s hz.2.ne
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [Function.comp_def, id, tan_eq_sin_div_cos]
  have := pi_pos.ne'
  field_simp

theorem deriv_simplexFlowCoord_right (s : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    deriv (simplexFlowCoord s) y =
      exp (-π ^ 2 * s) / (cos (π * y / 2) ^ 2 + exp (-π ^ 2 * s) ^ 2 * sin (π * y / 2) ^ 2) :=
  (hasDerivAt_simplexFlowCoord_right s hy).deriv

/-- As the time goes to `∞`, the derivative of the flow on a coordinate at an initial value in
`(-1, 1)` tends to `0`. -/
theorem tendsto_deriv_simplexFlowCoord_atTop {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun s ↦ deriv (simplexFlowCoord s) y) atTop (𝓝 0) := by
  have hc : 0 < cos (π * y / 2) := cos_pos_of_mem_Ioo (pi_mul_div_two_mem_Ioo_of_mem_Ioo hy)
  have hexp : Tendsto (fun s : ℝ ↦ exp (-π ^ 2 * s)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [pi_pos]))
  have h := hexp.div (((hexp.pow 2).mul_const (sin (π * y / 2) ^ 2)).const_add
    (cos (π * y / 2) ^ 2)) (by positivity)
  simp only [zero_div] at h
  exact h.congr fun s ↦ (deriv_simplexFlowCoord_right s hy).symm

/-- As the time goes to `-∞`, the derivative of the flow on a coordinate at an initial value in
`(0, 1)` tends to `0`. At the initial value `0` it is `exp (-π² s)`, which does not. -/
theorem tendsto_deriv_simplexFlowCoord_atBot {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun s ↦ deriv (simplexFlowCoord s) y) atBot (𝓝 0) := by
  have hy' : y ∈ Ioo (-1 : ℝ) 1 := ⟨neg_one_lt_zero.trans hy.1, hy.2⟩
  have hS : 0 < sin (π * y / 2) ^ 2 := by
    have := hy.1
    have : 0 < sin (π * y / 2) := sin_pos_of_pos_of_lt_pi (by positivity)
      ((pi_mul_div_two_mem_Ioo_of_mem_Ioo hy').2.trans (by linarith [pi_pos]))
    positivity
  have hexp : Tendsto (fun s : ℝ ↦ exp (-π ^ 2 * s)) atBot atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (by nlinarith [pi_pos]))
  have hup : Tendsto (fun s : ℝ ↦ (exp (-π ^ 2 * s) * sin (π * y / 2) ^ 2)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hexp.atTop_mul_const hS)
  -- the derivative lies between `0` and `(e sin² (π y / 2))⁻¹`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun s ↦ ?_)
    fun s ↦ ?_
  · rw [deriv_simplexFlowCoord_right s hy']
    positivity
  · rw [deriv_simplexFlowCoord_right s hy']
    have := exp_pos (-π ^ 2 * s)
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (cos (π * y / 2))]

namespace SimplexFlowLine

variable {n : ℕ}

/-! ### Flow lines with given vertices -/

/-- For `n = 0` the simplex is a point, and there is only one flow line. -/
instance : Subsingleton (SimplexFlowLine 0) :=
  ⟨fun _ _ ↦ ext_apply_zero (Subsingleton.elim _ _)⟩

/-- Two flow lines have the same start vertex exactly when the same coordinates of their points
at time `0` are positive. -/
theorem startVertex_eq_startVertex_iff {ℓ₁ ℓ₂ : SimplexFlowLine n} :
    ℓ₁.startVertex = ℓ₂.startVertex ↔ ∀ k, (0 < ℓ₁ 0 k ↔ 0 < ℓ₂ 0 k) := by
  refine ⟨fun h k ↦ by rw [apply_pos_iff_le_startVertex_add, apply_pos_iff_le_startVertex_add, h],
    fun h ↦ Fin.ext ?_⟩
  rw [val_startVertex ℓ₁ 0, val_startVertex ℓ₂ 0]
  exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ h k)

/-- Two flow lines have the same end vertex exactly when the same coordinates of their points at
time `0` are equal to `1`. -/
theorem endVertex_eq_endVertex_iff {ℓ₁ ℓ₂ : SimplexFlowLine n} :
    ℓ₁.endVertex = ℓ₂.endVertex ↔ ∀ k, (ℓ₁ 0 k = 1 ↔ ℓ₂ 0 k = 1) := by
  refine ⟨fun h k ↦ by
      rw [apply_eq_one_iff_le_endVertex_add, apply_eq_one_iff_le_endVertex_add, h],
    fun h ↦ Fin.ext ?_⟩
  rw [val_endVertex ℓ₁ 0, val_endVertex ℓ₂ 0]
  exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ h k)

/-- A constant flow line is the only flow line with its start and end vertices: a family of flow
lines with fixed vertices through a constant line does not move. -/
theorem eq_of_startVertex_eq_endVertex {ℓ₁ ℓ₂ : SimplexFlowLine n}
    (h : ℓ₁.startVertex = ℓ₁.endVertex) (hs : ℓ₂.startVertex = ℓ₁.startVertex)
    (he : ℓ₂.endVertex = ℓ₁.endVertex) : ℓ₂ = ℓ₁ := by
  have h₂ : ℓ₂.startVertex = ℓ₂.endVertex := hs.trans (h.trans he.symm)
  refine ext_apply_zero ?_
  rw [← (ℓ₁.startVertex_eq_endVertex_iff_simplexVertex_eq 0).1 h,
    ← (ℓ₂.startVertex_eq_endVertex_iff_simplexVertex_eq 0).1 h₂, hs]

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
  filter_upwards [hs] with τ hτ s
  refine le_antisymm (not_lt.1 fun h ↦ ?_)
    ((mem_orderPolytope.1 ((ℓ τ).apply_mem_orderPolytope s)).1 k).1
  rw [apply_pos_iff, startVertex_eq_startVertex_iff.1 hτ, hk] at h
  exact lt_irrefl 0 h

/-- **Uniform convergence to the end vertex.** If the points at time `0` of a family of flow lines
depend continuously on the parameter at `τ₀`, and the end vertex is that at `τ₀` near `τ₀`, then
the point at time `s` of the line at `τ` tends to that vertex as `τ → τ₀` and `s → ∞` together. -/
theorem tendsto_prod_atTop (hc : ContinuousAt (fun τ ↦ ℓ τ 0) τ₀)
    (he : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).endVertex = (ℓ τ₀).endVertex) :
    Tendsto (fun p : X × ℝ ↦ ℓ p.1 p.2) (𝓝 τ₀ ×ˢ atTop)
      (𝓝 (simplexVertex n (ℓ τ₀).endVertex)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  simp only [simplexVertex_apply, ← (ℓ τ₀).apply_eq_one_iff_le_endVertex_add 0 k]
  have hk := (mem_orderPolytope.1 ((ℓ τ₀).apply_mem_orderPolytope 0)).1 k
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_apply_eq_one he h).prod_inl atTop] with p hp
    exact (hp p.2).symm
  have h1 := lt_of_le_of_ne hk.2 h
  -- near `τ₀` the coordinate stays below `y₁ < 1`, and the flow is monotone in the point
  have hy₁ : (ℓ τ₀ 0 k + 1) / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hk.1], by linarith⟩
  have hnear : ∀ᶠ τ in 𝓝 τ₀, ℓ τ 0 k < (ℓ τ₀ 0 k + 1) / 2 :=
    ((continuous_apply k).continuousAt.comp hc).eventually
      (eventually_lt_nhds (by simp only [Function.comp_apply]; linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_simplexFlowCoord_atTop hy₁).comp tendsto_snd)
    (Eventually.of_forall fun p ↦
      ((mem_orderPolytope.1 ((ℓ p.1).apply_mem_orderPolytope p.2)).1 k).1) ?_
  filter_upwards [hnear.prod_inl atTop] with p hp
  rw [Function.comp_apply, apply_eq_simplexFlow (ℓ p.1) p.2, simplexFlow_apply]
  exact (strictMonoOn_simplexFlowCoord p.2).monotoneOn
    ((mem_orderPolytope.1 ((ℓ p.1).apply_mem_orderPolytope 0)).1 k) ⟨hy₁.1, hy₁.2.le⟩ hp.le

/-- **Uniform convergence to the start vertex.** If the points at time `0` of a family of flow
lines depend continuously on the parameter at `τ₀`, and the start vertex is that at `τ₀` near
`τ₀`, then the point at time `s` of the line at `τ` tends to that vertex as `τ → τ₀` and
`s → -∞` together. -/
theorem tendsto_prod_atBot (hc : ContinuousAt (fun τ ↦ ℓ τ 0) τ₀)
    (hs : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).startVertex = (ℓ τ₀).startVertex) :
    Tendsto (fun p : X × ℝ ↦ ℓ p.1 p.2) (𝓝 τ₀ ×ˢ atBot)
      (𝓝 (simplexVertex n (ℓ τ₀).startVertex)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  simp only [simplexVertex_apply, ← (ℓ τ₀).apply_pos_iff_le_startVertex_add 0 k]
  have hk := (mem_orderPolytope.1 ((ℓ τ₀).apply_mem_orderPolytope 0)).1 k
  split_ifs with h
  swap
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_apply_eq_zero hs (le_antisymm (not_lt.1 h) hk.1)).prod_inl
      atBot] with p hp
    exact (hp p.2).symm
  -- near `τ₀` the coordinate stays above `y₀ > 0`, and the flow is monotone in the point
  have hy₀ : ℓ τ₀ 0 k / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hk.2]⟩
  have hnear : ∀ᶠ τ in 𝓝 τ₀, ℓ τ₀ 0 k / 2 < ℓ τ 0 k :=
    ((continuous_apply k).continuousAt.comp hc).eventually
      (eventually_gt_nhds (by simp only [Function.comp_apply]; linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_simplexFlowCoord_atBot hy₀).comp tendsto_snd) tendsto_const_nhds ?_
    (Eventually.of_forall fun p ↦
      ((mem_orderPolytope.1 ((ℓ p.1).apply_mem_orderPolytope p.2)).1 k).2)
  filter_upwards [hnear.prod_inl atBot] with p hp
  rw [Function.comp_apply, apply_eq_simplexFlow (ℓ p.1) p.2, simplexFlow_apply]
  exact (strictMonoOn_simplexFlowCoord p.2).monotoneOn ⟨hy₀.1.le, hy₀.2⟩
    ((mem_orderPolytope.1 ((ℓ p.1).apply_mem_orderPolytope 0)).1 k) hp.le

/-- `tendsto_prod_atTop` for the lines as curves in the simplex. -/
theorem tendsto_curve_prod_atTop (hc : ContinuousAt (fun τ ↦ ℓ τ 0) τ₀)
    (he : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).endVertex = (ℓ τ₀).endVertex) :
    Tendsto (fun p : X × ℝ ↦ (ℓ p.1).curve p.2) (𝓝 τ₀ ×ˢ atTop)
      (𝓝 (simplexVertexPt n (ℓ τ₀).endVertex)) :=
  tendsto_subtype_rng.2 (by simpa only [coe_curve_apply] using tendsto_prod_atTop hc he)

/-- `tendsto_prod_atBot` for the lines as curves in the simplex. -/
theorem tendsto_curve_prod_atBot (hc : ContinuousAt (fun τ ↦ ℓ τ 0) τ₀)
    (hs : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).startVertex = (ℓ τ₀).startVertex) :
    Tendsto (fun p : X × ℝ ↦ (ℓ p.1).curve p.2) (𝓝 τ₀ ×ˢ atBot)
      (𝓝 (simplexVertexPt n (ℓ τ₀).startVertex)) :=
  tendsto_subtype_rng.2 (by simpa only [coe_curve_apply] using tendsto_prod_atBot hc hs)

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
  have hk := (mem_orderPolytope.1 ((ℓ τ₀).apply_mem_orderPolytope 0)).1 k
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
  have hk := (mem_orderPolytope.1 ((ℓ τ₀).apply_mem_orderPolytope 0)).1 k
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
  have hk := (mem_orderPolytope.1 ((ℓ τ₀).apply_mem_orderPolytope 0)).1 k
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

/-! ### The Floer data along a family of flow lines -/

namespace JHSimplex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

section Family

variable {X : Type*} [TopologicalSpace X] {ℓ : X → SimplexFlowLine n} {τ₀ : X}

/-- For a family of flow lines as in `SimplexFlowLine.tendsto_prod_atTop`, the almost complex
structure of `σ` at the point at time `s` of the line at `τ` is that of the end vertex, for `τ`
near `τ₀` and `s` large. -/
theorem eventually_J_eq_vertexJ_prod_atTop (σ : JHSimplex ω n)
    (hc : ContinuousAt (fun τ ↦ ℓ τ 0) τ₀)
    (he : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).endVertex = (ℓ τ₀).endVertex) :
    ∀ᶠ p in 𝓝 τ₀ ×ˢ atTop, σ.J ((ℓ p.1).curve p.2) = σ.vertexJ (ℓ τ₀).endVertex := by
  filter_upwards [(SimplexFlowLine.tendsto_curve_prod_atTop hc he).eventually
    (σ.eventually_J_eq _)] with p hp
  rw [hp, vertexJ_def]

/-- For a family of flow lines as in `SimplexFlowLine.tendsto_prod_atBot`, the almost complex
structure of `σ` at the point at time `s` of the line at `τ` is that of the start vertex, for `τ`
near `τ₀` and `-s` large. -/
theorem eventually_J_eq_vertexJ_prod_atBot (σ : JHSimplex ω n)
    (hc : ContinuousAt (fun τ ↦ ℓ τ 0) τ₀)
    (hs : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).startVertex = (ℓ τ₀).startVertex) :
    ∀ᶠ p in 𝓝 τ₀ ×ˢ atBot, σ.J ((ℓ p.1).curve p.2) = σ.vertexJ (ℓ τ₀).startVertex := by
  filter_upwards [(SimplexFlowLine.tendsto_curve_prod_atBot hc hs).eventually
    (σ.eventually_J_eq _)] with p hp
  rw [hp, vertexJ_def]

/-- For a family of flow lines as in `SimplexFlowLine.tendsto_prod_atTop`, the Hamiltonian along
the line at `τ` at `(s, t)` is minus the Hamiltonian of the end vertex at `t`, for `τ` near `τ₀`
and `s` large. -/
theorem eventually_flowLineHamiltonian_eq_prod_atTop (σ : JHSimplex ω n)
    (hc : ContinuousAt (fun τ ↦ ℓ τ 0) τ₀)
    (he : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).endVertex = (ℓ τ₀).endVertex) :
    ∀ᶠ p in 𝓝 τ₀ ×ˢ atTop, ∀ t,
      σ.flowLineHamiltonian (ℓ p.1) (p.2, t) = -σ.vertexH (ℓ τ₀).endVertex t := by
  filter_upwards [(SimplexFlowLine.tendsto_curve_prod_atTop hc he).eventually
    (σ.eventually_H_eq _)] with p hp t
  funext y
  rw [flowLineHamiltonian_apply, hp, vertexH_def, Pi.neg_apply]

/-- For a family of flow lines as in `SimplexFlowLine.tendsto_prod_atBot`, the Hamiltonian along
the line at `τ` at `(s, t)` is minus the Hamiltonian of the start vertex at `t`, for `τ` near
`τ₀` and `-s` large. -/
theorem eventually_flowLineHamiltonian_eq_prod_atBot (σ : JHSimplex ω n)
    (hc : ContinuousAt (fun τ ↦ ℓ τ 0) τ₀)
    (hs : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).startVertex = (ℓ τ₀).startVertex) :
    ∀ᶠ p in 𝓝 τ₀ ×ˢ atBot, ∀ t,
      σ.flowLineHamiltonian (ℓ p.1) (p.2, t) = -σ.vertexH (ℓ τ₀).startVertex t := by
  filter_upwards [(SimplexFlowLine.tendsto_curve_prod_atBot hc hs).eventually
    (σ.eventually_H_eq _)] with p hp t
  funext y
  rw [flowLineHamiltonian_apply, hp, vertexH_def, Pi.neg_apply]

end Family

section Deriv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ℓ : X → SimplexFlowLine n}
  {τ₀ : X}

/-- For a family of flow lines over a normed space as in `SimplexFlowLine.tendsto_prod_atTop`,
for `s` large the Hamiltonian along the line at `τ` at `(s, t)` and a point of `M` has derivative
`0` in `τ` at `τ₀`. -/
theorem eventually_hasFDerivAt_flowLineHamiltonian_atTop (σ : JHSimplex ω n)
    (hc : ContinuousAt (fun τ ↦ ℓ τ 0) τ₀)
    (he : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).endVertex = (ℓ τ₀).endVertex) :
    ∀ᶠ s in atTop, ∀ t y,
      HasFDerivAt (fun τ ↦ σ.flowLineHamiltonian (ℓ τ) (s, t) y) (0 : X →L[ℝ] ℝ) τ₀ := by
  have h := σ.eventually_flowLineHamiltonian_eq_prod_atTop hc he
  rw [Filter.prod_comm, eventually_map] at h
  filter_upwards [h.curry] with s hs t y
  refine (hasFDerivAt_const (-σ.vertexH (ℓ τ₀).endVertex t y) τ₀).congr_of_eventuallyEq
    (hs.mono fun τ hτ ↦ ?_)
  simp only [Prod.swap_prod_mk] at hτ
  simp only [hτ t, Pi.neg_apply]

/-- For a family of flow lines over a normed space as in `SimplexFlowLine.tendsto_prod_atBot`,
for `-s` large the Hamiltonian along the line at `τ` at `(s, t)` and a point of `M` has
derivative `0` in `τ` at `τ₀`. -/
theorem eventually_hasFDerivAt_flowLineHamiltonian_atBot (σ : JHSimplex ω n)
    (hc : ContinuousAt (fun τ ↦ ℓ τ 0) τ₀)
    (hs : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).startVertex = (ℓ τ₀).startVertex) :
    ∀ᶠ s in atBot, ∀ t y,
      HasFDerivAt (fun τ ↦ σ.flowLineHamiltonian (ℓ τ) (s, t) y) (0 : X →L[ℝ] ℝ) τ₀ := by
  have h := σ.eventually_flowLineHamiltonian_eq_prod_atBot hc hs
  rw [Filter.prod_comm, eventually_map] at h
  filter_upwards [h.curry] with s hs t y
  refine (hasFDerivAt_const (-σ.vertexH (ℓ τ₀).startVertex t y) τ₀).congr_of_eventuallyEq
    (hs.mono fun τ hτ ↦ ?_)
  simp only [Prod.swap_prod_mk] at hτ
  simp only [hτ t, Pi.neg_apply]

end Deriv

end JHSimplex

end Floer

end SymplecticGeometry

end
