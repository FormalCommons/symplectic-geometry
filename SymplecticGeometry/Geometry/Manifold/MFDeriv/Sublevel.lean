/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import SymplecticGeometry.Analysis.Calculus.TangentCone.Sublevel

/-!
# Differentials of two functions with nested sublevels

Let `f g : M → ℝ` be differentiable at `x` on a manifold without boundary, with `mvfderiv f x ≠ 0`,
and suppose that near `x` the inequality `f y ≤ f x` implies `g y ≤ g x`. Then every tangent
vector `v` at `x` with `0 < dg_x v` has `0 < df_x v`
(`MDifferentiableAt.mvfderiv_pos_of_pos_of_eventually_le_imp_le`). In particular, if
`f x = 0 = g x` and `{f ≤ 0} ⊆ {g ≤ 0}` near `x`, a vector along which `g` increases is one along
which `f` increases.

The proof reads `f` and `g` in the extended chart at `x`, where Tau Ceti's
`TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm` identifies their differentials with the
Fréchet derivatives of the readings. The inverse chart is continuous at the image of `x`, so the
hypothesis passes to the readings, and `HasFDerivAt.pos_of_pos_of_eventually_le_imp_le` applies.

The statement fails at a boundary point: on the closed upper half-plane `{y₂ ≥ 0}`, the functions
`f = y₁` and `g = y₁ - y₂` satisfy the hypothesis at the origin, but `v = (0, -1)` has
`dg v = 1` and `df v = 0`.
-/

public section

open Filter Set Topology
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {f g : M → ℝ} {x : M}

/-- Let `f g : M → ℝ` be differentiable at `x` on a manifold without boundary, with
`mvfderiv f x ≠ 0`, and suppose that near `x`, `f y ≤ f x` implies `g y ≤ g x`. Then every tangent
vector `v` at `x` with `0 < mvfderiv g x v` has `0 < mvfderiv f x v`. -/
theorem MDifferentiableAt.mvfderiv_pos_of_pos_of_eventually_le_imp_le
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hf' : mvfderiv I f x ≠ 0) (hfg : ∀ᶠ y in 𝓝 x, f y ≤ f x → g y ≤ g x) {v : TangentSpace I x}
    (hv : 0 < mvfderiv I g x v) : 0 < mvfderiv I f x v := by
  have hsymm : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) x).tendsto
  have hF := hf.differentiableAt_comp_extChartAt_symm.hasFDerivAt
  have hG := hg.differentiableAt_comp_extChartAt_symm.hasFDerivAt
  rw [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm] at hF hG
  refine hF.pos_of_pos_of_eventually_le_imp_le hG hf' ?_ hv
  filter_upwards [hsymm.eventually hfg] with z hz
  simpa only [Function.comp_apply, extChartAt_to_inv] using hz
