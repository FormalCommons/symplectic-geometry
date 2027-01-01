/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart

/-!
# The affine chart of the Riemann sphere in real coordinates

Tau Ceti's affine chart `OnePoint.affineChart` reads a finite point `z` of `OnePoint ℂ` as `z`.
Composed with Mathlib's real coordinates `Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ`, it reads
the finite points of the Riemann sphere as points of the real plane. This file records facts
about that reading, with few imports: the real plane embeds as an open subset of the Riemann
sphere, whether its points are taken as finite points or read in the chart `OnePoint.invChart`
at `∞`, so that convergent points of the real plane give convergent points of the Riemann
sphere.

## Main results

* `OnePoint.injOn_equivRealProdCLM_affineChart`: distinct finite points of the Riemann sphere
  have distinct readings in the affine chart and real coordinates.
* `OnePoint.isOpenEmbedding_coe_equivRealProdCLM_symm`,
  `OnePoint.isOpenEmbedding_invChart_symm_equivRealProdCLM_symm`: the real plane, taken as finite
  points of the Riemann sphere or read in the chart at `∞`, embeds as an open subset.
* `OnePoint.tendsto_coe_equivRealProdCLM_symm`,
  `OnePoint.tendsto_invChart_symm_equivRealProdCLM_symm`: points of the real plane that converge,
  taken as finite points of the Riemann sphere or read in the chart at `∞`, converge to the point
  that their limit gives.
* `OnePoint.coe_equivRealProdCLM_symm_ne_coe`: a point of the real plane taken as a finite
  point is not a finite point `w` unless it is the point of real coordinates of `w`.
* `OnePoint.invChart_symm_equivRealProdCLM_symm_ne_coe`: a point of the real plane read in the
  chart at `∞` is not a finite point `w` unless its real coordinates are those of `w⁻¹`.
-/

public section

namespace OnePoint

open Filter Set Topology

/-- Distinct finite points of the Riemann sphere have distinct readings in the affine chart and
the real coordinates `Complex.equivRealProdCLM`. -/
theorem injOn_equivRealProdCLM_affineChart :
    InjOn (fun y : OnePoint ℂ ↦ Complex.equivRealProdCLM (affineChart y)) {y | y ≠ ∞} :=
  Complex.equivRealProdCLM.injective.comp_injOn <| by
    simpa only [affineChart_source, compl_singleton_eq] using affineChart.injOn

/-- The map that takes a point of the real plane, through the real coordinates
`Complex.equivRealProdCLM`, to a finite point of the Riemann sphere is an open embedding. -/
theorem isOpenEmbedding_coe_equivRealProdCLM_symm :
    IsOpenEmbedding fun y : ℝ × ℝ ↦ (Complex.equivRealProdCLM.symm y : OnePoint ℂ) :=
  isOpenEmbedding_coe.comp Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding

/-- The map that takes a point of the real plane, through the real coordinates
`Complex.equivRealProdCLM`, to the point of the Riemann sphere that it gives in the chart
`OnePoint.invChart` at `∞` is an open embedding. -/
theorem isOpenEmbedding_invChart_symm_equivRealProdCLM_symm :
    IsOpenEmbedding fun y : ℝ × ℝ ↦ invChart.symm (Complex.equivRealProdCLM.symm y) :=
  isOpenEmbedding_invChart_symm.comp Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding

/-- If points `y n` of the real plane tend to `z` along `l`, then the finite points of the Riemann
sphere that they give through the real coordinates `Complex.equivRealProdCLM` tend to the point
that `z` gives. -/
theorem tendsto_coe_equivRealProdCLM_symm {α : Type*} {y : α → ℝ × ℝ} {l : Filter α}
    {z : ℝ × ℝ} (h : Tendsto y l (𝓝 z)) :
    Tendsto (fun n ↦ (Complex.equivRealProdCLM.symm (y n) : OnePoint ℂ)) l
      (𝓝 (Complex.equivRealProdCLM.symm z : OnePoint ℂ)) :=
  (isOpenEmbedding_coe_equivRealProdCLM_symm.continuous.tendsto z).comp h

/-- If points `y n` of the real plane tend to `z` along `l`, then the points of the Riemann sphere
that they give through the real coordinates `Complex.equivRealProdCLM`, read in the chart
`OnePoint.invChart` at `∞`, tend to the point that `z` gives in that chart. -/
theorem tendsto_invChart_symm_equivRealProdCLM_symm {α : Type*} {y : α → ℝ × ℝ}
    {l : Filter α} {z : ℝ × ℝ} (h : Tendsto y l (𝓝 z)) :
    Tendsto (fun n ↦ invChart.symm (Complex.equivRealProdCLM.symm (y n))) l
      (𝓝 (invChart.symm (Complex.equivRealProdCLM.symm z))) :=
  (isOpenEmbedding_invChart_symm_equivRealProdCLM_symm.continuous.tendsto z).comp h

/-- A point `z` of the real plane, taken through the real coordinates `Complex.equivRealProdCLM`
to a finite point of the Riemann sphere, is not the finite point `w` if the real coordinates of
`w` are not `z`. -/
theorem coe_equivRealProdCLM_symm_ne_coe {z : ℝ × ℝ} {w : ℂ}
    (h : Complex.equivRealProdCLM w ≠ z) :
    ((Complex.equivRealProdCLM.symm z : ℂ) : OnePoint ℂ) ≠ w :=
  fun e ↦ h (Complex.equivRealProdCLM.symm_apply_eq.1 (coe_injective e)).symm

/-- A point `z` of the real plane, taken through the real coordinates `Complex.equivRealProdCLM`
to the point of the Riemann sphere that it gives in the chart `OnePoint.invChart` at `∞`, is not
the finite point `w` if, for `w ≠ 0`, the real coordinates of `w⁻¹` are not `z`
(`OnePoint.coe_ne_invChart_symm_of_ne_inv`). -/
theorem invChart_symm_equivRealProdCLM_symm_ne_coe {z : ℝ × ℝ} {w : ℂ}
    (h : w ≠ 0 → Complex.equivRealProdCLM w⁻¹ ≠ z) :
    invChart.symm (Complex.equivRealProdCLM.symm z) ≠ (w : OnePoint ℂ) :=
  (coe_ne_invChart_symm_of_ne_inv fun h0 e ↦ by
    subst e
    exact h (inv_ne_zero h0) (by rw [inv_inv, ContinuousLinearEquiv.apply_symm_apply])).symm

end OnePoint

end
