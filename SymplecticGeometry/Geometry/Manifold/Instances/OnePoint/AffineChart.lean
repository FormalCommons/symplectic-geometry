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
about that reading, with few imports, and that convergent points of the real plane give
convergent points of the Riemann sphere, whether they are taken as finite points or read in the
chart `OnePoint.invChart` at `∞`.

## Main results

* `OnePoint.injOn_equivRealProdCLM_affineChart`: distinct finite points of the Riemann sphere
  have distinct readings in the affine chart and real coordinates.
* `OnePoint.tendsto_coe_equivRealProdCLM_symm`,
  `OnePoint.tendsto_invChart_symm_equivRealProdCLM_symm`: points of the real plane that converge,
  taken as finite points of the Riemann sphere or read in the chart at `∞`, converge to the point
  that their limit gives.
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

/-- If points `y n` of the real plane tend to `z` along `l`, then the finite points of the Riemann
sphere that they give through the real coordinates `Complex.equivRealProdCLM` tend to the point
that `z` gives. -/
theorem tendsto_coe_equivRealProdCLM_symm {α : Type*} {y : α → ℝ × ℝ} {l : Filter α}
    {z : ℝ × ℝ} (h : Tendsto y l (𝓝 z)) :
    Tendsto (fun n ↦ (Complex.equivRealProdCLM.symm (y n) : OnePoint ℂ)) l
      (𝓝 (Complex.equivRealProdCLM.symm z : OnePoint ℂ)) :=
  ((continuous_coe.comp Complex.equivRealProdCLM.symm.continuous).tendsto z).comp h

/-- If points `y n` of the real plane tend to `z` along `l`, then the points of the Riemann sphere
that they give through the real coordinates `Complex.equivRealProdCLM`, read in the chart
`OnePoint.invChart` at `∞`, tend to the point that `z` gives in that chart. -/
theorem tendsto_invChart_symm_equivRealProdCLM_symm {α : Type*} {y : α → ℝ × ℝ}
    {l : Filter α} {z : ℝ × ℝ} (h : Tendsto y l (𝓝 z)) :
    Tendsto (fun n ↦ invChart.symm (Complex.equivRealProdCLM.symm (y n))) l
      (𝓝 (invChart.symm (Complex.equivRealProdCLM.symm z))) :=
  ((continuous_invChart_symm.comp Complex.equivRealProdCLM.symm.continuous).tendsto z).comp h

end OnePoint

end
