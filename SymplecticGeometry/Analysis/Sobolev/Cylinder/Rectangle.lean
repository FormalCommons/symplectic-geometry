/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Sets.Opens
import Mathlib.Order.Interval.Set.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The open rectangle around a window of the cylinder

The interior estimates on the cylinder `ℝ × ℝ/ℤ` are read in the chart `ℂ`, where a window is the
closed rectangle `[-1, 1] × [0, 1]` (or its part `(-1, 1) × [0, 1]`), and the estimate controls a
section there by its norms on the larger open rectangle `(-2, 2) × (-1, 2)`. This file defines that
open rectangle once, as an element of `TopologicalSpace.Opens ℂ`, with the facts that every such
estimate uses.

## Main definitions and results

* `SymplecticGeometry.CylinderSobolev.windowRectangle`: the open rectangle `(-2, 2) × (-1, 2)`.
* `SymplecticGeometry.CylinderSobolev.Icc_reProdIm_Icc_subset_windowRectangle`: it contains the
  closed rectangle `[-1, 1] × [0, 1]`.
* `SymplecticGeometry.CylinderSobolev.closure_Ioo_reProdIm_Icc`: the closure of `(-1, 1) × [0, 1]`
  is `[-1, 1] × [0, 1]`.
* `SymplecticGeometry.CylinderSobolev.closure_Ioo_reProdIm_Icc_subset_windowRectangle`: it contains
  the closure of `(-1, 1) × [0, 1]`.
* `SymplecticGeometry.CylinderSobolev.volume_windowRectangle_ne_top`: it has finite measure.

The closures are computed with Mathlib's `Complex.closure_reProdIm`, and the measure with Tau
Ceti's `Complex.volume_reProdIm`.
-/

public section

open Complex MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace SymplecticGeometry.CylinderSobolev

/-- The open rectangle `(-2, 2) × (-1, 2)` of `ℂ`, a neighbourhood of the closed window
`[-1, 1] × [0, 1]` on which the interior estimates of the cylinder take their norms. -/
def windowRectangle : Opens ℂ :=
  ⟨Ioo (-2) 2 ×ℂ Ioo (-1) 2, isOpen_Ioo.reProdIm isOpen_Ioo⟩

@[simp]
theorem coe_windowRectangle : (windowRectangle : Set ℂ) = Ioo (-2) 2 ×ℂ Ioo (-1) 2 := (rfl)

@[simp]
theorem mem_windowRectangle {z : ℂ} :
    z ∈ windowRectangle ↔ z.re ∈ Ioo (-2) 2 ∧ z.im ∈ Ioo (-1) 2 := by
  rw [← SetLike.mem_coe, coe_windowRectangle, mem_reProdIm]

/-- The closed window `[-1, 1] × [0, 1]` lies in `windowRectangle`. -/
theorem Icc_reProdIm_Icc_subset_windowRectangle :
    Icc (-1) 1 ×ℂ Icc 0 1 ⊆ (windowRectangle : Set ℂ) := by
  rw [coe_windowRectangle]
  exact reProdIm_subset_iff'.2 <| Or.inl
    ⟨Icc_subset_Ioo (by norm_num) (by norm_num), Icc_subset_Ioo (by norm_num) (by norm_num)⟩

/-- The closure of `(-1, 1) × [0, 1]` is the closed window `[-1, 1] × [0, 1]`. -/
theorem closure_Ioo_reProdIm_Icc :
    closure (Ioo (-1 : ℝ) 1 ×ℂ Icc 0 1) = Icc (-1) 1 ×ℂ Icc 0 1 := by
  rw [closure_reProdIm, closure_Ioo (by norm_num), closure_Icc]

/-- The closure of `(-1, 1) × [0, 1]` lies in `windowRectangle`. -/
theorem closure_Ioo_reProdIm_Icc_subset_windowRectangle :
    closure (Ioo (-1 : ℝ) 1 ×ℂ Icc 0 1) ⊆ (windowRectangle : Set ℂ) := by
  rw [closure_Ioo_reProdIm_Icc]
  exact Icc_reProdIm_Icc_subset_windowRectangle

/-- `windowRectangle` has finite Lebesgue measure. -/
theorem volume_windowRectangle_ne_top : volume (windowRectangle : Set ℂ) ≠ ∞ := by
  simp [ENNReal.mul_eq_top]

end SymplecticGeometry.CylinderSobolev

end
