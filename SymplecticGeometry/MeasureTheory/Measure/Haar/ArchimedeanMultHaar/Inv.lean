/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Invariance of `2 dx dy / (x² + y²)` under `z ↦ τ / z`

Tau Ceti's `TauCeti.complexMultHaar` is the measure `2 ‖z‖⁻² dz` on `ℂ`, twice the cylindrical
measure `‖z‖⁻² dz`. Tau Ceti shows that it is invariant under `z ↦ a z` for `a ≠ 0`
(`TauCeti.map_complexMultHaar_mul_left`) and that it gives the annulus `a ≤ ‖z‖ ≤ b`, for
`0 < a ≤ b`, the mass `4π (log b - log a)` (`TauCeti.complexMultHaar_setOf_norm_mem_Icc`). This
file adds its invariance under the inversion `z ↦ z⁻¹`, as an instance of Mathlib's class
`MeasureTheory.Measure.IsInvInvariant`, and hence under `z ↦ τ / z` for `τ ≠ 0`
(`TauCeti.map_complexMultHaar_div_left`, `TauCeti.measurePreserving_complexMultHaar_div_left`),
which exchanges the two branches of a plumbing of nodal curves with parameter `τ`.

The proof goes through the units: the pullback `TauCeti.complexUnitsMultHaar` of the measure to
`ℂˣ` is a Haar measure of a commutative locally compact group, so Mathlib's
`MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_innerRegular` makes it invariant under
inversion, and `0` is null.
-/

public section

open MeasureTheory Measure

namespace TauCeti

/-- The Haar measure `2 dx dy / (x² + y²)` of `ℂˣ` is invariant under inversion. -/
instance : complexUnitsMultHaar.IsInvInvariant :=
  IsHaarMeasure.isInvInvariant_of_innerRegular complexUnitsMultHaar

/-- `2 dx dy / (x² + y²)` on `ℂ` is invariant under the inversion `z ↦ z⁻¹`. -/
instance : complexMultHaar.IsInvInvariant := by
  refine ⟨?_⟩
  rw [inv_def]
  have hval : (fun z : ℂ ↦ z⁻¹) ∘ ((↑) : ℂˣ → ℂ) = (↑) ∘ fun u : ℂˣ ↦ u⁻¹ :=
    funext fun u ↦ (Units.val_inv_eq_inv_val u).symm
  rw [← map_val_complexUnitsMultHaar, map_map measurable_inv Units.continuous_val.measurable,
    hval, ← map_map Units.continuous_val.measurable continuous_inv.measurable,
    map_inv_eq_self]

/-- `2 dx dy / (x² + y²)` on `ℂ` is invariant under `z ↦ τ / z` for `τ ≠ 0`. -/
theorem map_complexMultHaar_div_left {τ : ℂ} (hτ : τ ≠ 0) :
    complexMultHaar.map (τ / ·) = complexMultHaar := by
  have h : (τ / · : ℂ → ℂ) = (τ * ·) ∘ (·⁻¹) := funext fun z ↦ div_eq_mul_inv τ z
  rw [h, ← map_map (measurable_const_mul τ) measurable_inv, map_inv_eq_self,
    map_complexMultHaar_mul_left hτ]

/-- The map `z ↦ τ / z` preserves `2 dx dy / (x² + y²)` on `ℂ` for `τ ≠ 0`. -/
theorem measurePreserving_complexMultHaar_div_left {τ : ℂ} (hτ : τ ≠ 0) :
    MeasurePreserving (τ / · : ℂ → ℂ) complexMultHaar complexMultHaar :=
  ⟨measurable_const.div measurable_id, map_complexMultHaar_div_left hτ⟩

end TauCeti

end
