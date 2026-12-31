/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.CutoffTranslation
import SymplecticGeometry.Topology.Compactification.OnePoint.Basic

/-!
# The cut-off translation on the one-point compactification

The cut-off translation `z ↦ z + Σ i, χ (z - a i) • d i` of `E`, for small displacements `d`
(`SymplecticGeometry.cutoffTranslation`), is a homeomorphism of `E`, so it extends to a
homeomorphism `cutoffTranslationOnePoint` of `OnePoint E` that fixes `∞`, through Mathlib's
`Homeomorph.onePointCongr`. On a proper space `E`, such as a finite-dimensional one, the cut-off
translation is the identity outside a compact set, so its extension and the inverse of its
extension are the identity near `∞`.

Smoothness is a statement on `E`, through the coercion `E → OnePoint E`: the extension is only a
homeomorphism, and no smooth structure on `OnePoint E` is used here.

## Main definitions

* `SymplecticGeometry.cutoffTranslationOnePoint`: the homeomorphism of `OnePoint E` that is the
  cut-off translation on `E` and fixes `∞`.

## Main results

* `SymplecticGeometry.cutoffTranslationOnePoint_coe`, `cutoffTranslationOnePoint_infty`,
  `cutoffTranslationOnePoint_symm_coe`, `cutoffTranslationOnePoint_symm_infty`: its values and
  those of its inverse.
* `SymplecticGeometry.cutoffTranslation_eventuallyEq_id_coclosedCompact`: on a proper space,
  the cut-off translation is the identity outside a compact set.
* `SymplecticGeometry.cutoffTranslationOnePoint_eventuallyEq_id`,
  `cutoffTranslationOnePoint_symm_eventuallyEq_id`: on a proper space, the extension and its
  inverse are the identity near `∞`.
* `SymplecticGeometry.cutoffTranslationOnePoint_eventuallyEq_id_coe`,
  `cutoffTranslationOnePoint_symm_eventuallyEq_id_coe`: the extension and its inverse are the
  identity near each point of `E` outside the closed balls of radius `χ.rOut`.
-/

public section

open Set Metric Filter Topology
open scoped NNReal OnePoint

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E] [CompleteSpace E]
  {ι : Type*} [Fintype ι] {χ : ContDiffBump (0 : E)} {a d : ι → E} {L : ℝ≥0}

variable (χ a d) in
/-- The extension of the cut-off translation `z ↦ z + Σ i, χ (z - a i) • d i` of `E`, for `χ`
`L`-Lipschitz and `L * Σ i, ‖d i‖ < 1 / 2`, to the homeomorphism of `OnePoint E` that fixes
`∞`. -/
noncomputable def cutoffTranslationOnePoint (hL : LipschitzWith L χ)
    (hd : L * ∑ i, ‖d i‖ < 1 / 2) : OnePoint E ≃ₜ OnePoint E :=
  (cutoffTranslation χ a d hL hd (n := 1) le_rfl).toHomeomorph.onePointCongr

variable (hL : LipschitzWith L χ) (hd : L * ∑ i, ‖d i‖ < 1 / 2)

theorem cutoffTranslationOnePoint_def :
    cutoffTranslationOnePoint χ a d hL hd =
      (cutoffTranslation χ a d hL hd (n := 1) le_rfl).toHomeomorph.onePointCongr :=
  (rfl)

theorem coe_cutoffTranslationOnePoint :
    ⇑(cutoffTranslationOnePoint χ a d hL hd) =
      OnePoint.map fun z ↦ z + cutoffDisplacement χ a d z := by
  ext p
  rw [cutoffTranslationOnePoint_def, Homeomorph.onePointCongr_apply, Diffeomorph.coe_toHomeomorph,
    coe_cutoffTranslation]

/-- The extension of the cut-off translation takes `z` to `z + Σ i, χ (z - a i) • d i` on `E`. -/
@[simp]
theorem cutoffTranslationOnePoint_coe (z : E) :
    cutoffTranslationOnePoint χ a d hL hd z = ↑(z + cutoffDisplacement χ a d z) := by
  rw [coe_cutoffTranslationOnePoint, OnePoint.map_some]

/-- The extension of the cut-off translation fixes `∞`. -/
@[simp]
theorem cutoffTranslationOnePoint_infty : cutoffTranslationOnePoint χ a d hL hd ∞ = ∞ := by
  rw [coe_cutoffTranslationOnePoint, OnePoint.map_infty]

/-- The inverse of the extension of the cut-off translation is, on `E`, the inverse of the
cut-off translation, as a `C^n` diffeomorphism for any `1 ≤ n`. -/
theorem cutoffTranslationOnePoint_symm_coe {n : ℕ∞} (hn : 1 ≤ n) (z : E) :
    (cutoffTranslationOnePoint χ a d hL hd).symm z =
      ↑((cutoffTranslation χ a d hL hd hn).symm z) := by
  rw [cutoffTranslationOnePoint_def, Homeomorph.onePointCongr_symm_apply,
    Diffeomorph.coe_toHomeomorph_symm, OnePoint.map_some, cutoffTranslation_def,
    cutoffTranslation_def, LipschitzWith.idAddDiffeomorph_symm_apply,
    LipschitzWith.idAddDiffeomorph_symm_apply]

/-- The inverse of the extension of the cut-off translation fixes `∞`. -/
@[simp]
theorem cutoffTranslationOnePoint_symm_infty :
    (cutoffTranslationOnePoint χ a d hL hd).symm ∞ = ∞ := by
  rw [Homeomorph.symm_apply_eq, cutoffTranslationOnePoint_infty]

/-- Near each point of `E` outside the closed balls of radius `χ.rOut`, the extension of the
cut-off translation to `OnePoint E` is the identity. -/
theorem cutoffTranslationOnePoint_eventuallyEq_id_coe {p : E}
    (hp : p ∉ ⋃ i, closedBall (a i) χ.rOut) :
    cutoffTranslationOnePoint χ a d hL hd =ᶠ[𝓝 (p : OnePoint E)] id := by
  rw [OnePoint.nhds_coe_eq, EventuallyEq, eventually_map]
  filter_upwards [cutoffDisplacement_eventuallyEq_zero (d := d) hp] with z hz
  rw [cutoffTranslationOnePoint_coe, hz, Pi.zero_apply, add_zero, id]

/-- Near each point of `E` outside the closed balls of radius `χ.rOut`, the inverse of the
extension of the cut-off translation to `OnePoint E` is the identity. -/
theorem cutoffTranslationOnePoint_symm_eventuallyEq_id_coe {p : E}
    (hp : p ∉ ⋃ i, closedBall (a i) χ.rOut) :
    (cutoffTranslationOnePoint χ a d hL hd).symm =ᶠ[𝓝 (p : OnePoint E)] id := by
  rw [OnePoint.nhds_coe_eq, EventuallyEq, eventually_map]
  filter_upwards [cutoffTranslation_symm_eventuallyEq_id hL hd (n := 1) le_rfl hp] with z hz
  rw [cutoffTranslationOnePoint_symm_coe hL hd le_rfl, hz, id, id]

section ProperSpace

variable [ProperSpace E]

/-- On a proper space, the cut-off translation is the identity outside the compact set
`⋃ i, closedBall (a i) χ.rOut`. -/
theorem cutoffTranslation_eventuallyEq_id_coclosedCompact {n : ℕ∞} (hn : 1 ≤ n) :
    cutoffTranslation χ a d hL hd hn =ᶠ[coclosedCompact E] id := by
  have hK : IsCompact (⋃ i, closedBall (a i) χ.rOut) :=
    isCompact_iUnion fun i ↦ isCompact_closedBall (a i) χ.rOut
  filter_upwards [hK.compl_mem_coclosedCompact_of_isClosed
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall)] with z hz
  exact cutoffTranslation_apply_of_notMem hL hd hn fun h ↦ hz <|
    iUnion_mono (fun _ ↦ ball_subset_closedBall) h

/-- On a proper space, the extension of the cut-off translation to `OnePoint E` is the identity
near `∞`. -/
theorem cutoffTranslationOnePoint_eventuallyEq_id :
    cutoffTranslationOnePoint χ a d hL hd =ᶠ[𝓝 ∞] id := by
  have h := OnePoint.map_eventuallyEq_map_nhds_infty
    (cutoffTranslation_eventuallyEq_id_coclosedCompact (a := a) hL hd (n := 1) le_rfl)
  rwa [coe_cutoffTranslation, OnePoint.map_id, ← coe_cutoffTranslationOnePoint] at h

/-- On a proper space, the inverse of the extension of the cut-off translation to `OnePoint E` is
the identity near `∞`. -/
theorem cutoffTranslationOnePoint_symm_eventuallyEq_id :
    (cutoffTranslationOnePoint χ a d hL hd).symm =ᶠ[𝓝 ∞] id := by
  have h := (cutoffTranslationOnePoint χ a d hL hd).symm.continuous.tendsto ∞
  rw [cutoffTranslationOnePoint_symm_infty] at h
  filter_upwards [h.eventually (cutoffTranslationOnePoint_eventuallyEq_id hL hd)] with p hp
  rw [id] at hp ⊢
  rw [Homeomorph.apply_symm_apply] at hp
  exact hp.symm

end ProperSpace

end SymplecticGeometry

end
