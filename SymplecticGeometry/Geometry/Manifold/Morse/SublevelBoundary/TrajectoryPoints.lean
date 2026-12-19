/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.DescendingCell
public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import Mathlib.Topology.Homeomorph.Lemmas
import SymplecticGeometry.Geometry.Manifold.Morse.UnstableSet

/-!
# The attaching sphere of a Morse cell is a level slice of the unstable manifold

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M`, with flow
`Φ = hX.flow`, and let `φ` be a Morse chart of `f` at a critical point `p` of index `k` in which
`X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ`, such as the chart `𝔬.chart p` of orientation data
`𝔬 : TauCeti.MorseOrientation f X`. Let `ψ` be its normalized chart
(`TauCeti.MorseChart.normalizedChart`), in which `f = f p - Σ_{j < k} yⱼ² + Σ_{j ≥ k} yⱼ²`, and
let `ε > 0` be such that the closed disc of radius `√ε` in the first `k` coordinates lies in the
target of `ψ`. The cell `w ↦ ψ⁻¹(√ε • (w, 0))` of `OpenPartialHomeomorph.morseCellMap` sends the
unit sphere of `ℝᵏ` to the level `f p - ε`. We show that it is the level slice of the unstable
manifold of `p` there.

## Main results

* `TauCeti.MorseChart.negativeExtend_mem_target_of_negativeDisc_subset`: the disc condition on
  `ψ` gives the condition on the ball of radius `√(2ε)` in the coordinates of negative weight that
  the results of `Morse/UnstableSet.lean` ask for.
* `TauCeti.MorseChart.morseCellMap_normalizedChart_image_closedBall`: the image of the unit disc
  under the cell is the descending cell `TauCeti.MorseChart.descendingCell φ √(2ε)`.
* `TauCeti.IsAdaptedPseudoGradient.flow_eq_globalFlow`: the flow of an adapted pseudo-gradient is
  the global flow of its field.
* `TauCeti.IsAdaptedPseudoGradient.mapsTo_morseCellMap_closedBall_unstableSet`: the cell lies in
  the unstable set `W^u(p)` of `p`.
* `TauCeti.IsAdaptedPseudoGradient.bijOn_morseCellMap_sphere_unstableSet_inter_level`: the cell is
  a bijection from the unit sphere onto `W^u(p) ∩ {f = f p - ε}`, and
  `TauCeti.IsAdaptedPseudoGradient.morseCellMapSphereHomeomorph` is the resulting homeomorphism
  between them.

For the surjectivity, a point `x` of `W^u(p)` on the level is `Φ s y` for a point `y` of the
boundary sphere of the descending cell
(`TauCeti.MorseChart.exists_globalFlow_eq_of_mem_unstableSet`). That sphere lies on the same
level, so `x = y` (`TauCeti.IsAdaptedPseudoGradient.flow_eq_self_of_apply_flow_eq`). The inverse
is continuous since the sphere is compact and `M` is Hausdorff.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §§3 and 5.
-/

public section

open Function Metric Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace MorseChart

variable {f : M → ℝ} {x : M} (φ : MorseChart E f x) {k : ℕ} {ε : ℝ}

/-- **From the negative disc of the normalized chart to the ball of negative coordinates.** If the
closed disc of radius `√ε ≥ 0` in the first `k` normalized coordinates, `k` being the Morse
index, lies in the target of the normalized chart of `φ`, then every vector with coordinates `c`
of negative weight, `‖c‖ ≤ √(2ε)`, and `0` of positive weight lies in the target of `φ`. -/
theorem negativeExtend_mem_target_of_negativeDisc_subset
    (hkx : manifoldMorseIndex 𝓘(ℝ, E) f x = k) (hε : 0 ≤ ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    {c : EuclideanSpace ℝ {i // φ.weight i < 0}} (hc : ‖c‖ ≤ √(2 * ε)) :
    φ.negativeExtend c.ofLp ∈ φ.toChart.target := by
  subst hkx
  have hsq : ‖c‖ ^ 2 ≤ 2 * ε := by
    have h := pow_le_pow_left₀ (norm_nonneg c) hc 2
    rwa [Real.sq_sqrt (by linarith)] at h
  have hmem := hdisc (a := φ.normalizedCoord (φ.negativeExtend c.ofLp)) ⟨?_, ?_⟩
  · simpa using hmem
  · rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_normalizedCoord_sq, sum_coord_negativeExtend_sq]
    linarith
  · exact (φ.forall_normalizedCoord_eq_zero_iff _).2 fun i hi ↦
      φ.coord_negativeExtend_of_not_weight_neg _ hi

/-- **The Morse cell of the normalized chart is a descending cell.** If the closed disc of radius
`√ε` in the first `k` normalized coordinates, `k` being the Morse index, lies in the target of
the normalized chart `ψ` of `φ`, then the image of the unit disc under the cell
`w ↦ ψ⁻¹(√ε • (w, 0))` is the descending cell of radius `√(2ε)` of `φ`. -/
theorem morseCellMap_normalizedChart_image_closedBall (hk : k ≤ Module.finrank ℝ E)
    (hkx : manifoldMorseIndex 𝓘(ℝ, E) f x = k) (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target) :
    φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε '' closedBall 0 1 =
      φ.descendingCell √(2 * ε) := by
  rw [OpenPartialHomeomorph.morseCellMap_image_closedBall hdisc hk hε,
    φ.descendingCell_eq (Real.sqrt_nonneg _) fun c hc ↦
      φ.negativeExtend_mem_target_of_negativeDisc_subset hkx hε.le hdisc hc,
    Real.sq_sqrt (by linarith), hkx]
  ext y
  simp

end MorseChart

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- The flow of an adapted pseudo-gradient is the global flow of its field. -/
theorem flow_eq_globalFlow :
    hX.flow = globalFlow X (hX.contMDiff.of_le (by simp)) hX.isCompleteVectorField :=
  Flow.ext fun t y ↦ by rw [hX.flow_apply, globalFlow_apply]

variable {p : M} (φ : MorseChart E f p)
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  {k : ℕ} (hk : k ≤ Module.finrank ℝ E) (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = k) {ε : ℝ}
  (hε : 0 < ε)
  (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
    φ.normalizedChart.toOpenPartialHomeomorph.target)

include hφ hkp hε hdisc

/-- **The Morse cell lies in the unstable manifold.** Let `φ` be a Morse chart of `f` at a
critical point `p` of index `k` in which the adapted pseudo-gradient `X` is the linear field of
the chart, and let the closed disc of radius `√ε` in the first `k` normalized coordinates lie in
the target of the normalized chart `ψ` of `φ`. Then the cell `w ↦ ψ⁻¹(√ε • (w, 0))` sends the unit
disc into the unstable set of `p`. -/
theorem mapsTo_morseCellMap_closedBall_unstableSet :
    MapsTo (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε) (closedBall 0 1)
      (hX.flow.unstableSet p) := by
  rw [mapsTo_iff_image_subset, φ.morseCellMap_normalizedChart_image_closedBall hk hkp hε hdisc,
    hX.flow_eq_globalFlow]
  exact φ.descendingCell_subset_unstableSet _ _
    (fun y hy ↦ φ.eq_field_of_coord_mfderiv hy (hφ y hy))
    fun c hc ↦ φ.negativeExtend_mem_target_of_negativeDisc_subset hkp hε.le hdisc hc

/-- **The attaching sphere is the level slice of the unstable manifold.** Let `φ` be a Morse
chart of `f` at a critical point `p` of index `k` in which the adapted pseudo-gradient `X` is the
linear field of the chart, and let the closed disc of radius `√ε` in the first `k` normalized
coordinates lie in the target of the normalized chart `ψ` of `φ`, with `ε > 0`. Then the cell
`w ↦ ψ⁻¹(√ε • (w, 0))` is a bijection from the unit sphere of `ℝᵏ` onto the points of the
unstable set of `p` on the level `f p - ε`. -/
theorem bijOn_morseCellMap_sphere_unstableSet_inter_level :
    BijOn (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε) (sphere 0 1)
      (hX.flow.unstableSet p ∩ {x | f x = f p - ε}) := by
  set ψ := φ.normalizedChart.toOpenPartialHomeomorph
  have hf : ∀ y ∈ ψ.source, f y = f p + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2 :=
    fun y hy ↦ by
      rw [← hkp]
      exact φ.eq_quadratic_normalizedChart (φ.normalizedChart_source ▸ hy)
  have hρ {c : EuclideanSpace ℝ {i // φ.weight i < 0}} (hc : ‖c‖ ≤ √(2 * ε)) :=
    φ.negativeExtend_mem_target_of_negativeDisc_subset hkp hε.le hdisc hc
  have himage := φ.morseCellMap_normalizedChart_image_closedBall hk hkp hε hdisc
  refine ⟨fun w hw ↦ ⟨hX.mapsTo_morseCellMap_closedBall_unstableSet φ hφ hk hkp hε hdisc
      (sphere_subset_closedBall hw), ?_⟩,
    (ψ.injOn_morseCellMap hdisc hk hε).mono sphere_subset_closedBall, ?_⟩
  · exact ψ.apply_morseCellMap_of_norm_eq_one hdisc hf hk hε.le (mem_sphere_zero_iff_norm.1 hw)
  rintro x ⟨hx, hfx⟩
  rw [mem_ofPred_eq] at hfx
  -- The point `x` lies in the descending cell of radius `√(2ε)`.
  have hcell : x ∈ φ.descendingCell √(2 * ε) := by
    have hxp : x ≠ p := fun h ↦ by rw [h] at hfx; linarith
    rw [hX.flow_eq_globalFlow] at hx
    obtain ⟨s, c, hc, hsc, -⟩ := φ.exists_globalFlow_eq_of_mem_unstableSet _ _
      (fun y hy ↦ φ.eq_field_of_coord_mfderiv hy (hφ y hy)) (Real.sqrt_pos.2 (by linarith))
      (fun c hc ↦ hρ hc) hx hxp
    rw [← hX.flow_eq_globalFlow] at hsc
    have hfy : f (φ.toChart.symm (φ.negativeExtend c.ofLp)) = f p - ε := by
      rw [φ.apply_toChart_symm_negativeExtend (hρ hc.le), hc, Real.sq_sqrt (by linarith)]
      ring
    rw [← hsc, hX.flow_eq_self_of_apply_flow_eq (by rw [hsc, hfx, hfy])]
    exact φ.toChart_symm_negativeExtend_mem_descendingCell hc.le
  rw [← himage] at hcell
  obtain ⟨w, hw, rfl⟩ := hcell
  refine ⟨w, ?_, rfl⟩
  rw [← ψ.closedBall_inter_preimage_morseCellMap_sublevel hdisc hf hk hε]
  exact ⟨hw, hfx.le⟩

/-- **The attaching sphere is homeomorphic to the level slice of the unstable manifold.** Under the
hypotheses of `TauCeti.IsAdaptedPseudoGradient.bijOn_morseCellMap_sphere_unstableSet_inter_level`,
the cell `w ↦ ψ⁻¹(√ε • (w, 0))` of the normalized chart `ψ` of `φ` is a homeomorphism from the
unit sphere of `ℝᵏ` onto the points of the unstable set of `p` on the level `f p - ε`. -/
noncomputable def morseCellMapSphereHomeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ≃ₜ ↥(hX.flow.unstableSet p ∩ {x | f x = f p - ε}) :=
  Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective _
      (hX.bijOn_morseCellMap_sphere_unstableSet_inter_level φ hφ hk hkp hε hdisc).bijective)
    (((OpenPartialHomeomorph.continuousOn_morseCellMap hdisc hk).mono
      sphere_subset_closedBall).mapsToRestrict
      (hX.bijOn_morseCellMap_sphere_unstableSet_inter_level φ hφ hk hkp hε hdisc).mapsTo)

/-- The homeomorphism `TauCeti.IsAdaptedPseudoGradient.morseCellMapSphereHomeomorph` is the cell
`w ↦ ψ⁻¹(√ε • (w, 0))` of the normalized chart `ψ` of `φ`. -/
@[simp]
theorem coe_morseCellMapSphereHomeomorph_apply (w : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (hX.morseCellMapSphereHomeomorph φ hφ hk hkp hε hdisc w : M) =
      φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w := by
  rfl

end IsAdaptedPseudoGradient

end TauCeti

end
