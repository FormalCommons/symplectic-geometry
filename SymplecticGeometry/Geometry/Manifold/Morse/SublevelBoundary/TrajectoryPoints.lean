/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.DescendingCell
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.LevelSlice
import SymplecticGeometry.Geometry.Manifold.Morse.UnstableSet
import TauCeti.Topology.Homeomorph.CompactQuotient
import TauCeti.Topology.Homeomorph.SetCongr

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

* `TauCeti.IsAdaptedPseudoGradient.flow_eq_globalFlow`: the flow of an adapted pseudo-gradient is
  the global flow of its field.
* `TauCeti.IsAdaptedPseudoGradient.mapsTo_morseCellMap_closedBall_unstableSet`: the cell lies in
  the unstable set `W^u(p)` of `p`.
* `TauCeti.IsAdaptedPseudoGradient.bijOn_morseCellMap_sphere_unstableSet_inter_level`: the cell is
  a bijection from the unit sphere onto `W^u(p) ∩ {f = f p - ε}`, and
  `TauCeti.IsAdaptedPseudoGradient.morseCellMapSphereHomeomorph` is the resulting homeomorphism
  between them.
* `TauCeti.IsAdaptedPseudoGradient.bijOn_levelPoint_morseCellMap_sphere_unstableSet_inter_level`
  and `TauCeti.IsAdaptedPseudoGradient.continuousOn_levelPoint_morseCellMap_sphere`: pushing the
  attaching sphere down to such a level `d ≤ f p - ε` is a continuous bijection from the unit
  sphere onto `W^u(p) ∩ {f = d}`.

For the surjectivity, a point `x` of `W^u(p)` on the level is `Φ s y` for a point `y` of the
boundary sphere of the descending cell
(`TauCeti.MorseChart.exists_globalFlow_eq_of_mem_unstableSet`). That sphere lies on the same
level, so `x = y` (`TauCeti.IsAdaptedPseudoGradient.flow_eq_self_of_apply_flow_eq`). The inverse
is continuous since the sphere is compact and `M` is Hausdorff.

Pushing the sphere down to the level `d` composes the cell with the level point on `d`
(`TauCeti.IsAdaptedPseudoGradient.levelPoint`), a continuous bijection between the two level
slices of `W^u(p)` (`SymplecticGeometry.Geometry.Manifold.Morse.Stable.LevelSlice`).

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §§3 and 5.
-/

public section

open Function Metric Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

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
  ((isCompact_sphere 0 1).imageHomeomorph
    ((OpenPartialHomeomorph.continuousOn_morseCellMap hdisc hk).mono sphere_subset_closedBall)
    (hX.bijOn_morseCellMap_sphere_unstableSet_inter_level φ hφ hk hkp hε hdisc).injOn).trans
    (.setCongr (hX.bijOn_morseCellMap_sphere_unstableSet_inter_level φ hφ hk hkp hε hdisc).image_eq)

/-- The homeomorphism `TauCeti.IsAdaptedPseudoGradient.morseCellMapSphereHomeomorph` is the cell
`w ↦ ψ⁻¹(√ε • (w, 0))` of the normalized chart `ψ` of `φ`. -/
@[simp]
theorem coe_morseCellMapSphereHomeomorph_apply (w : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (hX.morseCellMapSphereHomeomorph φ hφ hk hkp hε hdisc w : M) =
      φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w := by
  simp [morseCellMapSphereHomeomorph, IsCompact.imageHomeomorph_apply]

/-- **Pushing the attaching sphere down to a lower level is continuous.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.bijOn_morseCellMap_sphere_unstableSet_inter_level`, let
`d ≤ f p - ε` be a level such that no critical value of `f` lies in `[d, f p - ε]`. Then sending
`w` to the point on the level `d` of the orbit of `ψ⁻¹(√ε • (w, 0))`, where `ψ` is the normalized
chart of `φ`, is continuous on the unit sphere of `ℝᵏ`. -/
theorem continuousOn_levelPoint_morseCellMap_sphere {d : ℝ} (hd : d ≤ f p - ε)
    (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d (f p - ε)) :
    ContinuousOn
      (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
      (sphere 0 1) :=
  (hX.continuousOn_levelPoint_unstableSet_inter_level hd (by linarith) hgap).comp
    ((OpenPartialHomeomorph.continuousOn_morseCellMap hdisc hk).mono sphere_subset_closedBall)
    (hX.bijOn_morseCellMap_sphere_unstableSet_inter_level φ hφ hk hkp hε hdisc).mapsTo

/-- **The attaching sphere pushed down to a lower level is the slice of the unstable manifold
there.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.bijOn_morseCellMap_sphere_unstableSet_inter_level`, let
`d ≤ f p - ε` be a level such that no critical value of `f` lies in `[d, f p - ε]`. Then sending
`w` to the point on the level `d` of the orbit of `ψ⁻¹(√ε • (w, 0))`, where `ψ` is the normalized
chart of `φ`, is a bijection from the unit sphere of `ℝᵏ` onto the points of the unstable set of
`p` on the level `d`. -/
theorem bijOn_levelPoint_morseCellMap_sphere_unstableSet_inter_level {d : ℝ} (hd : d ≤ f p - ε)
    (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d (f p - ε)) :
    BijOn
      (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
      (sphere 0 1) (hX.flow.unstableSet p ∩ {x | f x = d}) :=
  (hX.bijOn_levelPoint_unstableSet_inter_level hd (by linarith) hgap).comp
    (hX.bijOn_morseCellMap_sphere_unstableSet_inter_level φ hφ hk hkp hε hdisc)

end IsAdaptedPseudoGradient

end TauCeti

end
