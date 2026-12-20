/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.OrientationSign
public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.CellMap
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The differential of a Morse cell through the unstable frame

Let `X` be a pseudo-gradient adapted to `f`, linear in a Morse chart `φ` of `f` at a critical
point `p` of index `k`, let `ψ` be the normalized chart of `φ`, and let `ε > 0` be such that the
closed disc of radius `√ε` in the first `k` normalized coordinates lies in the target of `ψ`. The
cell `w ↦ ψ⁻¹(√ε • (w, 0))` on the closed unit disc of `ℝᵏ` lies in the unstable manifold of `p`,
whose tangent spaces Tau Ceti frames by `TauCeti.IsAdaptedPseudoGradient.unstableFrame φ`, a map
from the space `{i // φ.weight i < 0} → ℝ` of coordinates of negative weight.

This file shows that the differential of the cell at a point `w` of the closed unit disc is the
unstable frame at the image of `w` after the linear equivalence
`TauCeti.MorseChart.cellFrameEquiv φ hε`, which is the scaling by `√ε` followed by the inverse of
the negative normalized coordinates `TauCeti.MorseChart.negativeNormalizedCoord`. Since `√ε > 0`,
this equivalence carries the standard orientation of `ℝᵏ` where the inverse of the negative
normalized coordinates does, so the orientation of the cell given by the standard orientation of
`ℝᵏ` is compared with that of the unstable frame by `TauCeti.MorseOrientation.normalizedSign`.

The proof reads both sides in the chart `φ`. The linear backward orbit of a point of the cell stays
on the cell, so the time `0` is a time of linear backward flow there, and
`TauCeti.IsAdaptedPseudoGradient.mfderiv_unstableFrame` says that the derivative of `φ` sends the
frame on `c` to the vector with coordinates `c` of negative weight and `0` elsewhere. In the chart
`φ` the cell is the linear map `w ↦ √ε • (w, 0)` followed by the inverse of the normalized
coordinates, and `TauCeti.MorseChart.normalizedCoord_negativeExtend` identifies the inverse of the
normalized coordinates on the first `k` coordinates with the extension by zero from the
coordinates of negative weight.

## Main results

* `TauCeti.MorseChart.cellFrameEquiv`: the linear equivalence `c ↦ N⁻¹(√ε • c)`, `N` being the
  negative normalized coordinates, with `TauCeti.MorseChart.map_cellFrameEquiv_orientation`: it
  maps every orientation as `N⁻¹` does.
* `TauCeti.IsAdaptedPseudoGradient.mfderiv_morseCellMap_eq_unstableFrame`: the differential of
  the cell at `w` with `‖w‖ ≤ 1` is the unstable frame at the image of `w` after
  `TauCeti.MorseChart.cellFrameEquiv`.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3.
-/

public section

open Function Metric Set
open LinearIsometry (piLpExtendByZero)
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace MorseChart

variable {f : M → ℝ} {p : M} (φ : MorseChart E f p)

/-- The linear equivalence `c ↦ N⁻¹(√ε • c)` from `ℝᵏ` onto the coordinates of negative weight
of a Morse chart of index `k`, `N` being the negative normalized coordinates
`TauCeti.MorseChart.negativeNormalizedCoord`, for `ε > 0`. Along the cell
`w ↦ ψ⁻¹(√ε • (w, 0))` of the normalized chart `ψ`, it turns the differential of the cell into
the unstable frame (`TauCeti.IsAdaptedPseudoGradient.mfderiv_morseCellMap_eq_unstableFrame`). -/
noncomputable def cellFrameEquiv {ε : ℝ} (hε : 0 < ε) :
    EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) ≃ₗ[ℝ] ({i // φ.weight i < 0} → ℝ) :=
  (LinearEquiv.smulOfNeZero ℝ _ √ε (Real.sqrt_pos.2 hε).ne').trans φ.negativeNormalizedCoord.symm

omit [FiniteDimensional ℝ E] in
@[simp]
theorem cellFrameEquiv_apply {ε : ℝ} (hε : 0 < ε)
    (c : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))) :
    φ.cellFrameEquiv hε c = φ.negativeNormalizedCoord.symm (√ε • c) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- **The orientation of the cell.** For `ε > 0`, the equivalence `c ↦ N⁻¹(√ε • c)` maps every
orientation of `ℝᵏ` to the same orientation of the coordinates of negative weight as the inverse
`N⁻¹` of the negative normalized coordinates. -/
theorem map_cellFrameEquiv_orientation {ε : ℝ} (hε : 0 < ε)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))) :
    Orientation.map _ (φ.cellFrameEquiv hε) o =
      Orientation.map _ φ.negativeNormalizedCoord.symm o := by
  rw [cellFrameEquiv, Orientation.map_trans,
    Orientation.map_smulOfNeZero_of_pos o (Real.sqrt_pos.2 hε)]

end MorseChart

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X)
  {p : M} (φ : MorseChart E f p)

/-- **The differential of a Morse cell through the unstable frame.** Let `X` be linear in a Morse
chart `φ` of `f` at a critical point `p` of index `k`, let `ψ` be the normalized chart of `φ`, and
let `ε > 0` be such that the closed disc of radius `√ε` in the first `k` normalized coordinates
lies in the target of `ψ`. For `w` in the closed unit disc of `ℝᵏ`, the differential at `w` of
the cell `w ↦ ψ⁻¹(√ε • (w, 0))` sends `c` to the unstable frame, at the image of `w`, on
`N⁻¹(√ε • c)`, `N` being the negative normalized coordinates
(`TauCeti.MorseChart.cellFrameEquiv`). -/
theorem mfderiv_morseCellMap_eq_unstableFrame
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E),
        manifoldMorseIndex 𝓘(ℝ, E) f p ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    {w : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))} (hw : ‖w‖ ≤ 1)
    (c : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))) 𝓘(ℝ, E)
        (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap manifoldMorseIndex_le_finrank ε)
        w c =
      hX.unstableFrame φ
        (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap manifoldMorseIndex_le_finrank ε w)
        (φ.cellFrameEquiv hε c) := by
  set ψ := φ.normalizedChart.toOpenPartialHomeomorph with hψ
  set L : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    √ε • (piLpExtendByZero 2 ℝ ℝ
      (Fin.castLEEmb manifoldMorseIndex_le_finrank)).toContinuousLinearMap
  have hL (v : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))) :
      φ.normalizedCoord.symm (L v) =
      φ.negativeExtend (φ.negativeNormalizedCoord.symm (√ε • v)) := by
    rw [← φ.normalizedCoord_symm_piLpExtendByZero]
    simp [L]
  -- The points `√ε • (v, 0)` with `‖v‖ ≤ 1` lie in the target of `ψ`, so their images under the
  -- inverse of the normalized coordinates lie in the target of `φ`.
  have hmem {v : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))} (hv : ‖v‖ ≤ 1) :
      φ.normalizedCoord.symm (L v) ∈ φ.toChart.target := by
    simpa [hψ, L] using OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le hdisc
      manifoldMorseIndex_le_finrank hv
  have hcell (v : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))) :
      ψ.morseCellMap manifoldMorseIndex_le_finrank ε v =
        φ.toChart.symm (φ.normalizedCoord.symm (L v)) := by
    simp [hψ, OpenPartialHomeomorph.morseCellMap_def, L]
  set y₀ := ψ.morseCellMap manifoldMorseIndex_le_finrank ε w with hy₀def
  have hy₀ : y₀ ∈ φ.toChart.source := by
    rw [hy₀def, hcell]
    exact φ.toChart.map_target (hmem hw)
  have hchart : φ.toChart y₀ = φ.negativeExtend (φ.negativeNormalizedCoord.symm (√ε • w)) := by
    rw [hy₀def, hcell, φ.toChart.right_inv (hmem hw), hL]
  -- The linear backward orbit of `y₀` stays on the cell, so the time `0` is admissible.
  have hT : (0 : ℝ) ∈ hX.linearBackwardTimes φ y₀ := by
    refine (hX.mem_linearBackwardTimes φ).2 ⟨by simpa using hy₀, fun t ht ↦ ?_⟩
    have hwt : ‖Real.exp t • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
      exact (mul_le_of_le_one_left (norm_nonneg w) (Real.exp_le_one_iff.2 ht)).trans hw
    rw [neg_zero, Flow.map_zero_apply, hchart, φ.linearFlow_coord_negativeExtend,
      ← map_smul, LinearEquiv.symm_apply_apply, ← map_smul, ← map_smul, smul_comm, ← hL]
    exact hmem hwt
  have hF := hX.mfderiv_unstableFrame hφ hT (φ.cellFrameEquiv hε c)
  rw [neg_zero, Flow.map_zero, comp_id, Real.exp_zero, one_smul] at hF
  have hinv := isInvertible_mfderiv_chart
    (IsManifold.maximalAtlas_subset_of_le (by simp) φ.mem_maximalAtlas) hy₀
  refine hinv.injective (Eq.trans ?_ hF.symm)
  -- In the chart `φ`, the cell is the linear map `φ.normalizedCoord.symm ∘ L` near `w`.
  have hcellD : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
      𝓘(ℝ, E)
      (ψ.morseCellMap manifoldMorseIndex_le_finrank ε) w :=
    (φ.normalizedChart.contMDiffAt_morseCellMap manifoldMorseIndex_le_finrank
      (OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le hdisc _
        hw)).mdifferentiableAt (by simp)
  have hchartD : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y₀ :=
    (contMDiffAt_of_mem_maximalAtlas φ.mem_maximalAtlas hy₀).mdifferentiableAt (by simp)
  have heq : φ.toChart ∘ ψ.morseCellMap manifoldMorseIndex_le_finrank ε =ᶠ[nhds w]
      ⇑(φ.normalizedCoord.symm.toContinuousLinearMap.comp L) := by
    have hopen : IsOpen ((fun v ↦ φ.normalizedCoord.symm (L v)) ⁻¹' φ.toChart.target) :=
      φ.toChart.open_target.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds (hmem hw)] with v hv
    rw [comp_apply, hcell, φ.toChart.right_inv hv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  refine (mfderiv_comp_apply w hchartD hcellD c).symm.trans ?_
  rw [heq.mfderiv_eq, ContinuousLinearMap.mfderiv_eq, MorseChart.cellFrameEquiv_apply, ← hL]
  -- `Filter.EventuallyEq.mfderiv_eq` inserts `tangentSpaceCast`, the identity of `E` between two
  -- tangent spaces at equal points, which `tangentSpaceCast_apply` removes.
  exact tangentSpaceCast_apply _ _ _

/-- **The differential of a Morse cell on `ℝᵏ` through the unstable frame.** The form of
`TauCeti.IsAdaptedPseudoGradient.mfderiv_morseCellMap_eq_unstableFrame` for a cell on `ℝᵏ`, `k`
being any number equal to the Morse index of `p`: the differential at `w` with `‖w‖ ≤ 1` of the
cell `w ↦ ψ⁻¹(√ε • (w, 0))` sends `c` to the unstable frame, at the image of `w`, on
`N⁻¹(√ε • c)`, once `c` is read in `ℝ^(index p)` along `k = index p`. -/
theorem mfderiv_morseCellMap_eq_unstableFrame_of_eq
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {k : ℕ} (hk : k ≤ Module.finrank ℝ E) (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = k)
    {ε : ℝ} (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ≤ 1) (c : EuclideanSpace ℝ (Fin k)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
        (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε) w c =
      hX.unstableFrame φ (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)
        (φ.cellFrameEquiv hε (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hkp.symm) c)) := by
  subst hkp
  simpa using hX.mfderiv_morseCellMap_eq_unstableFrame φ hφ hε hdisc hw c

end IsAdaptedPseudoGradient

end TauCeti

end
