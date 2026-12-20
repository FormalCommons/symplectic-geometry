/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Smoothness of the cell of a chart

For an open partial homeomorphism `ψ` onto an open subset of `ℝⁿ`, Tau Ceti's
`OpenPartialHomeomorph.morseCellMap` is the cell `w ↦ ψ⁻¹(√ε • (w, 0))` on `ℝᵏ`, `k ≤ n`. Tau
Ceti proves that it is continuous on the closed unit disc when the closed disc of radius `√ε` in
the first `k` coordinates lies in the target. This file adds its differential calculus: the cell
is `ψ⁻¹` after an injective linear map, so when `ψ` is a partial diffeomorphism the cell is smooth
with injective differential wherever `√ε • (w, 0)` lies in the target. For the normalized chart of
a Morse chart at a critical point of index `k`, `f` takes the value `f p - ε ‖w‖²` along the cell
on the closed disc, and since the closed disc has unique derivatives the differential of `f` along
the cell at a point `w` of the closed unit disc is `u ↦ -2ε ⟪w, u⟫`; in particular it vanishes on
`(ℝ ∙ w)ᗮ`.

## Main results

* `OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le`: the points `√ε • (w, 0)`
  with `‖w‖ ≤ 1` lie in the target of a chart containing the negative-coordinate disc.
* `OpenPartialHomeomorph.morseCellMap_eq_symm_comp`: the cell is `ψ⁻¹` after the linear map
  `w ↦ √ε • (w, 0)`.
* `PartialDiffeomorph.contMDiffAt_morseCellMap` and
  `PartialDiffeomorph.injective_mfderiv_morseCellMap`: the cell of a partial diffeomorphism onto
  an open subset of `ℝⁿ` is smooth with injective differential where it is defined.
* `TauCeti.MorseChart.mvfderiv_mfderiv_morseCellMap`: along the cell of the normalized chart of a
  Morse chart, the differential of `f` is `u ↦ -2ε ⟪w, u⟫` at `w` for `‖w‖ ≤ 1`.
* `TauCeti.MorseChart.mvfderiv_mfderiv_morseCellMap_eq_zero`: in particular it vanishes on
  `(ℝ ∙ w)ᗮ`.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §§5 and 7.
-/

public section

open Function Metric Set
open LinearIsometry (piLpExtendByZero)
open scoped ContDiff Manifold RealInnerProductSpace

namespace OpenPartialHomeomorph

variable {M : Type*} [TopologicalSpace M] {n k : ℕ}

/-- A point `√ε • (w, 0)` with `w` in the closed unit disc lies in the target of a chart `ψ` whose
target contains the closed negative-coordinate disc of radius `√ε`. -/
theorem smul_piLpExtendByZero_mem_target_of_norm_le
    {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target) (hk : k ≤ n)
    {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ≤ 1) :
    √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w ∈ ψ.target := by
  have h := ψ.map_source (morseCellMap_mem_source hdisc hk hw)
  rwa [apply_morseCellMap hdisc hk hw] at h

/-- The cell of an open partial homeomorphism `ψ` onto an open subset of `ℝⁿ` is `ψ⁻¹` after the
linear map `w ↦ √ε • (w, 0)`. -/
theorem morseCellMap_eq_symm_comp (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hk : k ≤ n) (ε : ℝ) :
    ψ.morseCellMap hk ε =
      ψ.symm ∘ (√ε • (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap) :=
  funext fun w ↦ by simp [morseCellMap_def]

end OpenPartialHomeomorph

namespace PartialDiffeomorph

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n k : ℕ} {r : WithTop ℕ∞}
  (Ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) r)
  (hk : k ≤ n) {ε : ℝ} {w : EuclideanSpace ℝ (Fin k)}

/-- **A Morse cell is smooth.** If `Ψ` is a `C^r` partial diffeomorphism onto an open subset of
`ℝⁿ` and `√ε • (w, 0)` lies in its target, then the cell `w ↦ Ψ⁻¹(√ε • (w, 0))` is `C^r` at
`w`. -/
theorem contMDiffAt_morseCellMap
    (hw : √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w ∈ Ψ.target) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I r
      (Ψ.toOpenPartialHomeomorph.morseCellMap hk ε) w := by
  rw [OpenPartialHomeomorph.morseCellMap_eq_symm_comp, coe_toOpenPartialHomeomorph_symm]
  exact ((Ψ.symm.contMDiffOn _ hw).contMDiffAt (Ψ.open_target.mem_nhds hw)).comp w
    (ContinuousLinearMap.contMDiff _).contMDiffAt

/-- **A Morse cell is an immersion.** If `Ψ` is a partial diffeomorphism onto an open subset of
`ℝⁿ`, `0 < ε` and `√ε • (w, 0)` lies in its target, then the differential at `w` of the cell
`w ↦ Ψ⁻¹(√ε • (w, 0))` is injective. -/
theorem injective_mfderiv_morseCellMap (hr : r ≠ 0) (hε : 0 < ε)
    (hw : √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w ∈ Ψ.target) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I
      (Ψ.toOpenPartialHomeomorph.morseCellMap hk ε) w) := by
  rw [OpenPartialHomeomorph.morseCellMap_eq_symm_comp, coe_toOpenPartialHomeomorph_symm]
  refine TauCeti.injective_mfderiv_comp
    ((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Ψ.symm hw).isInvertible_mfderiv hr).injective ?_
  rw [ContinuousLinearMap.mfderiv_eq]
  exact (smul_right_injective (EuclideanSpace ℝ (Fin n)) (Real.sqrt_pos.2 hε).ne').comp
    (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).injective

end PartialDiffeomorph

namespace TauCeti.MorseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {p : M}
  (φ : MorseChart E f p) {k : ℕ} (hk : k ≤ Module.finrank ℝ E) {ε : ℝ}
  {w : EuclideanSpace ℝ (Fin k)}

/-- **The differential of `f` along a Morse cell.** Let `φ` be a Morse chart of `f` at a critical
point `p` of index `k`, `ψ` its normalized chart and `ε > 0` such that the closed disc of radius
`√ε` in the first `k` coordinates lies in the target of `ψ`. For `w` in the closed unit disc and
every `u`, the differential of `f` at the point `ψ⁻¹(√ε • (w, 0))`, applied to the image of `u`
under the differential at `w` of the cell `w ↦ ψ⁻¹(√ε • (w, 0))`, is `-2ε ⟪w, u⟫`, the differential
at `w` of `v ↦ f p - ε ‖v‖²`. -/
theorem mvfderiv_mfderiv_morseCellMap
    (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = k) (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    (hw : ‖w‖ ≤ 1) (u : EuclideanSpace ℝ (Fin k)) :
    mvfderiv 𝓘(ℝ, E) f (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
        (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε) w u) =
      -(2 * ε) * ⟪w, u⟫ := by
  set ψ := φ.normalizedChart.toOpenPartialHomeomorph
  have hquad : ∀ y ∈ ψ.source, f y = f p + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2 :=
    fun y hy ↦ by
      rw [← hkp]
      exact φ.eq_quadratic_normalizedChart (φ.normalizedChart_source ▸ hy)
  have hs : ψ.morseCellMap hk ε w ∈ ψ.source :=
    OpenPartialHomeomorph.morseCellMap_mem_source hdisc hk hw
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (ψ.morseCellMap hk ε w) :=
    (φ.contMDiffAt (φ.normalizedChart_source ▸ hs)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ψ.morseCellMap hk ε) w :=
    (φ.normalizedChart.contMDiffAt_morseCellMap hk
      (OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le hdisc hk
        hw)).mdifferentiableAt (by simp)
  have hD := (mdifferentiableAt_iff_differentiableAt.1 (hf.comp w hc)).hasFDerivAt
  have hg := (((hasFDerivAt_id w).norm_sq).const_mul ε).const_sub (f p)
  have hD' : HasFDerivWithinAt (f ∘ ψ.morseCellMap hk ε) _ (closedBall 0 1) w :=
    hg.hasFDerivWithinAt.congr
      (fun v hv ↦ OpenPartialHomeomorph.apply_morseCellMap_eq_sub_mul_norm_sq hdisc hquad hk
        hε.le (mem_closedBall_zero_iff.1 hv))
      (OpenPartialHomeomorph.apply_morseCellMap_eq_sub_mul_norm_sq hdisc hquad hk hε.le hw)
  have heq := (TauCeti.uniqueDiffOn_closedBall 0 one_pos w
    (mem_closedBall_zero_iff.2 hw)).eq hD.hasFDerivWithinAt hD'
  rw [← mvfderiv_comp_apply w hf hc u, mvfderiv_eq_fderiv_apply _ w u, heq]
  simp
  ring

/-- **The differential of `f` along a Morse cell vanishes on `(ℝ ∙ w)ᗮ`.** Under the hypotheses of
`mvfderiv_mfderiv_morseCellMap`, the differential of `f` at the point `ψ⁻¹(√ε • (w, 0))` vanishes
on the image of `(ℝ ∙ w)ᗮ` under the differential at `w` of the cell `w ↦ ψ⁻¹(√ε • (w, 0))`. -/
theorem mvfderiv_mfderiv_morseCellMap_eq_zero
    (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = k) (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    (hw : ‖w‖ ≤ 1) {u : EuclideanSpace ℝ (Fin k)} (hu : u ∈ (ℝ ∙ w)ᗮ) :
    mvfderiv 𝓘(ℝ, E) f (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
        (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε) w u) = 0 := by
  rw [φ.mvfderiv_mfderiv_morseCellMap hk hkp hε hdisc hw u,
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 hu, mul_zero]

end TauCeti.MorseChart

end
