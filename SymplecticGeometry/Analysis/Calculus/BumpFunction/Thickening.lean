/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Smooth cut-offs of thickenings with derivative of size `1 / δ`

For a set `K` in a finite-dimensional real normed space `E` and `δ > 0`, there is a smooth
`β : E → ℝ` with values in `[0, 1]`, equal to `1` on the closed thickening `cthickening δ K`,
with topological support in `cthickening (3 * δ) K`, and with `‖fderiv ℝ β x‖ ≤ 1 / δ` at every
point (`SymplecticGeometry.exists_contDiff_cutoff_cthickening`). The constants `3` and `1` do not
depend on `K`, `δ` or `E`.

The cut-off is the mollification of the clamped distance
`x ↦ max 0 (min 1 (5 / 2 - infDist x K / δ))`, which is `δ⁻¹`-Lipschitz, by a normalized bump of
outer radius `δ / 2`. The mollification keeps the Lipschitz constant
(Tau Ceti's `LipschitzWith.normed_convolution`), the values in `[0, 1]`
(`ContDiffBump.normed_convolution_mem_Icc`), and moves the level sets by at most the radius
(`ContDiffBump.normed_convolution_eq_of_eqOn`, `ContDiffBump.tsupport_normed_convolution_subset`).
-/

public section

open Metric MeasureTheory Set
open scoped ContDiff Convolution

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a set `K` in a finite-dimensional real normed space and `δ > 0`, there is a smooth
function with values in `[0, 1]`, equal to `1` on the closed `δ`-thickening of `K`, with
topological support in the closed `3 δ`-thickening of `K`, whose derivative has norm at most
`1 / δ` everywhere. -/
theorem exists_contDiff_cutoff_cthickening (K : Set E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧ EqOn β 1 (cthickening δ K) ∧
      tsupport β ⊆ cthickening (3 * δ) K ∧ ∀ x, ‖fderiv ℝ β x‖ ≤ 1 / δ := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · exact ⟨0, contDiff_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp, by simp,
      fun x ↦ by simp [hδ.le]⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  -- The clamped distance to `K`: `1` within `3 δ / 2` of `K`, `0` beyond `5 δ / 2`.
  let g : E → ℝ := fun x ↦ max 0 (min 1 (5 / 2 - infDist x K / δ))
  let L : NNReal := ⟨δ⁻¹, (inv_pos.2 hδ).le⟩
  have hlin : LipschitzWith L fun x ↦ 5 / 2 - infDist x K / δ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, show (5 / 2 - infDist x K / δ) - (5 / 2 - infDist y K / δ) =
        -((infDist x K - infDist y K) / δ) by ring, abs_neg, abs_div, abs_of_pos hδ,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using
        (lipschitz_infDist_pt K).dist_le_mul x y) (inv_pos.2 hδ).le
  have hg : LipschitzWith L g := (hlin.const_min 1).const_max 0
  have hg01 (x : E) : g x ∈ Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hgi : LocallyIntegrable g μ := hg.continuous.locallyIntegrable
  let ρ : ContDiffBump (0 : E) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let β := ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  refine ⟨β, ρ.contDiff_normed_convolution hgi, ρ.normed_convolution_mem_Icc hgi hg01,
    fun x hx ↦ ?_, ?_, fun x ↦ ?_⟩
  · -- Near a point of `cthickening δ K`, `g` is `1` on the ball of radius `δ / 2`.
    have hxK : infDist x K ≤ δ :=
      ENNReal.toReal_le_of_le_ofReal hδ.le (mem_cthickening_iff.1 hx)
    have heq : EqOn g (fun _ ↦ (1 : ℝ)) (ball x ρ.rOut) := fun y hy ↦ by
      have hy : infDist y K < 3 / 2 * δ := by
        have := infDist_le_infDist_add_dist (x := y) (y := x) (s := K)
        have : dist y x < δ / 2 := hy
        linarith
      have : 1 ≤ 5 / 2 - infDist y K / δ := by
        have : infDist y K / δ ≤ 3 / 2 := (div_le_iff₀ hδ).2 (by linarith)
        linarith
      simp [g, min_eq_left this]
    have h1 := ρ.normed_convolution_mem_Icc (μ := μ) (a := 1) (b := 1)
      (locallyIntegrable_const 1) (fun _ ↦ ⟨le_rfl, le_rfl⟩) x
    rw [← ρ.normed_convolution_eq_of_eqOn heq] at h1
    exact le_antisymm h1.2 h1.1
  · -- The support of `g` lies in `cthickening (5 δ / 2) K`, and mollifying adds `δ / 2`.
    have hsupp : tsupport g ⊆ cthickening (5 / 2 * δ) K := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_cthickening
      have hlt : infDist y K < 5 / 2 * δ := by
        by_contra! h
        have : 5 / 2 - infDist y K / δ ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hδ]
          linarith
        exact hy (by simp [g, min_eq_right (this.trans zero_le_one), max_eq_left this])
      obtain ⟨z, hz, hyz⟩ := (infDist_lt_iff hK).1 hlt
      exact mem_cthickening_of_dist_le y z _ K hz hyz.le
    rw [show 3 * δ = δ / 2 + 5 / 2 * δ by ring]
    refine ρ.tsupport_normed_convolution_subset.trans ?_
    rintro _ ⟨a, ha, y, hy, rfl⟩
    refine cthickening_cthickening_subset (by positivity) (by positivity) K
      (mem_cthickening_of_dist_le _ y _ _ (hsupp hy) ?_)
    simpa [dist_eq_norm] using ha
  · exact (norm_fderiv_le_of_lipschitz ℝ (hg.normed_convolution ρ (μ := μ)) (x₀ := x)).trans_eq
      (by rw [one_div]; exact NNReal.coe_mk _ _)

end SymplecticGeometry

end
