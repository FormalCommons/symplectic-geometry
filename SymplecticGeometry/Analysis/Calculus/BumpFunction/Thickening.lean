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
import TauCeti.Topology.MetricSpace.Thickening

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
(`ContDiffBump.normed_convolution_eq_right`, `ContDiffBump.tsupport_normed_convolution_subset`).

Averaging these cut-offs over many scales gives one whose derivative is small against the distance
to `K`: for `r, η > 0` there is a smooth `β` with values in `[0, 1]`, equal to `1` on a closed
thickening of `K`, with topological support in `cthickening r K`, and with
`infDist x K * ‖fderiv ℝ β x‖ ≤ η` everywhere
(`SymplecticGeometry.exists_contDiff_cutoff_infDist_mul_norm_fderiv_le`). It is the mean of the
cut-offs above at the scales `r / (3 * 4 ^ k)` for `k < N`. The derivative of the one at scale
`δ` vanishes unless `δ ≤ infDist x K ≤ 3 * δ`, where `infDist x K` times it is at most `3`, and
these bands are disjoint, so the mean has `infDist x K * ‖fderiv ℝ β x‖ ≤ 3 / N`.
-/

public section

open Metric MeasureTheory Set
open scoped Topology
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
  borelize E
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
    have hxK : infDist x K ≤ δ := (TauCeti.mem_cthickening_iff_infDist_le hK hδ.le).1 hx
    have h1 (y : E) (hy : infDist y K < 3 / 2 * δ) : g y = 1 := by
      have : 1 ≤ 5 / 2 - infDist y K / δ := by
        have : infDist y K / δ ≤ 3 / 2 := (div_le_iff₀ hδ).2 (by linarith)
        linarith
      simp [g, min_eq_left this]
    have hx1 : infDist x K < 3 / 2 * δ := by linarith
    refine (ρ.normed_convolution_eq_right (μ := μ) fun y hy ↦ ?_).trans (h1 x hx1)
    have := infDist_le_infDist_add_dist (x := y) (y := x) (s := K)
    have : dist y x < δ / 2 := hy
    rw [h1 y (by linarith), h1 x hx1]
  · -- The support of `g` lies in `cthickening (5 δ / 2) K`, and mollifying adds `δ / 2`.
    have hsupp : tsupport g ⊆ cthickening (5 / 2 * δ) K := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_cthickening
      have hlt : infDist y K < 5 / 2 * δ := by
        by_contra! h
        have : 5 / 2 - infDist y K / δ ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hδ]
          linarith
        exact hy (by simp [g, min_eq_right (this.trans zero_le_one), max_eq_left this])
      exact (TauCeti.mem_cthickening_iff_infDist_le hK (by positivity)).2 hlt.le
    rw [show 3 * δ = δ / 2 + 5 / 2 * δ by ring]
    refine ρ.tsupport_normed_convolution_subset.trans ?_
    rintro _ ⟨a, ha, y, hy, rfl⟩
    refine cthickening_cthickening_subset (by positivity) (by positivity) K
      (mem_cthickening_of_dist_le _ y _ _ (hsupp hy) ?_)
    simpa [dist_eq_norm] using ha
  · exact (norm_fderiv_le_of_lipschitz ℝ (hg.normed_convolution ρ (μ := μ)) (x₀ := x)).trans_eq
      (by rw [one_div]; exact NNReal.coe_mk _ _)

/-- For a set `K` in a finite-dimensional real normed space and `r, η > 0`, there is a smooth
function with values in `[0, 1]`, equal to `1` on some closed thickening of `K`, with topological
support in the closed `r`-thickening of `K`, such that the distance to `K` times the norm of its
derivative is at most `η` everywhere. -/
theorem exists_contDiff_cutoff_infDist_mul_norm_fderiv_le (K : Set E) {r η : ℝ} (hr : 0 < r)
    (hη : 0 < η) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧
      (∃ δ > 0, EqOn β 1 (cthickening δ K)) ∧ tsupport β ⊆ cthickening r K ∧
      ∀ x, infDist x K * ‖fderiv ℝ β x‖ ≤ η := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · exact ⟨0, contDiff_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ⟨1, one_pos, by simp⟩, by simp,
      fun x ↦ by simp [hη.le]⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / η)
  have hN0 : (0 : ℝ) < N := (div_pos three_pos hη).trans hN
  -- The scales `δ k = r / (3 * 4 ^ k)`; the bands `[δ k, 3 * δ k]` are pairwise disjoint.
  let δ : ℕ → ℝ := fun k ↦ r / (3 * 4 ^ k)
  have hδ (k : ℕ) : 0 < δ k := by positivity
  have h3δ (k : ℕ) : 3 * δ k ≤ r := by
    have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    simp only [δ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hanti {j k : ℕ} (hjk : j < k) : 4 * δ k ≤ δ j := by
    have : (4 : ℝ) ^ (j + 1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hjk
    simp only [δ]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_succ] at this
    nlinarith
  choose b hb hb01 hb1 hbs hbd using fun k ↦ exists_contDiff_cutoff_cthickening K (hδ k)
  -- The derivative of `b k` vanishes off the band `δ k ≤ infDist x K ≤ 3 * δ k`.
  have hband (k : ℕ) (x : E) (hx : fderiv ℝ (b k) x ≠ 0) :
      δ k ≤ infDist x K ∧ infDist x K ≤ 3 * δ k := by
    constructor
    · by_contra! h
      have : b k =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem
          (isOpen_thickening.mem_nhds ((mem_thickening_iff_infDist_lt hK).2 h))
          fun y hy ↦ hb1 k (thickening_subset_cthickening _ _ hy)
      exact hx (by rw [this.fderiv_eq, fderiv_const_apply])
    · by_contra! h
      refine hx (fderiv_of_notMem_tsupport (𝕜 := ℝ) fun hx' ↦ h.not_ge ?_)
      exact (TauCeti.mem_cthickening_iff_infDist_le hK (by linarith [hδ k])).1 (hbs k hx')
  have hmul (k : ℕ) (x : E) : infDist x K * ‖fderiv ℝ (b k) x‖ ≤ 3 := by
    by_cases hx : fderiv ℝ (b k) x = 0
    · simp [hx]
    calc infDist x K * ‖fderiv ℝ (b k) x‖ ≤ 3 * δ k * (1 / δ k) :=
          mul_le_mul (hband k x hx).2 (hbd k x) (norm_nonneg _) (by linarith [hδ k])
      _ = 3 := by field_simp [(hδ k).ne']
  have hdisj {j k : ℕ} (x : E) (hjk : j < k) (hj : fderiv ℝ (b j) x ≠ 0)
      (hk : fderiv ℝ (b k) x ≠ 0) : False := by
    linarith [(hband j x hj).1, (hband k x hk).2, hanti hjk, hδ k]
  -- The average of the first `N` cut-offs.
  refine ⟨fun x ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, b k x,
    contDiff_const.mul (ContDiff.sum fun k _ ↦ hb k), fun x ↦ ⟨?_, ?_⟩,
    ⟨δ N, hδ N, fun x hx ↦ ?_⟩, ?_, fun x ↦ ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ (hb01 k x).1)
  · refine inv_mul_le_one_of_le₀ ?_ hN0.le
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ (hb01 k x).2
  · have : ∀ k ∈ Finset.range N, b k x = 1 := fun k hk ↦
      hb1 k (cthickening_mono (by linarith [hanti (Finset.mem_range.1 hk), hδ N]) K hx)
    simp [Finset.sum_congr rfl this, hN0.ne']
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_cthickening
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
    exact cthickening_mono (h3δ k) K (hbs k (subset_tsupport _ hk))
  · have hdiff (k : ℕ) : DifferentiableAt ℝ (b k) x :=
      ((hb k).differentiable (by simp)).differentiableAt
    rw [fderiv_const_mul (DifferentiableAt.fun_sum fun k _ ↦ hdiff k),
      fderiv_fun_sum fun k _ ↦ hdiff k, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum : ∑ k ∈ Finset.range N, infDist x K * ‖fderiv ℝ (b k) x‖ ≤ 3 := by
      by_cases h : ∃ k ∈ Finset.range N, fderiv ℝ (b k) x ≠ 0
      · obtain ⟨k, hk, hkx⟩ := h
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun h ↦ (h hk).elim)]
        · exact hmul k x
        by_cases hj : fderiv ℝ (b j) x = 0
        · rw [hj, norm_zero, mul_zero]
        rcases hjk.lt_or_gt with hjk | hjk
        · exact (hdisj x hjk hj hkx).elim
        · exact (hdisj x hjk hkx hj).elim
      · push Not at h
        rw [Finset.sum_eq_zero fun k hk ↦ by rw [h k hk, norm_zero, mul_zero]]
        norm_num
    calc infDist x K * ((N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, fderiv ℝ (b k) x‖)
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, infDist x K * ‖fderiv ℝ (b k) x‖ := by
          rw [mul_left_comm, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_sum_le _ _) infDist_nonneg) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * 3 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ η := by
          rw [inv_mul_le_iff₀ hN0]
          linarith [(div_lt_iff₀ hη).1 hN]

end SymplecticGeometry

end
