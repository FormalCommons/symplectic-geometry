/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import SymplecticGeometry.Algebra.Order.BigOperators.Group.Finset
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Convolution
import SymplecticGeometry.Analysis.Calculus.FDeriv.FirstOrderVanishing
import SymplecticGeometry.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Smooth cut-offs of thickenings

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
(`ContDiffBump.normed_convolution_eq_right`,
`ContDiffBump.tsupport_normed_convolution_subset_cthickening_of_ae`).

Averaging these cut-offs over many scales gives one whose derivative is small against the distance
to `K`: for `r, η > 0` there is a smooth `β` with values in `[0, 1]`, equal to `1` on a closed
thickening of `K`, with topological support in `cthickening r K`, and with
`infDist x K * ‖fderiv ℝ β x‖ ≤ η` everywhere
(`SymplecticGeometry.exists_contDiff_cutoff_infDist_mul_norm_fderiv_le`). It is the mean of the
cut-offs above at the scales `r / (3 * 4 ^ k)` for `k < N`, which has
`infDist x K * ‖fderiv ℝ β x‖ ≤ 3 / N`
(`SymplecticGeometry.exists_contDiff_cutoff_infDist_mul_norm_fderiv_le_three_div`). The derivative
of the one at scale `δ` vanishes unless `δ ≤ infDist x K ≤ 3 * δ`, where `infDist x K` times it is
at most `3`, and these bands are disjoint, so at each point at most one term of the mean
contributes (`Finset.sum_le_of_forall_le_of_ne_zero_imp_eq`). The two facts about one cut-off hold
for any function that is constant on a thickening of `K` (Tau Ceti's
`TauCeti.fderiv_eq_zero_of_eqOn_const`) or supported in a closed thickening of `K`
(`SymplecticGeometry.fderiv_eq_zero_of_tsupport_subset_cthickening` and
`SymplecticGeometry.infDist_mul_norm_fderiv_le_of_tsupport_subset_cthickening`).

For a compact `K` inside an open `O` and a function `f` that is `C¹` on `O` and zero on `K`, this
gives a smooth cut-off `β` equal to `1` near `K`, with compact support in `O`, such that
`‖f x‖ * ‖fderiv ℝ β x‖ ≤ η` everywhere
(`IsCompact.exists_contDiff_cutoff_norm_mul_norm_fderiv_le`): near `K`, `‖f‖` is at most a
constant times the distance to `K` (`IsCompact.exists_eventually_norm_le_mul_infDist`), and the
averaged cut-off is taken inside a thickening of `K` on which that bound holds.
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
  let ρ : ContDiffBump (0 : E) := TauCeti.ballBump 0 hδ
  let β := ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  refine ⟨β, ρ.contDiff_normed_convolution hgi, ρ.normed_convolution_mem_Icc hgi (.of_forall hg01),
    fun x hx ↦ ?_, ?_, fun x ↦ ?_⟩
  · -- Near a point of `cthickening δ K`, `g` is `1` on the ball of radius `δ / 2`.
    have hxK : infDist x K ≤ δ := infDist_le_of_mem_cthickening hδ.le hx
    have h1 (y : E) (hy : infDist y K < 3 / 2 * δ) : g y = 1 := by
      have : 1 ≤ 5 / 2 - infDist y K / δ := by
        have : infDist y K / δ ≤ 3 / 2 := (div_le_iff₀ hδ).2 (by linarith)
        linarith
      simp [g, min_eq_left this]
    have hx1 : infDist x K < 3 / 2 * δ := by linarith
    refine (ρ.normed_convolution_eq_right (μ := μ) fun y hy ↦ ?_).trans (h1 x hx1)
    have := infDist_le_infDist_add_dist (x := y) (y := x) (s := K)
    have : dist y x < δ / 2 := by simpa [ρ] using hy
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
    have hρ : ρ.rOut = δ / 2 := TauCeti.ballBump_rOut 0 hδ
    rw [show 3 * δ = δ / 2 + 5 / 2 * δ by ring, ← hρ]
    refine (ρ.tsupport_normed_convolution_subset_cthickening_of_ae (μ := μ) (K := tsupport g)
      (ae_of_all _ fun _ ↦ image_eq_zero_of_notMem_tsupport)).trans ?_
    exact (cthickening_subset_of_subset _ hsupp).trans
      (cthickening_cthickening_subset ρ.rOut_pos.le (by positivity) K)
  · exact (norm_fderiv_le_of_lipschitz ℝ (hg.normed_convolution ρ (μ := μ)) (x₀ := x)).trans_eq
      (by rw [one_div]; exact NNReal.coe_mk _ _)

section Band

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A function whose topological support lies in the closed `R`-thickening of a set `K`, with
`R ≥ 0`, has derivative zero at every point at distance more than `R` from `K`. -/
theorem fderiv_eq_zero_of_tsupport_subset_cthickening {K : Set E} {R : ℝ} (hR : 0 ≤ R)
    {f : E → F} (hf : tsupport f ⊆ cthickening R K) {x : E} (hx : R < infDist x K) :
    fderiv 𝕜 f x = 0 := by
  refine fderiv_of_notMem_tsupport (𝕜 := 𝕜) fun hx' ↦ ?_
  exact hx.not_ge (infDist_le_of_mem_cthickening hR (hf hx'))

/-- If the topological support of `f` lies in the closed `R`-thickening of `K`, with `R ≥ 0`,
and `‖fderiv 𝕜 f x‖ ≤ C`, then the distance from `x` to `K` times `‖fderiv 𝕜 f x‖` is at most
`R * C`. -/
theorem infDist_mul_norm_fderiv_le_of_tsupport_subset_cthickening {K : Set E} {R C : ℝ}
    (hR : 0 ≤ R) {f : E → F} (hf : tsupport f ⊆ cthickening R K) {x : E}
    (hC : ‖fderiv 𝕜 f x‖ ≤ C) : infDist x K * ‖fderiv 𝕜 f x‖ ≤ R * C := by
  by_cases hx : R < infDist x K
  · rw [fderiv_eq_zero_of_tsupport_subset_cthickening hR hf hx, norm_zero, mul_zero]
    exact mul_nonneg hR ((norm_nonneg _).trans hC)
  · exact mul_le_mul (not_lt.1 hx) hC (norm_nonneg _) hR

end Band

/-- For a set `K` in a finite-dimensional real normed space, `r > 0` and `N ≥ 1`, there is a
smooth function with values in `[0, 1]`, equal to `1` on the closed `r / (3 * 4 ^ N)`-thickening
of `K`, with topological support in the closed `r`-thickening of `K`, such that the distance to
`K` times the norm of its derivative is at most `3 / N` everywhere. -/
theorem exists_contDiff_cutoff_infDist_mul_norm_fderiv_le_three_div (K : Set E) {r : ℝ}
    (hr : 0 < r) {N : ℕ} (hN : 0 < N) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧
      EqOn β 1 (cthickening (r / (3 * 4 ^ N)) K) ∧ tsupport β ⊆ cthickening r K ∧
      ∀ x, infDist x K * ‖fderiv ℝ β x‖ ≤ 3 / N := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · exact ⟨0, contDiff_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp, by simp,
      fun x ↦ by
        simp only [infDist_empty, fderiv_zero, Pi.zero_apply, norm_zero, mul_zero]; positivity⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- The scales `δ k = r / (3 * 4 ^ k)`; the bands `[δ k, 3 * δ k]` are pairwise disjoint.
  let δ : ℕ → ℝ := fun k ↦ r / (3 * 4 ^ k)
  have hδ (k : ℕ) : 0 < δ k := by positivity
  have h3δ (k : ℕ) : 3 * δ k ≤ r := by
    simp only [δ]
    rw [mul_div_assoc', mul_div_mul_left _ _ three_ne_zero]
    exact div_le_self hr.le (one_le_pow₀ (by norm_num))
  have hanti {j k : ℕ} (hjk : j < k) : 4 * δ k ≤ δ j := by
    simp only [δ]
    field_simp
    exact (pow_succ' (4 : ℝ) j).symm ▸ pow_le_pow_right₀ (by norm_num) hjk
  choose b hb hb01 hb1 hbs hbd using fun k ↦ exists_contDiff_cutoff_cthickening K (hδ k)
  -- The derivative of `b k` vanishes off the band `δ k ≤ infDist x K ≤ 3 * δ k`, so no two of
  -- them are nonzero at the same point.
  have hdisj {j k : ℕ} (x : E) (hjk : j < k) (hj : fderiv ℝ (b j) x ≠ 0)
      (hk : fderiv ℝ (b k) x ≠ 0) : False := by
    have h1 := not_lt.1 fun h ↦ hj (TauCeti.fderiv_eq_zero_of_eqOn_const ℝ isOpen_thickening
      ((hb1 j).mono (thickening_subset_cthickening _ _)) ((mem_thickening_iff_infDist_lt hK).2 h))
    have h2 := not_lt.1 fun h ↦ hk (fderiv_eq_zero_of_tsupport_subset_cthickening
      (by linarith [hδ k]) (hbs k) h)
    linarith [hanti hjk, hδ k]
  -- The average of the first `N` cut-offs.
  refine ⟨fun x ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, b k x,
    contDiff_const.mul (ContDiff.sum fun k _ ↦ hb k), fun x ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_, ?_,
    fun x ↦ ?_⟩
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
      fderiv_fun_sum fun k _ ↦ hdiff k, norm_smul, Real.norm_of_nonneg (by positivity),
      div_eq_inv_mul]
    -- Each term is at most `3`, and at most one of them is nonzero.
    have hsum : ∑ k ∈ Finset.range N, infDist x K * ‖fderiv ℝ (b k) x‖ ≤ 3 := by
      refine Finset.sum_le_of_forall_le_of_ne_zero_imp_eq three_pos.le (fun k _ ↦ ?_)
        fun j _ k _ hj hk ↦ ?_
      · exact (infDist_mul_norm_fderiv_le_of_tsupport_subset_cthickening (by linarith [hδ k])
          (hbs k) (hbd k x)).trans_eq (by field_simp [(hδ k).ne'])
      replace hj := norm_ne_zero_iff.1 (right_ne_zero_of_mul hj)
      replace hk := norm_ne_zero_iff.1 (right_ne_zero_of_mul hk)
      rcases lt_trichotomy j k with h | h | h
      exacts [(hdisj x h hj hk).elim, h, (hdisj x h hk hj).elim]
    calc _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, infDist x K * ‖fderiv ℝ (b k) x‖ := by
          rw [mul_left_comm, ← Finset.mul_sum]
          gcongr
          exacts [infDist_nonneg, norm_sum_le _ _]
      _ ≤ (N : ℝ)⁻¹ * 3 := by gcongr

/-- For a set `K` in a finite-dimensional real normed space and `r, η > 0`, there is a smooth
function with values in `[0, 1]`, equal to `1` on some closed thickening of `K`, with topological
support in the closed `r`-thickening of `K`, such that the distance to `K` times the norm of its
derivative is at most `η` everywhere. -/
theorem exists_contDiff_cutoff_infDist_mul_norm_fderiv_le (K : Set E) {r η : ℝ} (hr : 0 < r)
    (hη : 0 < η) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧
      (∃ δ > 0, EqOn β 1 (cthickening δ K)) ∧ tsupport β ⊆ cthickening r K ∧
      ∀ x, infDist x K * ‖fderiv ℝ β x‖ ≤ η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / η)
  have hN0 : (0 : ℝ) < N := (div_pos three_pos hη).trans hN
  obtain ⟨β, hβ, hβ01, hβ1, hβs, hβd⟩ :=
    exists_contDiff_cutoff_infDist_mul_norm_fderiv_le_three_div K hr (Nat.cast_pos.1 hN0)
  refine ⟨β, hβ, hβ01, ⟨_, by positivity, hβ1⟩, hβs, fun x ↦ (hβd x).trans ?_⟩
  rw [div_le_iff₀ hN0]
  linarith [(div_lt_iff₀ hη).1 hN]

end SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `K` be a compact subset of an open set `O` of a finite-dimensional real normed space, and
let `f` be `C¹` on `O` and zero on `K`. For every `η > 0` there is a smooth function `β` with
values in `[0, 1]`, equal to `1` on a neighbourhood of `K`, with compact support inside `O`, such
that `‖f x‖ * ‖fderiv ℝ β x‖ ≤ η` for every `x`. -/
theorem IsCompact.exists_contDiff_cutoff_norm_mul_norm_fderiv_le {K O : Set E} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) {f : E → F} (hf : ContDiffOn ℝ 1 f O)
    (hf0 : ∀ x ∈ K, f x = 0) {η : ℝ} (hη : 0 < η) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ K, β x = 1) ∧
      HasCompactSupport β ∧ tsupport β ⊆ O ∧ ∀ x, ‖f x‖ * ‖fderiv ℝ β x‖ ≤ η := by
  -- `‖f‖ ≤ A d` on an open `V ⊇ K`, `d` the distance to `K`; take a closed thickening inside.
  obtain ⟨A, hA⟩ := hK.exists_eventually_norm_le_mul_infDist subset_rfl hO hKO hf
    fun z hz ↦ hf0 z hz.1
  obtain ⟨V, hVo, hKV, hVA⟩ := mem_nhdsSet_iff_exists.1 hA
  obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open (hVo.inter hO) (subset_inter hKV hKO)
  set A' := max A 0
  obtain ⟨β, hβ, hβ01, ⟨δ, hδ, hβ1⟩, hβs, hβd⟩ :=
    SymplecticGeometry.exists_contDiff_cutoff_infDist_mul_norm_fderiv_le K hr
      (by positivity : 0 < η / (A' + 1))
  refine ⟨β, hβ, hβ01, ?_, hK.cthickening.of_isClosed_subset (isClosed_tsupport β) hβs,
    hβs.trans (hrV.trans inter_subset_right), fun x ↦ ?_⟩
  · exact Filter.eventually_of_mem (isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening hδ K))
      fun x hx ↦ hβ1 (thickening_subset_cthickening _ _ hx)
  by_cases hx : x ∈ tsupport β
  · have hfx : ‖f x‖ ≤ A' * infDist x K :=
      (hVA (hrV (hβs hx)).1).trans (by gcongr; exacts [infDist_nonneg, le_max_left A 0])
    calc ‖f x‖ * ‖fderiv ℝ β x‖ ≤ A' * (infDist x K * ‖fderiv ℝ β x‖) := by
          rw [← mul_assoc]; gcongr
      _ ≤ A' * (η / (A' + 1)) := by gcongr; exact hβd x
      _ ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [le_max_right A 0]
  · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero, mul_zero]
    exact hη.le

end
