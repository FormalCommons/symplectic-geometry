/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.QuadraticPeakSection
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Analysis.Complex.QuotientDel.Transverse
import SymplecticGeometry.Analysis.Complex.Avoidance

/-!
# The local correction for `∂` of the pencil quotient

Let `D` be rescaled unitary charts of radius `ρ₀ > 0` on a boundaryless manifold, with `J`
compatible with `σ`. This file proves `RescaledUnitaryCharts.exists_local_correction_quotientDel`:
for a pair of sections whose readings in the chart at `x` have `3`-jets at most `B` and whose `∂̄`
readings have `2`-jets at most `B * k ^ (-1/2)` on the ball of radius `11 / 10`, subtracting a
quadratic peak section `D.quadraticPeakSection k x w` with `‖w‖ ≤ δ` from the numerator makes the
cut-off transversality quantity `D.quotientDelCutQuantity ε k` at least `δ / log (1 / δ) ^ p` at
the points of the image of a fixed ball. It is the counterpart for the pencil quotient of
`RescaledUnitaryCharts.exists_local_correction_del`.

## Proof

If the pair is small at the centre, or its denominator is small compared with it, the cut-off
quantity is `ε / 16` near the centre
(`RescaledUnitaryCharts.exists_forall_quotientDelCutQuantity_eq_of_norm_lt`), and `w = 0`.
Otherwise the denominator is at least `ε / 10` on a ball of radius `R` depending on `ε` and `B`,
by the mean value inequality. Both readings divided by the cut-off Gaussian, in the complex
coordinates `TauCeti.complexToRealEuclideanIsometry ι`, have bounded `3`-jets and conjugate
Wirtinger derivatives of size `O(k ^ (-1/2))` in `C²`
(`RescaledUnitaryCharts.exists_forall_jetNormAt_reading_div_peakFunction_comp_le`), so the local
estimate on the ball of radius `R`
(`SymplecticGeometry.exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel_ball`) gives
`w`. Near the points of the unit ball, the reading of the corrected numerator divided by the cut-off
Gaussian is the divided numerator minus `quadraticPerturbation w`
(`RescaledUnitaryCharts.reading_sub_quadraticPeakSection_eventuallyEq`), so the alternative of the
local estimate is the one that
`RescaledUnitaryCharts.exists_le_quotientDelTransversalityQuantity_of_flat` turns into a lower
bound on the transversality quantity. Its constant and its additive `C * k ^ (-1/2)` are absorbed
into one more power of `log (1 / δ)` (`SymplecticGeometry.exists_pos_forall_mul_div_log_pow_le`
and `SymplecticGeometry.eventually_mul_rpow_neg_half_le_div_log_pow`). The proof follows that of
`RescaledUnitaryCharts.exists_local_correction_del`, with the local estimate and the change of
chart for the quotient in place of those for `∂ s`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of CP²*][Auroux2000]
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- A step of `exists_local_correction_quotientDel`: the reading of a section corrected by a
quadratic peak section near a point `z` of the open unit ball, for `k₀ ≤ k` with
`1 < k ^ (1 / 6)` and `1 < ρ₀ * √k`. Let `e = complexToRealEuclideanIsometry ι` and let `g₀` be
the reading of `s` in the chart at `x` divided by the cut-off Gaussian, read through `e`, `C³` at
`e⁻¹ z` with `3`-jet norm at most `C₁` there. If the `2`-jet norms of `quadraticPerturbation w`
at `e⁻¹ z` and of the Gaussian at `z` are at most `KQ` and `LG`, then the reading of
`s - D.quadraticPeakSection k x w` is `C²` at `z` with `2`-jet norm at most
`4 * (C₁ + KQ) * LG` there, and near `e⁻¹ z` that reading divided by the cut-off Gaussian, read
through `e`, is `g₀ - quadraticPerturbation w`. -/
private theorem reading_sub_quadraticPeakSection_near {k : ℕ} (hk : k₀ ≤ k)
    (hk6 : 1 < (k : ℝ) ^ (1 / 6 : ℝ)) (hkρ : 1 < ρ₀ * √k) (x : M) (s : Π y, PowerBundle P k y)
    (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) {z : StdSpace ι} (hz : ‖z‖ < 1) {C₁ KQ LG : ℝ}
    (hC : ContDiffAt ℝ 3 ((fun y ↦ D.reading k x s y / peakFunction k y) ∘
      complexToRealEuclideanIsometry ι) ((complexToRealEuclideanIsometry ι).symm z))
    (hJ : jetNormAt ℝ 3 ((fun y ↦ D.reading k x s y / peakFunction k y) ∘
      complexToRealEuclideanIsometry ι) ((complexToRealEuclideanIsometry ι).symm z) ≤ C₁)
    (hKQ : jetNormAt ℝ 2 (quadraticPerturbation w) ((complexToRealEuclideanIsometry ι).symm z) ≤
      KQ)
    (hLG : jetNormAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z ≤ LG) :
    ContDiffAt ℝ 2 (D.reading k x (s - D.quadraticPeakSection k x w)) z ∧
      jetNormAt ℝ 2 (D.reading k x (s - D.quadraticPeakSection k x w)) z ≤
        4 * (C₁ + KQ) * LG ∧
      (fun v ↦ D.reading k x (s - D.quadraticPeakSection k x w)
          (complexToRealEuclideanIsometry ι v) /
          peakFunction k (complexToRealEuclideanIsometry ι v))
        =ᶠ[𝓝 ((complexToRealEuclideanIsometry ι).symm z)]
        fun v ↦ ((fun y ↦ D.reading k x s y / peakFunction k y) ∘
          complexToRealEuclideanIsometry ι) v - quadraticPerturbation w v := by
  set e := complexToRealEuclideanIsometry ι
  set g₀ := (fun y ↦ D.reading k x s y / peakFunction k y) ∘ e
  -- The corrected reading, divided by the Gaussian, read in complex coordinates.
  set Φ : StdSpace ι → ℂ := (fun v ↦ g₀ v - quadraticPerturbation w v) ∘ e.symm
  have hev : D.reading k x (s - D.quadraticPeakSection k x w) =ᶠ[𝓝 z]
      fun y ↦ Φ y * (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) := by
    filter_upwards [D.reading_sub_quadraticPeakSection_eventuallyEq hk x s w (by linarith)
      (by linarith)] with y hy
    rw [hy]
    simp [Φ, g₀, e]
  have hqp : ContDiff ℝ 3 (quadraticPerturbation w) :=
    (contDiff_quadraticPerturbation w).restrict_scalars ℝ
  have hΦC : ContDiffAt ℝ 2 Φ z :=
    ((hC.sub hqp.contDiffAt).of_le (by norm_num)).comp z e.symm.contDiff.contDiffAt
  have hΦJ : jetNormAt ℝ 2 Φ z ≤ C₁ + KQ := by
    rw [jetNormAt_comp_linearIsometryEquiv]
    refine (jetNormAt_sub_le (hC.of_le (by norm_num)) (hqp.contDiffAt.of_le (by norm_num))).trans
      (add_le_add ((jetNormAt_mono _ _ (by norm_num : (2 : ℕ) ≤ 3)).trans hJ) hKQ)
  have hGC : ContDiffAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z :=
    contDiff_ofReal_gaussian.contDiffAt
  refine ⟨(hΦC.mul hGC).congr_of_eventuallyEq hev, ?_, ?_⟩
  · rw [jetNormAt_congr_of_eventuallyEq 2 hev]
    refine (jetNormAt_fun_mul_le hΦC hGC).trans ?_
    have h0 := jetNormAt_nonneg (𝕜 := ℝ) 2 Φ z
    calc (2 : ℝ) ^ 2 * jetNormAt ℝ 2 Φ z *
          jetNormAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z ≤
          2 ^ 2 * (C₁ + KQ) * LG :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΦJ (by norm_num)) hLG (jetNormAt_nonneg _ _ _)
            (mul_nonneg (by norm_num) (h0.trans hΦJ))
      _ = 4 * (C₁ + KQ) * LG := by norm_num
  · have h1 := hev.comp_tendsto (e.continuous.tendsto' (e.symm z) z (by simp))
    have hm : e (e.symm z) ∈ ball (0 : StdSpace ι) ((k : ℝ) ^ (1 / 6 : ℝ)) := by
      rw [e.apply_symm_apply, mem_ball_zero_iff]
      linarith
    filter_upwards [h1, e.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hm)]
      with v hv hv1
    simp only [Function.comp_apply] at hv ⊢
    rw [hv, peakFunction_eqOn_ball k hv1,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
    simp [Φ, g₀]

/-- **The local correction for `∂` of the pencil quotient.** On a boundaryless manifold, let `J`
be compatible with `σ`, `ρ₀ > 0`, `ι` nonempty, `ε > 0` and `B : ℝ`. There are `r₁ > 0`, `p > 0`
and `δ₀ > 0` such that for every `0 < δ < δ₀`, for all large `k`, every centre `x` and every pair
`s` of sections of `PowerBundle P k` whose components have readings in the chart at `x` that are
`C³` with `3`-jet norms at most `B`, and `∂̄` readings with `2`-jet norms at most `B * k ^ (-1/2)`,
at every point of the ball of radius `11 / 10`, some `w` with `‖w‖ ≤ δ` makes the cut-off
transversality quantity of the pair `(s.1, s.2 - D.quadraticPeakSection k x w)` at least
`δ / log (1 / δ) ^ p` at every point `(D.chart k x)⁻¹ z` with `‖z‖ ≤ r₁`. -/
theorem exists_local_correction_quotientDel [I.Boundaryless] [DecidableEq ι] [Nonempty ι]
    (hJ : σ.Compatible J) (hρ₀ : 0 < ρ₀) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ r₁ > 0, ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y),
        (∀ z ∈ ball (0 : StdSpace ι) (11 / 10),
          ContDiffAt ℝ 3 (D.reading k x fun y ↦ (s y).1) z ∧
          jetNormAt ℝ 3 (D.reading k x fun y ↦ (s y).1) z ≤ B ∧
          jetNormAt ℝ 2 (D.dbarReading k x fun y ↦ (s y).1) z ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        (∀ z ∈ ball (0 : StdSpace ι) (11 / 10),
          ContDiffAt ℝ 3 (D.reading k x fun y ↦ (s y).2) z ∧
          jetNormAt ℝ 3 (D.reading k x fun y ↦ (s y).2) z ≤ B ∧
          jetNormAt ℝ 2 (D.dbarReading k x fun y ↦ (s y).2) z ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        ∃ w : EuclideanSpace ℂ (ι ⊕ Sym2 ι), ‖w‖ ≤ δ ∧
          ∀ z ∈ closedBall (0 : StdSpace ι) r₁,
            δ / Real.log (1 / δ) ^ p ≤
              D.quotientDelCutQuantity ε k
                (fun y ↦ ((s y).1, (s y).2 - D.quadraticPeakSection k x w y))
                ((D.chart k x).symm z) := by
  set e := complexToRealEuclideanIsometry ι
  obtain ⟨C₁, hC₁⟩ := D.exists_forall_jetNormAt_reading_div_peakFunction_comp_le hρ₀ B
  obtain ⟨rs, hrs, -, hsmall⟩ := D.exists_forall_quotientDelCutQuantity_eq_of_norm_lt hε B
  obtain ⟨KQ, hKQ0, hKQ⟩ :=
    exists_jetNormAt_quadraticPerturbation_le (isCompact_closedBall (0 : EuclideanSpace ℂ ι) 1)
  obtain ⟨LG, -, hLG⟩ := exists_jetNormAt_le_of_isCompact (𝕜 := ℝ) (r := 2)
    (contDiff_ofReal_gaussian (E := StdSpace ι)) (isCompact_closedBall (0 : StdSpace ι) 1)
  set B' := max B 1
  have hB' : 0 < B' := lt_max_of_lt_right one_pos
  -- The constant of the local estimate: it bounds the `3`-jets and the inverse of the denominator.
  set A := max (max C₁ 1) (10 / ε)
  have hA : 1 ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁A : C₁ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hAε : A⁻¹ ≤ ε / 10 := inv_le_of_inv_le₀ (by positivity) (by
    rw [inv_div]
    exact le_max_right _ _)
  obtain ⟨r₀, hr₀, p, -, hball⟩ :=
    exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel_ball (σ := ι) hA
  -- The radius on which the denominator is at least `ε / 10`.
  set R := min (1 / 2) (ε / (20 * B'))
  have hR : 0 < R := lt_min (by norm_num) (by positivity)
  have hR2 : R ≤ 1 / 2 := min_le_left _ _
  obtain ⟨δ₁, hδ₁, hloc⟩ := hball R hR (by linarith)
  obtain ⟨Cf, hCf1, hCf⟩ := D.exists_le_quotientDelTransversalityQuantity_of_flat hJ hρ₀
    (c := ε / 10) (by positivity) (max B (4 * (C₁ + KQ) * LG))
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := exists_pos_forall_mul_div_log_pow_le (c := 1 / (2 * Cf)) (C := 1)
    (K := 1) (by positivity) hδ₁ le_rfl p
  set r₁ := min rs (R * min r₀ (1 / 2))
  refine ⟨r₁, lt_min hrs (mul_pos hR (lt_min hr₀ (by norm_num))), p + 1, p.succ_pos,
    min δ₂ (min (ε / 16) (Real.exp (-1))),
    lt_min hδ₂ (lt_min (by positivity) (Real.exp_pos _)), fun δ hδ hδδ₀ ↦ ?_⟩
  have hδ₂δ : δ < δ₂ := hδδ₀.trans_le (min_le_left _ _)
  have hδε : δ ≤ ε / 16 := hδδ₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδe : δ < Real.exp (-1) := hδδ₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ < 1 := hδe.trans_le (Real.exp_le_one_iff.2 (by norm_num))
  obtain ⟨hδδ₁, hlog0, hfin⟩ := hδ₂' δ hδ hδ₂δ
  rw [div_one] at hδδ₁
  have hlog1 : 1 ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, le_neg]
    exact ((Real.log_lt_iff_lt_exp hδ).2 hδe).le
  set θ := δ / Real.log (1 / δ) ^ p
  have hθ : 0 < θ := div_pos hδ (pow_pos hlog0 _)
  -- The lower bound is at most `ε / 16`, and at most half of `θ / Cf`.
  have hδε' : δ / Real.log (1 / δ) ^ (p + 1) ≤ ε / 16 :=
    (div_le_self hδ.le (one_le_pow₀ hlog1)).trans hδε
  have hfin' : δ / Real.log (1 / δ) ^ (p + 1) ≤ θ / (2 * Cf) := by
    rw [div_one, one_mul] at hfin
    exact hfin.trans_eq (by simp only [θ]; ring)
  filter_upwards [hC₁, hCf, eventually_mul_rpow_neg_half_le_div_log_pow C₁ hρ₀ k₀ p hδ hδ1,
    eventually_mul_rpow_neg_half_le_div_log_pow (2 * Cf ^ 2) hρ₀ k₀ p hδ hδ1]
    with k hk₁ hkf hev hev₂ x s hs₁ hs₂
  obtain ⟨hev₁, hk, hk6, hkρ⟩ := hev
  replace hev₂ := hev₂.1
  -- The case of a small pair, or of a small denominator: `w = 0`.
  by_cases hcase : ‖s x‖ < 3 * ε / 4 ∨ ‖(s x).1‖ < ‖s x‖ / 5
  · refine ⟨0, by simpa using hδ.le, fun z hz ↦ ?_⟩
    have h0 : (fun y ↦ ((s y).1, (s y).2 - D.quadraticPeakSection k x 0 y)) = s := by
      funext y
      simp [quadraticPeakSection_zero]
    rw [h0, hsmall hk x s
      (fun z hz ↦ ⟨(hs₁ z hz).1.of_le (by norm_num),
        (jetNormAt_mono _ z (by norm_num : (1 : ℕ) ≤ 3)).trans (hs₁ z hz).2.1⟩)
      (fun z hz ↦ ⟨(hs₂ z hz).1.of_le (by norm_num),
        (jetNormAt_mono _ z (by norm_num : (1 : ℕ) ≤ 3)).trans (hs₂ z hz).2.1⟩)
      hcase z (closedBall_subset_closedBall (min_le_left _ _) hz)]
    exact hδε'
  push Not at hcase
  obtain ⟨hcase₁, hcase₂⟩ := hcase
  set f₁ := D.reading k x fun y ↦ (s y).1
  set f₂ := D.reading k x fun y ↦ (s y).2
  set h₀ := (fun y ↦ f₁ y / peakFunction k y) ∘ e
  set g₀ := (fun y ↦ f₂ y / peakFunction k y) ∘ e
  have hq₁ := hk₁ x (fun y ↦ (s y).1) hs₁
  have hq₂ := hk₁ x (fun y ↦ (s y).2) hs₂
  -- On the unit ball, the cut-off Gaussian is the Gaussian.
  have hpeak : ∀ y : StdSpace ι, ‖y‖ < 1 →
      peakFunction k y = (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) := fun y hy ↦
    peakFunction_eqOn_ball k (mem_ball_zero_iff.2 (hy.trans hk6))
  -- The denominator is at least `ε / 10` on the ball of radius `R`.
  have hf₁ : ∀ y : StdSpace ι, ‖y‖ < R → ε / 10 ≤ ‖f₁ y‖ := by
    intro y hy
    have hy' : y ∈ ball (0 : StdSpace ι) (11 / 10) := mem_ball_zero_iff.2 (by linarith)
    have h := (convex_ball (0 : StdSpace ι) (11 / 10)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ ((hs₁ w hw).1.differentiableAt (by norm_num)))
      (fun w hw ↦ (norm_fderiv_le_jetNormAt (by norm_num : 1 ≤ 3) _ w).trans
        ((hs₁ w hw).2.1.trans (le_max_left B 1)))
      (mem_ball_self (by norm_num)) hy'
    rw [sub_zero] at h
    have hRy : B' * ‖y‖ ≤ ε / 20 := by
      calc B' * ‖y‖ ≤ B' * (ε / (20 * B')) := by gcongr; exact hy.le.trans (min_le_right _ _)
        _ = ε / 20 := by field_simp
    have h0 : ‖f₁ 0‖ = ‖(s x).1‖ := D.norm_reading_apply_zero hk x _
    have := norm_sub_norm_le (f₁ 0) (f₁ y)
    rw [norm_sub_rev] at this
    linarith
  have hh₀ : ∀ z' ∈ ball (0 : EuclideanSpace ℂ ι) R, A⁻¹ ≤ ‖h₀ z'‖ := by
    intro z' hz'
    have hz'' : ‖e z'‖ < R := by rwa [e.norm_map, ← mem_ball_zero_iff]
    simp only [h₀, Function.comp_apply]
    rw [hpeak _ (by linarith), norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine hAε.trans ((hf₁ _ hz'').trans (le_div_self (norm_nonneg _) (Real.exp_pos _) ?_))
    exact Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg (e z')])
  have hR11 : R ≤ 11 / 10 := by linarith
  obtain ⟨w, hw, hT⟩ := hloc δ hδ hδδ₁ g₀ h₀
    (fun z' hz' ↦ by
      obtain ⟨c₁, j₁, -⟩ := hq₁ z' (ball_subset_ball hR11 hz')
      obtain ⟨c₂, j₂, -⟩ := hq₂ z' (ball_subset_ball hR11 hz')
      exact ⟨c₂, c₁, j₂.trans hC₁A, j₁.trans hC₁A, hh₀ z' hz'⟩)
    (fun z' hz' j ↦ ⟨((hq₂ z' (ball_subset_ball hR11 hz')).2.2 j).trans hev₁,
      ((hq₁ z' (ball_subset_ball hR11 hz')).2.2 j).trans hev₁⟩)
  refine ⟨w, hw, fun z hz ↦ ?_⟩
  have hzn : ‖z‖ ≤ r₁ := mem_closedBall_zero_iff.1 hz
  have hzR : ‖z‖ ≤ R * min r₀ (1 / 2) := hzn.trans (min_le_right _ _)
  have hzR₀ : ‖z‖ ≤ R * r₀ := hzR.trans (by gcongr; exact min_le_left _ _)
  have hzR₂ : ‖z‖ ≤ R / 2 :=
    hzR.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le).trans_eq (by ring))
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have hzu : ‖e.symm z‖ = ‖z‖ := e.symm.norm_map z
  have hez : e.symm z ∈ ball (0 : EuclideanSpace ℂ ι) (11 / 10) := by
    rw [mem_ball_zero_iff, hzu]
    linarith
  have hz11 : z ∈ ball (0 : StdSpace ι) (11 / 10) := mem_ball_zero_iff.2 (by linarith)
  set Q := D.quadraticPeakSection k x w
  set s' : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦ ((s y).1, (s y).2 - Q y)
  have hs'2 : (fun y ↦ (s' y).2) = (fun y ↦ (s y).2) - Q :=
    funext fun y ↦ (Pi.sub_apply (fun y ↦ (s y).2) Q y).symm
  obtain ⟨hg₀C, hg₀J, -⟩ := hq₂ (e.symm z) hez
  have hKQw : jetNormAt ℝ 2 (quadraticPerturbation w) (e.symm z) ≤ KQ :=
    (hKQ w _ (by rw [mem_closedBall_zero_iff, hzu]; exact hz1)).trans
      (mul_le_of_le_one_right hKQ0 (hw.trans hδ1.le))
  obtain ⟨h₁C, h₁J, hnum⟩ := D.reading_sub_quadraticPeakSection_near hk hk6 hkρ x
    (fun y ↦ (s y).2) w (by linarith) hg₀C hg₀J hKQw (hLG z (mem_closedBall_zero_iff.2 hz1))
  rw [← hs'2] at h₁C h₁J hnum
  -- The hypotheses of the change of chart.
  have h₀C : ContDiffAt ℝ 2 (D.reading k x fun y ↦ (s' y).1) z :=
    (hs₁ z hz11).1.of_le (by norm_num)
  have hB₀ : jetNormAt ℝ 2 (D.reading k x fun y ↦ (s' y).1) z ≤ max B (4 * (C₁ + KQ) * LG) :=
    ((jetNormAt_mono _ z (by norm_num : (2 : ℕ) ≤ 3)).trans (hs₁ z hz11).2.1).trans
      (le_max_left _ _)
  have hB₁ : jetNormAt ℝ 2 (D.reading k x fun y ↦ (s' y).2) z ≤ max B (4 * (C₁ + KQ) * LG) :=
    h₁J.trans (le_max_right _ _)
  have hc₀ : ε / 10 ≤ ‖D.reading k x (fun y ↦ (s' y).1) z‖ := hf₁ z (by linarith)
  have hG : ∀ᶠ v in 𝓝 (e.symm z), (peakFunction k ∘ e) v ≠ 0 := by
    have hm : e (e.symm z) ∈ ball (0 : StdSpace ι) 1 := by
      rw [e.apply_symm_apply, mem_ball_zero_iff]
      linarith
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hm)]
      with v hv
    rw [Function.comp_apply, hpeak _ (mem_ball_zero_iff.1 hv)]
    exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hU : quotientDel (fun v ↦ D.reading k x (fun y ↦ (s' y).2) (e v) / (peakFunction k ∘ e) v)
      (fun v ↦ D.reading k x (fun y ↦ (s' y).1) (e v) / (peakFunction k ∘ e) v)
      =ᶠ[𝓝 (e.symm z)] quotientDel (fun v ↦ g₀ v - quadraticPerturbation w v) h₀ := by
    filter_upwards [hnum.eventually_nhds] with y hy
    ext i
    simp only [quotientDel_apply]
    rw [Filter.EventuallyEq.wirtingerDeriv_eq]
    filter_upwards [hy] with v hv
    rw [Function.comp_apply, hv]
    -- the denominators agree by the definitions of `s'` and `h₀`
    rfl
  have halt := hT (e.symm z) (mem_closedBall_zero_iff.2 (hzu ▸ hzR₀))
  have hQ := hkf x z hz1 s' h₀C h₁C hB₀ hB₁ hc₀ (peakFunction k ∘ e) hG θ (by
    dsimp only
    rw [hU.eq_of_nhds, hU.wirtingerDeriv_eq, quotientDel_def]
    exact halt)
  -- The additive term is at most half of `θ / Cf`.
  have hK : Cf * (k : ℝ) ^ (-1 / 2 : ℝ) ≤ θ / (2 * Cf) := by
    rw [le_div_iff₀ (by positivity)]
    calc Cf * (k : ℝ) ^ (-1 / 2 : ℝ) * (2 * Cf) = 2 * Cf ^ 2 * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
      _ ≤ θ := hev₂
  have hθC : θ / Cf - θ / (2 * Cf) = θ / (2 * Cf) := by field_simp; ring
  rw [quotientDelCutQuantity_def]
  exact le_min hδε' (le_max_of_le_right (by linarith))

end RescaledUnitaryCharts

end SymplecticGeometry

end
