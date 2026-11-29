/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakSection
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Local
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.PeakQuotient
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The local correction for pairs of sections

Let `D` be rescaled unitary charts of radius `ρ₀ > 0`, and let `M` carry the metric `σ(·, J ·)`.
A pair `s = (s⁰, s¹)` of sections of `PowerBundle P k` whose two components meet, on the ball of
radius `11 / 10` of the chart centred at `x`, the hypotheses of the scalar local correction
`SymplecticGeometry.RescaledUnitaryCharts.exists_local_correction` can be corrected, component by
component, by small affine combinations of peak sections `D.affinePeakSection k x`, so that the
pair transversality quantity `SymplecticGeometry.pairTransversalityQuantity` is bounded below by
a multiple of `δ / log (1 / δ) ^ p` on the image of the closed unit ball.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_local_correction_pair`: the rank-two form of
  `SymplecticGeometry.RescaledUnitaryCharts.exists_local_correction`, with the coefficients of
  both components in one vector `w : EuclideanSpace ℂ (Fin 2 × Option ι)` of norm at most `δ`,
  and the lower bound `ε / 8` for `ε = δ / log (1 / δ) ^ p`.

The proof follows that of the scalar statement, with the same steps. Each component reading is
divided by the cut-off Gaussian (`exists_forall_norm_reading_div_peakFunction_le`); the two
quotients form a map to `ℂ²`, bounded in `C¹` by twice the scalar bound, to which the estimate
for maps to `ℂ²`,
`SymplecticGeometry.exists_norm_le_forall_le_norm_or_le_norm_sum_smul_flatDel_of_flatDbar_le`,
gives `w`. Near the closed unit ball, the reading of each corrected component is the corrected
quotient times the Gaussian (`reading_sub_affinePeakSection_eventuallyEq`), whose connection
reading is bounded by
`differentiableAt_and_norm_connectionReading_sub_affinePeakSection_le`, and
`eventually_div_eight_le_pairTransversalityQuantity_of_mul_gaussian` carries the lower bound back
to the pair.

## References

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  proof of Proposition 2, for the scalar argument followed here
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Metric TauCeti Bundle
open scoped Topology Manifold ContDiff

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

/-- **The local correction for pairs.** Let the metric of `M` be `g(u, w) = σ(u, J w)`, let `α`
be a connection form and `ρ₀ > 0`. For every bound `B` there are an exponent `p > 0` and
`δ₀ > 0` such that, for `0 < δ < δ₀` and `ε = δ / log (1 / δ) ^ p`, the following holds for all
large `k`, every centre `x` and every pair `s` of sections of `PowerBundle P k` whose two
components have readings in the chart at `x` that are, at each point of the ball of radius
`11 / 10`, `C²` with `2`-jet norm at most `B`, and whose `∂̄` readings have `1`-jet norm at most
`B * k ^ (-1 / 2)` there. Some `w ∈ ℂ^(2 (n + 1))` with `‖w‖ ≤ δ` makes the pair `t` whose
component `i` is `sⁱ - D.affinePeakSection k x wᵢ`, for `wᵢ = (w (i, j))_j`, satisfy
`ε / 8 ≤ pairTransversalityQuantity J α k t y` at `y = (D.chart k x).symm z` for every `z` of
the closed unit ball. -/
theorem exists_local_correction_pair [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [∀ y, Nonempty (P y)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (B : ℝ) :
    ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y),
        (∀ z ∈ ball (0 : StdSpace ι) (11 / 10),
          ContDiffAt ℝ 2 (D.reading k x fun y ↦ (s y).1) z ∧
          jetNormAt ℝ 2 (D.reading k x fun y ↦ (s y).1) z ≤ B ∧
          jetNormAt ℝ 1 (D.dbarReading k x fun y ↦ (s y).1) z ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        (∀ z ∈ ball (0 : StdSpace ι) (11 / 10),
          ContDiffAt ℝ 2 (D.reading k x fun y ↦ (s y).2) z ∧
          jetNormAt ℝ 2 (D.reading k x fun y ↦ (s y).2) z ≤ B ∧
          jetNormAt ℝ 1 (D.dbarReading k x fun y ↦ (s y).2) z ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        ∃ w : EuclideanSpace ℂ (Fin 2 × Option ι), ‖w‖ ≤ δ ∧
          ∀ z ∈ closedBall (0 : StdSpace ι) 1,
            δ / Real.log (1 / δ) ^ p / 8 ≤
              pairTransversalityQuantity J α k (s - fun y ↦
                (D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w (0, j)) y,
                  D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w (1, j)) y))
                ((D.chart k x).symm z) := by
  obtain ⟨A, hA, C, hC⟩ := D.exists_forall_norm_reading_div_peakFunction_le hρ₀ B
  obtain ⟨p, hp, δ₀, hδ₀, H⟩ :=
    exists_norm_le_forall_le_norm_or_le_norm_sum_smul_flatDel_of_flatDbar_le (ι := ι)
      (by linarith : 1 ≤ 2 * A)
  refine ⟨p, hp, min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), fun δ hδ hδδ₀ ↦ ?_⟩
  have hδ1 : δ < 1 / 2 := hδδ₀.trans_le (min_le_right _ _)
  set ε := δ / Real.log (1 / δ) ^ p
  have hε : 0 < ε := by
    refine div_pos hδ (pow_pos (Real.log_pos ?_) _)
    rw [one_div]
    exact (one_lt_inv₀ hδ).2 (by linarith)
  have hCk : ∀ᶠ k : ℕ in Filter.atTop, C * (k : ℝ) ^ (-1 / 2 : ℝ) ≤ ε :=
    (Real.eventually_mul_rpow_neg_half_lt C hε).mono fun _ h ↦ h.le
  have h6 : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) < (k : ℝ) ^ (1 / 6 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  have hρ : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) < ρ₀ * √k :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hρ₀).eventually_gt_atTop 1
  filter_upwards [hC, hCk, D.eventually_div_eight_le_pairTransversalityQuantity_of_mul_gaussian hg
    hα hρ₀ ε (2 * A + 1 + 2 * Fintype.card ι), Filter.eventually_ge_atTop k₀, h6, hρ]
    with k hCk' hck hDk hk hk6 hkρ x s hs₁ hs₂
  have hq₁ := hCk' x _ hs₁
  have hq₂ := hCk' x _ hs₂
  set q₁ := fun y ↦ D.reading k x (fun y ↦ (s y).1) y / peakFunction k y with hq₁_def
  set q₂ := fun y ↦ D.reading k x (fun y ↦ (s y).2) y / peakFunction k y with hq₂_def
  -- The two quotients by the cut-off Gaussian, as one map to `ℂ²`.
  set f : StdSpace ι → EuclideanSpace ℂ (Fin 2) := fun y ↦ WithLp.toLp 2 ![q₁ y, q₂ y] with hf
  have hf₀ : (fun u ↦ f u 0) = q₁ := by funext u; simp [hf]
  have hf₁ : (fun u ↦ f u 1) = q₂ := by funext u; simp [hf]
  have hfC : ∀ z ∈ ball (0 : StdSpace ι) (11 / 10), ContDiffAt ℝ 2 f z := fun z hz ↦
    (contDiffAt_piLp 2).2 (Fin.forall_fin_two.2 ⟨hf₀ ▸ (hq₁ z hz).1, hf₁ ▸ (hq₂ z hz).1⟩)
  have hfA : ∀ z ∈ ball (0 : StdSpace ι) (11 / 10), ‖f z‖ ≤ 2 * A ∧ ‖fderiv ℝ f z‖ ≤ 2 * A := by
    intro z hz
    obtain ⟨-, hA₁, hd₁, -⟩ := hq₁ z hz
    obtain ⟨-, hA₂, hd₂, -⟩ := hq₂ z hz
    have hfd : DifferentiableAt ℝ f z := (hfC z hz).differentiableAt two_ne_zero
    refine ⟨(PiLp.norm_le_sum_norm _).trans ?_, ContinuousLinearMap.opNorm_le_bound _
      (by linarith) fun v ↦ (PiLp.norm_le_sum_norm _).trans ?_⟩
    · simp only [Fin.sum_univ_two, hf, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    · rw [Fin.sum_univ_two, ← hfd.fderiv_piLp_apply, ← hfd.fderiv_piLp_apply, hf₀, hf₁]
      have h₁ := (fderiv ℝ q₁ z).le_of_opNorm_le hd₁ v
      have h₂ := (fderiv ℝ q₂ z).le_of_opNorm_le hd₂ v
      linarith
  have hfD : ∀ z ∈ ball (0 : StdSpace ι) (11 / 10), ∀ i : Fin 2,
      ‖flatDbar (fun u ↦ f u i) z‖ ≤ ε ∧
        ∀ b, ‖fderiv ℝ (fun y ↦ flatDbar (fun u ↦ f u i) y b) z‖ ≤ ε * ‖b‖ := by
    intro z hz
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨-, -, -, h₁, h₂⟩ := hq₁ z hz
      rw [hf₀]
      exact ⟨h₁.trans hck, fun b ↦ (h₂ b).trans (mul_le_mul_of_nonneg_right hck (norm_nonneg b))⟩
    · obtain ⟨-, -, -, h₁, h₂⟩ := hq₂ z hz
      rw [hf₁]
      exact ⟨h₁.trans hck, fun b ↦ (h₂ b).trans (mul_le_mul_of_nonneg_right hck (norm_nonneg b))⟩
  -- The local estimate for maps to `ℂ²` gives the coefficients.
  obtain ⟨w, hw, hwz⟩ := H δ hδ (hδδ₀.trans_le (min_le_left _ _)) f hfC hfA hfD
  have hv (i : Fin 2) :
      ‖(WithLp.toLp 2 fun j ↦ w (i, j) : EuclideanSpace ℂ (Option ι))‖ ≤ 1 := by
    refine le_trans ?_ (hw.trans (by linarith))
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (f := fun i ↦ ∑ j, ‖w (i, j)‖ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  refine ⟨w, hw, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hzb : z ∈ ball (0 : StdSpace ι) (11 / 10) := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨hqC₁, hqA₁, hdqA₁, -, -⟩ := hq₁ z hzb
  obtain ⟨hqC₂, hqA₂, hdqA₂, -, -⟩ := hq₂ z hzb
  obtain ⟨hd₁, hB₁⟩ := D.differentiableAt_and_norm_connectionReading_sub_affinePeakSection_le hk
    x (fun y ↦ (s y).1) (hv 0) hz1 (hz1.trans_lt hkρ) (hz1.trans_lt hk6)
    (hqC₁.differentiableAt two_ne_zero) hqA₁ hdqA₁
  obtain ⟨hd₂, hB₂⟩ := D.differentiableAt_and_norm_connectionReading_sub_affinePeakSection_le hk
    x (fun y ↦ (s y).2) (hv 1) hz1 (hz1.trans_lt hkρ) (hz1.trans_lt hk6)
    (hqC₂.differentiableAt two_ne_zero) hqA₂ hdqA₂
  have he₁ := D.reading_sub_affinePeakSection_eventuallyEq hk x (fun y ↦ (s y).1)
    (WithLp.toLp 2 fun j ↦ w (0, j)) (hz1.trans_lt hkρ) (hz1.trans_lt hk6)
  have he₂ := D.reading_sub_affinePeakSection_eventuallyEq hk x (fun y ↦ (s y).2)
    (WithLp.toLp 2 fun j ↦ w (1, j)) (hz1.trans_lt hkρ) (hz1.trans_lt hk6)
  -- The components of the corrected pair, and its corrected quotient.
  set c : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦
    (D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w (0, j)) y,
      D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w (1, j)) y) with hc
  have hc₁ : (fun y ↦ ((s - c) y).1) =
      (fun y ↦ (s y).1) - D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w (0, j)) := by
    funext y; simp [hc]
  have hc₂ : (fun y ↦ ((s - c) y).2) =
      (fun y ↦ (s y).2) - D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w (1, j)) := by
    funext y; simp [hc]
  set qw : StdSpace ι → EuclideanSpace ℂ (Fin 2) := fun y ↦ f y - WithLp.toLp 2 (fun i ↦
    w (i, none) + ∑ j, w (i, some j) * (complexToRealEuclidean ι).symm y j) with hqw
  have hqw_apply (i : Fin 2) : (fun u ↦ qw u i) = fun u ↦ f u i - w (i, none) -
      ∑ j, w (i, some j) * (complexToRealEuclidean ι).symm u j := by
    funext u; simp [hqw, sub_sub]
  have hqw₀ (u : StdSpace ι) : qw u 0 = q₁ u - (WithLp.toLp 2 fun j ↦ w (0, j)) none -
      ∑ j, (WithLp.toLp 2 fun j ↦ w (0, j)) (some j) * (complexToRealEuclidean ι).symm u j := by
    simp [hqw, hf, sub_sub]
  have hqw₁ (u : StdSpace ι) : qw u 1 = q₂ u - (WithLp.toLp 2 fun j ↦ w (1, j)) none -
      ∑ j, (WithLp.toLp 2 fun j ↦ w (1, j)) (some j) * (complexToRealEuclidean ι).symm u j := by
    simp [hqw, hf, sub_sub]
  refine hDk x (s - c) qw z hz1 ?_ ?_ ?_ (hc₁ ▸ hB₁) (hc₂ ▸ hB₂) ?_
  · rw [hc₁]
    exact he₁.trans (Filter.Eventually.of_forall fun y ↦ by simp only [hqw₀, hq₁_def])
  · rw [hc₂]
    exact he₂.trans (Filter.Eventually.of_forall fun y ↦ by simp only [hqw₁, hq₂_def])
  · exact (differentiableAt_piLp 2).2 (Fin.forall_fin_two.2
      ⟨hd₁.congr_of_eventuallyEq (Filter.Eventually.of_forall hqw₀),
        hd₂.congr_of_eventuallyEq (Filter.Eventually.of_forall hqw₁)⟩)
  · simpa only [hqw_apply] using hwz z hz

end RescaledUnitaryCharts

end SymplecticGeometry

end
