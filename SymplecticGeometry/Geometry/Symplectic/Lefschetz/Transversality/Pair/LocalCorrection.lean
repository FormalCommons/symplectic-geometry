/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
public import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakSection
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Local
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.PeakQuotient

/-!
# The local correction for pairs of sections

Let `D` be rescaled unitary charts of radius `ρ₀ > 0`, and let `M` carry the metric `σ(·, J ·)`.
A pair `s = (s⁰, s¹)` of sections of `PowerBundle P k` whose two components meet, on the ball of
radius `11 / 10` of the chart centred at `x`, the hypotheses of the scalar local correction
`SymplecticGeometry.RescaledUnitaryCharts.exists_local_correction` can be corrected, component by
component, by small affine combinations of peak sections `D.affinePeakSection k x`, so that the
pair transversality quantity `SymplecticGeometry.pairTransversalityQuantity` is bounded below by
a multiple of `δ / log (1 / δ) ^ p` on the image of the closed unit ball.

## Main definitions

* `SymplecticGeometry.RescaledUnitaryCharts.affinePeakSectionPair`: the pair whose two components
  are the affine combinations of peak sections at `x` with the two rows
  `EuclideanSpace.row ℂ i w` of `w`. It is additive and homogeneous in `w`
  (`affinePeakSectionPair_add`, `affinePeakSectionPair_smul`); `fst_sub_affinePeakSectionPair`
  and `snd_sub_affinePeakSectionPair` give the components of a pair minus a correction, and
  `sum_affinePeakSectionPair` computes its sums over a finite set of centres component by
  component.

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

/-! ### The correction of both components of a pair -/

/-- The **correction of a pair by affine peak sections** at `x`: for coefficients
`w ∈ ℂ^(2 (n + 1))`, indexed by `Fin 2 × Option ι`, the pair of sections of `PowerBundle P k`
whose component `i` is `D.affinePeakSection k x wᵢ`, with `wᵢ = (w (i, j))_j` the row
`EuclideanSpace.row ℂ i w`. -/
noncomputable def affinePeakSectionPair (k : ℕ) (x : M)
    (w : EuclideanSpace ℂ (Fin 2 × Option ι)) : Π y, PowerBundle P k y × PowerBundle P k y :=
  fun y ↦ (D.affinePeakSection k x (EuclideanSpace.row ℂ 0 w) y,
    D.affinePeakSection k x (EuclideanSpace.row ℂ 1 w) y)

theorem affinePeakSectionPair_def (k : ℕ) (x : M) (w : EuclideanSpace ℂ (Fin 2 × Option ι)) :
    D.affinePeakSectionPair k x w = fun y ↦
      (D.affinePeakSection k x (EuclideanSpace.row ℂ 0 w) y,
        D.affinePeakSection k x (EuclideanSpace.row ℂ 1 w) y) :=
  (rfl)

@[simp]
theorem affinePeakSectionPair_apply (k : ℕ) (x : M) (w : EuclideanSpace ℂ (Fin 2 × Option ι))
    (y : M) :
    D.affinePeakSectionPair k x w y =
      (D.affinePeakSection k x (EuclideanSpace.row ℂ 0 w) y,
        D.affinePeakSection k x (EuclideanSpace.row ℂ 1 w) y) := by
  rw [affinePeakSectionPair_def]

/-- The correction of a pair with zero coefficients is the zero pair. -/
@[simp]
theorem affinePeakSectionPair_zero (k : ℕ) (x : M) :
    D.affinePeakSectionPair k x (0 : EuclideanSpace ℂ (Fin 2 × Option ι)) = 0 := by
  funext y
  ext <;> simp

/-- The correction of a pair is additive in its coefficients. -/
theorem affinePeakSectionPair_add (k : ℕ) (x : M) (w w' : EuclideanSpace ℂ (Fin 2 × Option ι)) :
    D.affinePeakSectionPair k x (w + w') =
      D.affinePeakSectionPair k x w + D.affinePeakSectionPair k x w' := by
  funext y
  ext <;> simp [affinePeakSection_add]

/-- The correction of a pair is homogeneous in its coefficients. -/
theorem affinePeakSectionPair_smul (k : ℕ) (x : M) (c : ℂ)
    (w : EuclideanSpace ℂ (Fin 2 × Option ι)) :
    D.affinePeakSectionPair k x (c • w) = c • D.affinePeakSectionPair k x w := by
  funext y
  ext <;> simp [affinePeakSection_smul]

/-- The first component of a pair minus a correction is the first component minus the
correction of the first component. -/
theorem fst_sub_affinePeakSectionPair (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (w : EuclideanSpace ℂ (Fin 2 × Option ι)) :
    (fun y ↦ ((s - D.affinePeakSectionPair k x w) y).1) =
      (fun y ↦ (s y).1) - D.affinePeakSection k x (EuclideanSpace.row ℂ 0 w) := by
  funext y
  simp

/-- The second component of a pair minus a correction is the second component minus the
correction of the second component. -/
theorem snd_sub_affinePeakSectionPair (k : ℕ) (x : M)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (w : EuclideanSpace ℂ (Fin 2 × Option ι)) :
    (fun y ↦ ((s - D.affinePeakSectionPair k x w) y).2) =
      (fun y ↦ (s y).2) - D.affinePeakSection k x (EuclideanSpace.row ℂ 1 w) := by
  funext y
  simp

/-- A sum of corrections of pairs is the pair of the sums of the corrections of each
component. -/
theorem sum_affinePeakSectionPair (k : ℕ) (U : Finset M)
    (w : M → EuclideanSpace ℂ (Fin 2 × Option ι)) :
    ∑ x ∈ U, D.affinePeakSectionPair k x (w x) = fun y ↦
      (∑ x ∈ U, D.affinePeakSection k x (EuclideanSpace.row ℂ 0 (w x)) y,
        ∑ x ∈ U, D.affinePeakSection k x (EuclideanSpace.row ℂ 1 (w x)) y) := by
  funext y
  ext <;> simp [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]

/-- The first component of a sum of corrections of pairs is the sum of the corrections of the
first components. -/
theorem fst_sum_affinePeakSectionPair (k : ℕ) (U : Finset M)
    (w : M → EuclideanSpace ℂ (Fin 2 × Option ι)) :
    (fun y ↦ ((∑ x ∈ U, D.affinePeakSectionPair k x (w x)) y).1) =
      ∑ x ∈ U, D.affinePeakSection k x (EuclideanSpace.row ℂ 0 (w x)) := by
  funext y
  simp [Finset.sum_apply, Prod.fst_sum]

/-- The second component of a sum of corrections of pairs is the sum of the corrections of the
second components. -/
theorem snd_sum_affinePeakSectionPair (k : ℕ) (U : Finset M)
    (w : M → EuclideanSpace ℂ (Fin 2 × Option ι)) :
    (fun y ↦ ((∑ x ∈ U, D.affinePeakSectionPair k x (w x)) y).2) =
      ∑ x ∈ U, D.affinePeakSection k x (EuclideanSpace.row ℂ 1 (w x)) := by
  funext y
  simp [Finset.sum_apply, Prod.snd_sum]

/-- **The local correction for pairs.** Let the metric of `M` be `g(u, w) = σ(u, J w)`, let `α`
be a connection form and `ρ₀ > 0`. For every bound `B` there are an exponent `p > 0` and
`δ₀ > 0` such that, for `0 < δ < δ₀` and `ε = δ / log (1 / δ) ^ p`, the following holds for all
large `k`, every centre `x` and every pair `s` of sections of `PowerBundle P k` whose two
components have readings in the chart at `x` that are, at each point of the ball of radius
`11 / 10`, `C²` with `2`-jet norm at most `B`, and whose `∂̄` readings have `1`-jet norm at most
`B * k ^ (-1 / 2)` there. Some `w ∈ ℂ^(2 (n + 1))` with `‖w‖ ≤ δ` makes the pair
`t = s - D.affinePeakSectionPair k x w`, whose component `i` is
`sⁱ - D.affinePeakSection k x wᵢ` for `wᵢ = (w (i, j))_j`, satisfy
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
              pairTransversalityQuantity J α k (s - D.affinePeakSectionPair k x w)
                ((D.chart k x).symm z) := by
  obtain ⟨A, C, hC⟩ := D.exists_forall_norm_reading_div_peakFunction_le hρ₀ B
  obtain ⟨p, hp, δ₀, hδ₀, H⟩ :=
    exists_norm_le_forall_le_norm_or_le_norm_sum_smul_flatDel_of_flatDbar_le (ι := ι) (2 * A)
  refine ⟨p, hp, min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), fun δ hδ hδδ₀ ↦ ?_⟩
  have hδ1 : δ < 1 / 2 := hδδ₀.trans_le (min_le_right _ _)
  set ε := δ / Real.log (1 / δ) ^ p
  have hk := eventually_mul_rpow_neg_half_le_div_log_pow C hρ₀ k₀ p hδ
    (hδ1.trans (by norm_num))
  filter_upwards [hC, hk, D.eventually_div_eight_le_pairTransversalityQuantity_of_mul_gaussian hg
    hα hρ₀ ε (2 * A + 1 + 2 * Fintype.card ι)]
    with k hCk' ⟨hck, hk, hk6, hkρ⟩ hDk x s hs₁ hs₂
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
    refine ⟨(PiLp.norm_le_card_mul_of_norm_apply_le (B := A)
        (Fin.forall_fin_two.2 ⟨by simpa [hf, q₁] using hA₁,
          by simpa [hf, q₂] using hA₂⟩)).trans_eq (by simp),
        EuclideanSpace.norm_fderiv_le_sum_norm_fderiv_apply.trans ?_⟩
    rw [Fin.sum_univ_two, hf₀, hf₁]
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
  have hv (i : Fin 2) : ‖EuclideanSpace.row ℂ i w‖ ≤ 1 :=
    (EuclideanSpace.norm_row_apply_le ℂ i w).trans (hw.trans (by linarith))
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
    (EuclideanSpace.row ℂ 0 w) (hz1.trans_lt hkρ) (hz1.trans_lt hk6)
  have he₂ := D.reading_sub_affinePeakSection_eventuallyEq hk x (fun y ↦ (s y).2)
    (EuclideanSpace.row ℂ 1 w) (hz1.trans_lt hkρ) (hz1.trans_lt hk6)
  -- The components of the corrected pair, and its corrected quotient.
  have hc₁ := D.fst_sub_affinePeakSectionPair k x s w
  have hc₂ := D.snd_sub_affinePeakSectionPair k x s w
  set qw : StdSpace ι → EuclideanSpace ℂ (Fin 2) := fun y ↦ f y - WithLp.toLp 2 (fun i ↦
    w (i, none) + ∑ j, w (i, some j) * (complexToRealEuclidean ι).symm y j) with hqw
  have hqw_apply (i : Fin 2) : (fun u ↦ qw u i) = fun u ↦ f u i - w (i, none) -
      ∑ j, w (i, some j) * (complexToRealEuclidean ι).symm u j := by
    funext u; simp [hqw, sub_sub]
  have hqw₀ (u : StdSpace ι) : qw u 0 = q₁ u - (EuclideanSpace.row ℂ 0 w) none -
      ∑ j, (EuclideanSpace.row ℂ 0 w) (some j) * (complexToRealEuclidean ι).symm u j := by
    simp [hqw, hf, sub_sub]
  have hqw₁ (u : StdSpace ι) : qw u 1 = q₂ u - (EuclideanSpace.row ℂ 1 w) none -
      ∑ j, (EuclideanSpace.row ℂ 1 w) (some j) * (complexToRealEuclidean ι).symm u j := by
    simp [hqw, hf, sub_sub]
  refine hDk x (s - D.affinePeakSectionPair k x w) qw z hz1 ?_ ?_ ?_ (hc₁ ▸ hB₁) (hc₂ ▸ hB₂) ?_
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
