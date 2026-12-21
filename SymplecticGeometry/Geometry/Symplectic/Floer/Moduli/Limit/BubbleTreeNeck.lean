/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.Algebra.Order.Field

/-!
# Energy of the necks between a bubble level and a child level

Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level of a bubble tree (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleLevel`), `z ∈ Z` one of its bubbling points, and `s''ₙ → z`
centres of a child level at `z`. Write `κₙ = εₙ ε'ₙ` for the composed scales of the level, and
`σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ` for the composed centres of the child. This file bounds the energy of
the maps `uₙ` over two annuli of `ℂ` about `σₙ`, read through `Complex.equivRealProdCLM`, in the
form of the hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested` (in the
namespace `TauCeti.SmoothTwoForm`).

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto`: for every `η > 0` and small
  `r > 0`, the outer collars `r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2` eventually carry less than `η`;
* `IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel`: if the mass `m' z` exceeds
  the energy `a''` of the unit disc of the child level by at most `η < δ`, then for small `ρ > 0`
  the annulus `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually carries less than `δ`.

They use `MeasureTheory.setIntegral_le_sub_of_subset_sdiff`: for a nonnegative integrable
function, the integral over a subset of a difference `B \ B'` of nested sets is at most the
difference of the integrals over `B` and `B'`.

## Proof

Both bounds come from the concentration of the mass `m' z` at `z`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_setIntegral_ball_sdiff`), on balls of `ℝ × ℝ` about
the centres `cₙ = sₙ + εₙ s'ₙ + κₙ z`, and from the area of the map `v` of the level over small
punctured balls about `z`, which tends to `0` since that area density is integrable
(`TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`). Since
`|σₙ - cₙ| = κₙ |s''ₙ - z|` is small compared with `κₙ`, the outer collar lies in
`ball cₙ (2 r κₙ) \ ball cₙ (r κₙ / 8)`, and the annulus about the child lies in
`ball cₙ (3 ρ κₙ)` minus the unit disc `ball σₙ (κₙ ε''ₙ)` of the child.

The balls of `ℝ × ℝ` are those of its sup norm, while the annuli are taken for the norm of `ℂ`,
which lies between the sup norm and twice it (Tau Ceti's
`TauCeti.norm_le_norm_equivRealProdCLM_symm` and `TauCeti.norm_equivRealProdCLM_symm_le_two_mul`).
This is why the inner radius of the second annulus is `2 κₙ ε''ₙ`: an annulus of `ℂ` with inner
radius `κₙ ε''ₙ` meets the corners of the square `ball σₙ (κₙ ε''ₙ)`, which carries the energy
`a''`. Tau Ceti's neck theorems then apply with the child scale `8 κₙ ε''ₙ`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace MeasureTheory

/-- For a real function that is integrable and almost everywhere nonnegative on a set `B`, its
integral over a subset `s` of `B \ B'`, for a measurable `B' ⊆ B`, is at most its integral over
`B` minus that over `B'`. -/
theorem setIntegral_le_sub_of_subset_sdiff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {s B B' : Set α} (hf : IntegrableOn f B μ) (hf0 : 0 ≤ᵐ[μ.restrict B] f)
    (hB' : MeasurableSet B') (hB'B : B' ⊆ B) (hs : s ⊆ B \ B') :
    ∫ x in s, f x ∂μ ≤ (∫ x in B, f x ∂μ) - ∫ x in B', f x ∂μ := by
  rw [← setIntegral_sdiff hB' hf hB'B]
  exact setIntegral_mono_set (hf.mono_set sdiff_subset)
    (ae_restrict_of_ae_restrict_of_subset sdiff_subset hf0) (Eventually.of_forall hs)

end MeasureTheory

open Complex (equivRealProdCLM setIntegral_preimage_equivRealProdCLM_symm)

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

/-- **The outer collars of a child level.** Let `z ∈ Z` be a bubbling point of a level, with
eventually positive composed scales `κₙ = εₙ ε'ₙ`, and let `s''ₙ → z`, such as the centres of a
child level at `z`. Suppose that, on small balls about the composed centres
`cₙ = sₙ + εₙ s'ₙ + κₙ z` of `z`, the energy densities of the `uₙ` are eventually integrable and
almost everywhere nonnegative. Then for every `η > 0`, for small `r > 0`, the energy of `uₙ` over
the annulus `r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2` of `ℂ` about `σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ` is
eventually less than `η`. -/
theorem IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {z : ℝ × ℝ} (hz : z ∈ Z)
    (hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n) {s'' : ℕ → ℝ × ℝ} (hs'' : Tendsto s'' atTop (𝓝 z))
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
        (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n)) :
    ∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          r * (ε n * ε' n) / 2 ≤
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (r * (ε n * ε' n)) / 2},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η := by
  intro η hη
  -- The area of `v` over small punctured balls about `z` is small, and the energies of the
  -- `uₙ` over the balls of radii `2 r κₙ` and `r κₙ / 8` about `cₙ` converge.
  have hL := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero one_pos h.integrable.integrableOn
    (z := z)
  have h2 := tendsto_const_mul_nhdsGT_zero (two_pos : (0 : ℝ) < 2)
  have h8 := tendsto_const_mul_nhdsGT_zero (by norm_num : (0 : ℝ) < 8⁻¹)
  have hm := h.tendsto_setIntegral_ball_sdiff hz
  filter_upwards [self_mem_nhdsWithin, h2.eventually hm, h8.eventually hm, h2.eventually hloc,
    (hL.comp h2).eventually (Iio_mem_nhds (half_pos hη)),
    (hL.comp h8).eventually (Ioi_mem_nhds (neg_lt_zero.2 (half_pos hη)))]
    with r (hr : 0 < r) hm2 hm8 hloc2 (hL2 : _ < η / 2) (hL8 : -(η / 2) < _)
  simp only [comp_apply] at hL2 hL8
  have hlt : (m' z + ∫ y in ball z (2 * r) \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) -
      (m' z + ∫ y in ball z (8⁻¹ * r) \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) < η := by
    linarith
  filter_upwards [hκ, hs'' (ball_mem_nhds z (by positivity : 0 < r / 8)), hloc2,
    (hm2.sub hm8).eventually (gt_mem_nhds hlt)] with n hκn (hsn : dist _ _ < _) ⟨hint, hnn⟩ hEn
  -- The annulus about `σₙ` lies in `ball cₙ (2 r κₙ) \ ball cₙ (r κₙ / 8)`, since
  -- `|σₙ - cₙ| = κₙ |s''ₙ - z| < r κₙ / 8`.
  have hσc : ‖s n + ε n • s' n + (ε n * ε' n) • s'' n - (s n + ε n • s' n + (ε n * ε' n) • z)‖ <
      ε n * ε' n * (r / 8) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hκn.le]
    exact mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) hκn
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  refine (setIntegral_le_sub_of_subset_sdiff hint hnn measurableSet_ball
    (ball_subset_ball (mul_le_mul_of_nonneg_left (by linarith) hκn.le)) ?_).trans_lt hEn
  rintro y ⟨hw₁, hw₂⟩
  rw [← map_sub] at hw₁ hw₂
  have hy₁ := (norm_le_norm_equivRealProdCLM_symm _).trans hw₂
  have hy₂ := hw₁.trans (norm_equivRealProdCLM_symm_le_two_mul _)
  have h₁ := norm_sub_le_norm_sub_add_norm_sub y
    (s n + ε n • s' n + (ε n * ε' n) • s'' n) (s n + ε n • s' n + (ε n * ε' n) • z)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub y
    (s n + ε n • s' n + (ε n * ε' n) • z) (s n + ε n • s' n + (ε n * ε' n) • s'' n)
  rw [norm_sub_rev (s n + ε n • s' n + (ε n * ε' n) • z)] at h₂
  simp only [Set.mem_sdiff, mem_ball, dist_eq_norm, not_lt]
  constructor <;> nlinarith

/-- **The annulus about a child level.** Let `z ∈ Z` be a bubbling point of a level, with
eventually positive composed scales `κₙ = εₙ ε'ₙ`, carrying a child level at `z` with scales
`ε''ₙ`, centres `s''ₙ` and unit-disc energy `a''`. Suppose that, on small balls about the composed
centres `cₙ = sₙ + εₙ s'ₙ + κₙ z` of `z`, the energy densities of the `uₙ` are eventually
integrable and almost everywhere nonnegative. If `m' z ≤ a'' + η` and `η < δ`, then for small
`ρ > 0` the energy of `uₙ` over the annulus `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` of `ℂ` about
`σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ` is eventually less than `δ`.

The inner radius is twice the radius `κₙ ε''ₙ` of the unit disc of the child, a square of
`ℝ × ℝ` for its sup norm, so that the annulus of `ℂ` avoids that square. -/
theorem IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {z : ℝ × ℝ} (hz : z ∈ Z)
    (hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n) {ε'' : ℕ → ℝ} {s'' : ℕ → ℝ × ℝ}
    {Z'' : Finset (ℝ × ℝ)} {v'' : ℝ × ℝ → M} {q'' : M} {m'' : ℝ × ℝ → ℝ} {a'' : ℝ}
    (hc : IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
      Z'' v'' q'' m'' a'')
    {η δ : ℝ} (hmη : m' z ≤ a'' + η) (hηδ : η < δ)
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
        (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n)) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          2 * (ε n * ε' n * ε'' n) ≤
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < δ := by
  -- The energies of the `uₙ` over the balls of radius `3 ρ κₙ` about `cₙ` converge to
  -- `m' z` plus an area of `v` that is small for small `ρ`.
  have hL := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero one_pos h.integrable.integrableOn
    (z := z)
  have h3 := tendsto_const_mul_nhdsGT_zero (three_pos : (0 : ℝ) < 3)
  filter_upwards [self_mem_nhdsWithin, h3.eventually (h.tendsto_setIntegral_ball_sdiff hz),
    h3.eventually hloc, (hL.comp h3).eventually (Iio_mem_nhds (sub_pos.2 hηδ))]
    with ρ (hρ : 0 < ρ) hm3 hloc3 (hL3 : _ < δ - η)
  simp only [comp_apply] at hL3
  have hlt : m' z + ∫ y in ball z (3 * ρ) \ {z},
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y < a'' + δ := by
    linarith
  filter_upwards [hκ, hc.tendsto_center (ball_mem_nhds z hρ),
    (tendsto_nhds_of_tendsto_nhdsWithin hc.tendsto_scale).eventually (gt_mem_nhds hρ),
    hc.eventually_setIntegral_ball_eq, hloc3, hm3.eventually (gt_mem_nhds hlt)]
    with n hκn (hsn : dist _ _ < _) (hεn : ε'' n < ρ) han ⟨hint, hnn⟩ hEn
  -- The annulus about `σₙ` lies in `ball cₙ (3 ρ κₙ)` minus the unit disc `ball σₙ (κₙ ε''ₙ)` of
  -- the child, which carries the energy `a''`, since `|σₙ - cₙ| = κₙ |s''ₙ - z| < ρ κₙ`.
  have hσc : ‖s n + ε n • s' n + (ε n * ε' n) • s'' n - (s n + ε n • s' n + (ε n * ε' n) • z)‖ <
      ε n * ε' n * ρ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hκn.le]
    exact mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) hκn
  have hεκ : ε n * ε' n * ε'' n < ε n * ε' n * ρ := mul_lt_mul_of_pos_left hεn hκn
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  refine (setIntegral_le_sub_of_subset_sdiff hint hnn measurableSet_ball
    (B' := ball (s n + ε n • s' n + (ε n * ε' n) • s'' n) (ε n * ε' n * ε'' n))
    (fun y hy ↦ ?_) ?_).trans_lt (by rw [han]; linarith)
  · have h₁ := norm_sub_le_norm_sub_add_norm_sub y
      (s n + ε n • s' n + (ε n * ε' n) • s'' n) (s n + ε n • s' n + (ε n * ε' n) • z)
    simp only [mem_ball, dist_eq_norm] at hy ⊢
    nlinarith
  · rintro y ⟨hw₁, hw₂⟩
    rw [← map_sub] at hw₁ hw₂
    have hy₁ := (norm_le_norm_equivRealProdCLM_symm _).trans hw₂
    have hy₂ := hw₁.trans (norm_equivRealProdCLM_symm_le_two_mul _)
    have h₁ := norm_sub_le_norm_sub_add_norm_sub y
      (s n + ε n • s' n + (ε n * ε' n) • s'' n) (s n + ε n • s' n + (ε n * ε' n) • z)
    simp only [Set.mem_sdiff, mem_ball, dist_eq_norm, not_lt]
    constructor <;> nlinarith

end TauCeti.SmoothTwoForm

end
