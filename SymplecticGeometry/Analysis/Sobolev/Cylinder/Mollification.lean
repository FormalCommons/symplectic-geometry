/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# Mollifying maps of period one in `t` on the strip

Sections over the cylinder `ℝ × S¹` are maps `f : ℝ × ℝ → W` of period one in the second variable
`t`, and their `Lᵖ` norm is taken on the strip `ℝ × [0, 1]`
(`TauCeti.StripSobolev.stripMeasure`). Such a map need not decay as `|s| → ∞`, so it is in general
not in `Lᵖ` of the plane, and the approximate identity in `Lᵖ` of the plane does not apply to it
directly. This file shows that its mollifications still converge to it in `Lᵖ` of the strip,
without any cutoff in `s`.

## Main results

* `TauCeti.CylinderSobolev.eLpNorm_restrict_thickening_le_three_mul_of_periodic`: the `Lᵖ` norm
  of a map of period one in `t` on the band `ℝ × (-1, 2)`, the `1`-thickening of the strip, is at
  most three times its `Lᵖ` norm on the strip, for `1 ≤ p < ∞`.
* `TauCeti.CylinderSobolev.memLp_normed_convolution_of_periodic`: the mollification of such a map
  in `Lᵖ` of the strip by a normalized bump of outer radius at most one is in `Lᵖ` of the strip.
* `TauCeti.CylinderSobolev.tendsto_eLpNorm_normed_convolution_sub_of_periodic`: mollifications by
  normalized bumps whose outer radii tend to zero converge to the map in `Lᵖ` of the strip.

## Proof

The band lies in the three strips `ℝ × [τ, τ + 1]` for `τ = -1, 0, 1`, over each of which a
function of period one in `t` has the same integral as over `ℝ × [0, 1]`
(`TauCeti.setLIntegral_univ_prod_Icc_add_eq_of_periodic`). This is the argument of Tau Ceti's
`TauCeti.CylinderSobolev.setLIntegral_ball_le_two_mul_of_periodic` and
`TauCeti.CylinderSobolev.eLpNorm_restrict_ball_le_two_mul_of_periodic`, with the band in place of a
unit ball. So the map is in `Lᵖ` of the band, and Tau Ceti's
`TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict` and
`TauCeti.eLpNorm_normed_convolution_restrict_le`, which need the map in `Lᵖ` only on a fixed
thickening of the strip, give the convergence and the bound.
-/

public section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open TauCeti.StripSobolev (stripMeasure)
open scoped Convolution ENNReal NNReal Topology

namespace TauCeti.CylinderSobolev

variable {W : Type*} [NormedAddCommGroup W]

/-- **The band about the strip.** The integral over the `1`-thickening of the strip
`ℝ × [0, 1]`, which is the band `ℝ × (-1, 2)`, of a measurable function of period one in `t` is at
most three times its integral over the strip. -/
theorem setLIntegral_thickening_le_three_mul_of_periodic {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g)
    (hper : ∀ s t, g (s, t + 1) = g (s, t)) :
    ∫⁻ y in thickening 1 ((univ : Set ℝ) ×ˢ Icc 0 1), g y ≤ 3 * ∫⁻ y, g y ∂stripMeasure := by
  have hsub : thickening 1 ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) ⊆
      (univ : Set ℝ) ×ˢ Icc (-1) (-1 + 1) ∪ (univ : Set ℝ) ×ˢ Icc 0 (0 + 1) ∪
        (univ : Set ℝ) ×ˢ Icc 1 (1 + 1) := by
    intro z hz
    obtain ⟨y, ⟨-, hy⟩, hzy⟩ := mem_thickening_iff.1 hz
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hzy
    have h₂ := abs_lt.1 hzy.2
    rcases le_total z.2 0 with h | h
    · exact Or.inl (Or.inl ⟨mem_univ _, by linarith [hy.1], by linarith⟩)
    rcases le_total z.2 1 with h' | h'
    · exact Or.inl (Or.inr ⟨mem_univ _, h, by linarith⟩)
    · exact Or.inr ⟨mem_univ _, h', by linarith [hy.2]⟩
  have hstrip (τ : ℝ) :
      ∫⁻ y in (univ : Set ℝ) ×ˢ Icc τ (τ + 1), g y = ∫⁻ y, g y ∂stripMeasure := by
    rw [Measure.volume_eq_prod]
    exact setLIntegral_univ_prod_Icc_add_eq_of_periodic one_pos hg hper τ
  calc ∫⁻ y in thickening 1 ((univ : Set ℝ) ×ˢ Icc 0 1), g y
      ≤ ∫⁻ y in (univ : Set ℝ) ×ˢ Icc (-1) (-1 + 1) ∪ (univ : Set ℝ) ×ˢ Icc 0 (0 + 1) ∪
          (univ : Set ℝ) ×ˢ Icc 1 (1 + 1), g y := lintegral_mono_set hsub
    _ ≤ (∫⁻ y in (univ : Set ℝ) ×ˢ Icc (-1) (-1 + 1), g y) +
          (∫⁻ y in (univ : Set ℝ) ×ˢ Icc 0 (0 + 1), g y) +
          ∫⁻ y in (univ : Set ℝ) ×ˢ Icc 1 (1 + 1), g y :=
        (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
    _ = 3 * ∫⁻ y, g y ∂stripMeasure := by
        rw [hstrip, hstrip, hstrip]
        ring

/-- **`Lᵖ` norms on the band about the strip.** The `Lᵖ` norm on the band `ℝ × (-1, 2)`, the
`1`-thickening of the strip, of a strongly measurable function of period one in `t` is at most
three times its `Lᵖ` norm on the strip, for `1 ≤ p < ∞`. -/
theorem eLpNorm_restrict_thickening_le_three_mul_of_periodic {f : ℝ × ℝ → W}
    (hf : StronglyMeasurable f) (hper : ∀ s t, f (s, t + 1) = f (s, t)) {p : ℝ≥0} (hp : 1 ≤ p) :
    eLpNorm f p (volume.restrict (thickening 1 ((univ : Set ℝ) ×ˢ Icc 0 1))) ≤
      3 * eLpNorm f p stripMeasure := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 / (p : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hp
  rw [eLpNorm_nnreal_eq_lintegral hp0 hf.aestronglyMeasurable,
    eLpNorm_nnreal_eq_lintegral hp0 hf.aestronglyMeasurable]
  calc (∫⁻ y in thickening 1 ((univ : Set ℝ) ×ˢ Icc 0 1), ‖f y‖ₑ ^ (p : ℝ)) ^ (1 / (p : ℝ))
      ≤ (3 * ∫⁻ y, ‖f y‖ₑ ^ (p : ℝ) ∂stripMeasure) ^ (1 / (p : ℝ)) := by
        gcongr
        exact setLIntegral_thickening_le_three_mul_of_periodic
          (hf.eNorm.pow_const _) (fun s t ↦ by rw [hper])
    _ = 3 ^ (1 / (p : ℝ)) * (∫⁻ y, ‖f y‖ₑ ^ (p : ℝ) ∂stripMeasure) ^ (1 / (p : ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ 3 * (∫⁻ y, ‖f y‖ₑ ^ (p : ℝ) ∂stripMeasure) ^ (1 / (p : ℝ)) := by
        gcongr
        calc (3 : ℝ≥0∞) ^ (1 / (p : ℝ)) ≤ 3 ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hp1
          _ = 3 := ENNReal.rpow_one 3

/-- A strongly measurable function of period one in `t` in `Lᵖ` of the strip, `1 ≤ p < ∞`, is in
`Lᵖ` of the band `ℝ × (-1, 2)`, the `1`-thickening of the strip. -/
theorem memLp_restrict_thickening_of_periodic {f : ℝ × ℝ → W} (hf : StronglyMeasurable f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {p : ℝ≥0} (hp : 1 ≤ p)
    (h : MemLp f p stripMeasure) :
    MemLp f p (volume.restrict (thickening 1 ((univ : Set ℝ) ×ˢ Icc 0 1))) := by
  refine (memLp_iff_eLpNorm_of_ne_zero (mod_cast (zero_lt_one.trans_le hp).ne')).2 ?_
  exact (eLpNorm_restrict_thickening_le_three_mul_of_periodic hf hper hp).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top h.eLpNorm_lt_top)

variable [NormedSpace ℝ W]

/-- **Mollifications stay in `Lᵖ` of the strip.** The mollification of a strongly measurable
function of period one in `t` in `Lᵖ` of the strip, `1 ≤ p < ∞`, by a normalized bump of outer
radius at most one is in `Lᵖ` of the strip. -/
theorem memLp_normed_convolution_of_periodic {f : ℝ × ℝ → W} (hf : StronglyMeasurable f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {p : ℝ≥0} (hp : 1 ≤ p)
    (h : MemLp f p stripMeasure) (phi : ContDiffBump (0 : ℝ × ℝ)) (hphi : phi.rOut ≤ 1) :
    MemLp (phi.normed volume ⋆[lsmul ℝ ℝ, volume] f) p stripMeasure := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨mod_cast hp⟩
  set t := thickening 1 ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1)
  have hft : MemLp (t.indicator f) p volume :=
    (memLp_indicator_iff_restrict isOpen_thickening.measurableSet.nullMeasurableSet).2
      (memLp_restrict_thickening_of_periodic hf hper hp h)
  exact (((Lp.memLp _).ae_eq (normedBumpLp_ae_eq_convolution ENNReal.coe_ne_top phi
    hft)).restrict _).ae_eq (normed_convolution_ae_eq_indicator phi hphi f).symm

/-- **Mollification on the strip.** Let `f` be a strongly measurable function of period one in
`t` in `Lᵖ` of the strip, `1 ≤ p < ∞`. For normalized bumps `phi i` whose outer radii tend to zero,
such as `ContDiffBump.shrinking one_pos n`, the mollifications `phi i ⋆ f` converge to `f` in
`Lᵖ` of the strip. No decay of `f` as `|s| → ∞` is assumed. -/
theorem tendsto_eLpNorm_normed_convolution_sub_of_periodic [CompleteSpace W] {f : ℝ × ℝ → W}
    (hf : StronglyMeasurable f) (hper : ∀ s t, f (s, t + 1) = f (s, t)) {p : ℝ≥0} (hp : 1 ≤ p)
    (h : MemLp f p stripMeasure) {I : Type*} {l : Filter I} {phi : I → ContDiffBump (0 : ℝ × ℝ)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm ((phi i).normed volume ⋆[lsmul ℝ ℝ, volume] f - f) p stripMeasure)
      l (𝓝 0) := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨mod_cast hp⟩
  exact tendsto_eLpNorm_normed_convolution_sub_restrict ENNReal.coe_ne_top hphi one_pos
    (memLp_restrict_thickening_of_periodic hf hper hp h)

end TauCeti.CylinderSobolev

end
