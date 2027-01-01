/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Covering.Differentiation
public import TauCeti.MeasureTheory.Function.MemLpLoc
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# `Lᵖ` Lebesgue points

For `0 < p < ∞` and a function `f` that is `Lᵖ` near every point, almost every `x` is an `Lᵖ`
Lebesgue point of `f`: the means of `‖f - f x‖ ^ p` over sets shrinking to `x` tend to `0`.

## Main results

* `VitaliFamily.ae_tendsto_lintegral_div_of_isLocallyFiniteMeasure`: the Lebesgue
  differentiation theorem for an `ℝ≥0∞`-valued function whose integral is finite near every
  point, along a Vitali family.
* `VitaliFamily.ae_tendsto_lintegral_eNorm_sub_rpow_div`: for a Vitali family of a locally finite
  measure on a second-countable metric space, and `f` that is `Lᵖ` on a neighbourhood of every
  point, `(∫⁻ y in a, ‖f y - f x‖ₑ ^ p) / μ a → 0` along `v.filterAt x` for almost every `x`.
  For `p = 1` this is Mathlib's `VitaliFamily.ae_tendsto_lintegral_eNorm_sub_div`.
* `TauCeti.MemLpLoc.ae_tendsto_lintegral_ball_eNorm_sub_rpow_div`: if `f` is locally `Lᵖ` on an
  open set `Ω` of a finite-dimensional real normed space with an additive Haar measure, the same
  holds along the open balls `ball x r`, `r → 0⁺`, for almost every `x ∈ Ω`.
* `MeasureTheory.eventually_eLpNorm_sub_le_mul_rpow`: at such a point `x` of an `n`-dimensional
  space, the `Lᵖ` norm of `f - f x` on `ball x r` is `o(r ^ (n / p))` as `r → 0⁺`.

The proof of the second result follows Mathlib's proof of
`VitaliFamily.ae_tendsto_lintegral_eNorm_sub_div'_of_integrable`: the Lebesgue differentiation
theorem is applied to `‖f - c‖ₑ ^ p` for `c` in a countable set dense in the essential range of
`f`, and the quasi-triangle inequality `(a + b) ^ p ≤ C (a ^ p + b ^ p)`
(`ENNReal.rpow_add_le_mul_rpow_add_rpow'`) replaces the triangle inequality. The first result
follows Tau Ceti's `IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_closedBall`, along an
arbitrary Vitali family.

## References

* [E. M. Stein, *Singular integrals and differentiability properties of functions*][Stein1970],
  §I.1.8
* [L. C. Evans and R. F. Gariepy,
  *Measure theory and fine properties of functions*][EvansGariepy2015], §1.7
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Topology

namespace VitaliFamily

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [SecondCountableTopology X] [BorelSpace X] [IsLocallyFiniteMeasure μ] (v : VitaliFamily μ)
  [NormedAddCommGroup E]

/-- **Lebesgue differentiation theorem for `ℝ≥0∞`-valued functions with locally finite
integral.** For an a.e. measurable `g : X → ℝ≥0∞` whose integral is finite near every point
(that is, `μ.withDensity g` is locally finite), the ratios `(∫⁻ y in a, g y ∂μ) / μ a` tend to
`g x` along `v.filterAt x` for almost every `x`. -/
theorem ae_tendsto_lintegral_div_of_isLocallyFiniteMeasure {g : X → ℝ≥0∞}
    (hg : AEMeasurable g μ) [IsLocallyFiniteMeasure (μ.withDensity g)] :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, g y ∂μ) / μ a) (v.filterAt x) (𝓝 (g x)) := by
  filter_upwards [v.ae_tendsto_rnDeriv (μ.withDensity g), Measure.rnDeriv_withDensity₀ μ hg]
    with x hx h'x
  rw [← h'x]
  exact hx.congr fun a => by rw [withDensity_apply' g a]

/-- **`Lᵖ` Lebesgue points.** For `0 < p < ∞` and a function `f` that is `Lᵖ` on a neighbourhood
of every point, almost every `x` is an `Lᵖ` Lebesgue point of `f`: the ratio
`(∫⁻ y in a, ‖f y - f x‖ₑ ^ p ∂μ) / μ a` tends to `0` as `a` shrinks to `x` along the Vitali
family `v`. -/
theorem ae_tendsto_lintegral_eNorm_sub_rpow_div {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {f : X → E} (hf : ∀ x, ∃ s ∈ 𝓝 x, MemLp f p (μ.restrict s)) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, ‖f y - f x‖ₑ ^ p.toReal ∂μ) / μ a)
      (v.filterAt x) (𝓝 0) := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- `f` is a.e. strongly measurable, since it is so on a countable cover by open sets.
  have hmeas : AEStronglyMeasurable f μ := by
    choose s hs hfs using hf
    obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds hs
    have : Countable T := hTc.to_subtype
    rw [← Measure.restrict_univ (μ := μ), ← hT, biUnion_eq_iUnion]
    exact AEStronglyMeasurable.iUnion fun x => (hfs x).aestronglyMeasurable
  -- For each `c`, the integral of `‖f - c‖ₑ ^ p` is finite near every point.
  have hfin (c : E) :
      IsLocallyFiniteMeasure (μ.withDensity fun y => ‖f y - c‖ₑ ^ p.toReal) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨s, hs, hfs⟩ := hf x
    obtain ⟨t, ht, htμ⟩ := μ.finiteAt_nhds x
    refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
    have : IsFiniteMeasure (μ.restrict (s ∩ t)) :=
      isFiniteMeasure_restrict.2 ((measure_mono inter_subset_right).trans_lt htμ).ne
    have hm : MemLp (fun y => f y - c) p (μ.restrict (s ∩ t)) :=
      (hfs.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).sub (memLp_const c)
    rw [withDensity_apply']
    exact lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hm.eLpNorm_lt_top
  obtain ⟨t, ht_sep, ht⟩ := hmeas.isSeparable_ae_range
  obtain ⟨u, u_count, hu⟩ := ht_sep
  have main : ∀ᵐ x ∂μ, ∀ c ∈ u,
      Tendsto (fun a => (∫⁻ y in a, ‖f y - c‖ₑ ^ p.toReal ∂μ) / μ a) (v.filterAt x)
        (𝓝 (‖f x - c‖ₑ ^ p.toReal)) := by
    rw [ae_ball_iff u_count]
    intro c _
    have := hfin c
    exact v.ae_tendsto_lintegral_div_of_isLocallyFiniteMeasure
      ((hmeas.sub aestronglyMeasurable_const).eNorm.pow_const _)
  filter_upwards [main, ht, v.ae_eventually_measure_pos] with x hx hxt h'x
  set C := ENNReal.LpAddConst (ENNReal.ofReal p.toReal)⁻¹
  have hC : C ≠ ∞ := (ENNReal.LpAddConst_lt_top _).ne
  refine ENNReal.tendsto_nhds_zero.2 fun ε εpos => ?_
  obtain ⟨η, ηpos, hη⟩ : ∃ η > 0, η * (2 * C) < ε :=
    ENNReal.exists_pos_mul_lt (by finiteness) εpos.ne'
  -- A point `c ∈ u` close enough to `f x` that `‖f x - c‖ₑ ^ p < η`.
  obtain ⟨c, hc, hcx⟩ : ∃ c ∈ u, ‖f x - c‖ₑ ^ p.toReal < η := by
    have hδ : 0 < η ^ p.toReal⁻¹ := ENNReal.rpow_pos_of_nonneg ηpos (inv_nonneg.2 hp'.le)
    obtain ⟨c, hc, hxc⟩ := EMetric.mem_closure_iff.1 (hu hxt) _ hδ
    refine ⟨c, hc, ?_⟩
    rw [eDist_eq_eNorm_sub] at hxc
    simpa [ENNReal.rpow_inv_rpow hp'.ne'] using ENNReal.rpow_lt_rpow hxc hp'
  filter_upwards [(tendsto_order.1 (hx c hc)).2 η hcx, h'x, v.eventually_measure_lt_top x]
    with a ha h'a h''a
  apply ENNReal.div_le_of_le_mul
  calc ∫⁻ y in a, ‖f y - f x‖ₑ ^ p.toReal ∂μ
      ≤ ∫⁻ y in a, C * (‖f y - c‖ₑ ^ p.toReal + ‖f x - c‖ₑ ^ p.toReal) ∂μ := by
        refine lintegral_mono fun y => ?_
        calc ‖f y - f x‖ₑ ^ p.toReal ≤ (‖f y - c‖ₑ + ‖f x - c‖ₑ) ^ p.toReal := by
              gcongr
              simpa only [eDist_eq_eNorm_sub] using edist_triangle_right (f y) (f x) c
          _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ hp'.le
    _ = C * ((∫⁻ y in a, ‖f y - c‖ₑ ^ p.toReal ∂μ) + ‖f x - c‖ₑ ^ p.toReal * μ a) := by
        rw [lintegral_const_mul' _ _ hC, lintegral_add_right _ measurable_const,
          setLIntegral_const]
    _ ≤ C * (η * μ a + η * μ a) := by
        rw [ENNReal.div_lt_iff (Or.inl h'a.ne') (Or.inl h''a.ne)] at ha
        gcongr
    _ = η * (2 * C) * μ a := by ring
    _ ≤ ε * μ a := by gcongr

end VitaliFamily

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]

/-- The ball form of `VitaliFamily.ae_tendsto_lintegral_eNorm_sub_rpow_div` for an `Lᵖ`
function on the whole space: a step of
`TauCeti.MemLpLoc.ae_tendsto_lintegral_ball_eNorm_sub_rpow_div`. -/
private theorem ae_tendsto_lintegral_ball_eNorm_sub_rpow_div_of_memLp {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {g : E → F} (hg : MemLp g p μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => (∫⁻ y in ball x r, ‖g y - g x‖ₑ ^ p.toReal ∂μ) / μ (ball x r))
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_lintegral_eNorm_sub_rpow_div hp0 hp
    fun _ => ⟨univ, univ_mem, by rwa [Measure.restrict_univ]⟩] with x hx
  refine (hx.comp (Besicovitch.tendsto_filterAt μ x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have h := μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr.ne'
  rw [Function.comp_apply, Measure.restrict_congr_set h, measure_congr h]

/-- **`Lᵖ` Lebesgue points along concentric balls.** For an additive Haar measure on a
finite-dimensional real normed space, `0 < p < ∞`, and `f` locally `Lᵖ` on an open set `Ω`,
almost every `x ∈ Ω` is an `Lᵖ` Lebesgue point of `f` for open balls: the ratio
`(∫⁻ y in ball x r, ‖f y - f x‖ₑ ^ p ∂μ) / μ (ball x r)` tends to `0` as `r → 0⁺`. -/
theorem MemLpLoc.ae_tendsto_lintegral_ball_eNorm_sub_rpow_div {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} (hf : MemLpLoc p Ω f μ) :
    ∀ᵐ x ∂μ.restrict Ω,
      Tendsto (fun r => (∫⁻ y in ball x r, ‖f y - f x‖ₑ ^ p.toReal ∂μ) / μ (ball x r))
        (𝓝[>] 0) (𝓝 0) := by
  rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.1 hΩ x (not_imp.1 hx).1
  set K := closedBall x (ε / 2)
  -- On `ball x (ε / 2)`, `f` agrees with its extension by zero off `K`, which is `Lᵖ`.
  have hg : MemLp (K.indicator f) p μ :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
      (memLpLoc_iff.1 hf K ((closedBall_subset_ball (half_lt_self εpos)).trans hε)
        (isCompact_closedBall x _))
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x (half_pos εpos)), measure_mono_null ?_
    (ae_iff.1 (ae_tendsto_lintegral_ball_eNorm_sub_rpow_div_of_memLp hp0 hp hg))⟩
  rintro y ⟨hy, hyb⟩ hPy
  refine (not_imp.1 hy).2 (hPy.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (mem_ball.1 hyb))] with r hr
  have hsub : ball y r ⊆ K :=
    (ball_subset_ball' (by linarith [hr.2])).trans ball_subset_closedBall
  have hyK : y ∈ K := ball_subset_closedBall hyb
  congr 1
  refine setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
  rw [indicator_of_mem (hsub hz), indicator_of_mem hyK]

end TauCeti

namespace MeasureTheory

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup G]

/-- **`Lᵖ` norms at an `Lᵖ` Lebesgue point.** Let `μ` be an additive Haar measure on a real normed
space `E` of finite dimension `n`, and `0 < p < ∞`. If the ratio
`(∫⁻ y in ball z r, ‖f y - f z‖ₑ ^ p ∂μ) / μ (ball z r)` tends to `0` as `r → 0⁺`, and `f` is a.e.
strongly measurable on small balls about `z`, then for every `ε ≠ 0` the `Lᵖ` norm of `f - f z` on
`ball z r` is at most `ε r ^ (n / p)` for all small `r > 0`. -/
theorem eventually_eLpNorm_sub_le_mul_rpow {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : E → G} {z : E}
    (hf : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable f (μ.restrict (ball z r)))
    (hz : Tendsto (fun r => (∫⁻ y in ball z r, ‖f y - f z‖ₑ ^ p.toReal ∂μ) / μ (ball z r))
      (𝓝[>] 0) (𝓝 0)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∀ᶠ r in 𝓝[>] 0, eLpNorm (fun y => f y - f z) p (μ.restrict (ball z r)) ≤
      ε * ENNReal.ofReal r ^ ((finrank ℝ E : ℝ) / p.toReal) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set M := μ (ball (0 : E) 1)
  have hM0 : M ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hMt : M ≠ ∞ := measure_ball_lt_top.ne
  have hδ : ε ^ p.toReal / M ≠ 0 :=
    ENNReal.div_ne_zero.2 ⟨by simp [ENNReal.rpow_eq_zero_iff, hε, hq.not_gt], hMt⟩
  filter_upwards [(tendsto_order.1 hz).2 _ (pos_iff_ne_zero.2 hδ), self_mem_nhdsWithin, hf]
    with r hr (hr0 : 0 < r) hfr
  have hB : μ (ball z r) = ENNReal.ofReal r ^ finrank ℝ E * M := by
    rw [Measure.addHaar_ball_of_pos μ z hr0, ENNReal.ofReal_pow hr0.le]
  have hint : ∫⁻ y in ball z r, ‖f y - f z‖ₑ ^ p.toReal ∂μ ≤
      ε ^ p.toReal * ENNReal.ofReal r ^ finrank ℝ E := by
    refine ((ENNReal.div_le_iff_le_mul (Or.inl (measure_ball_pos μ z hr0).ne')
      (Or.inl measure_ball_lt_top.ne)).1 hr.le).trans_eq ?_
    rw [hB, mul_comm (ENNReal.ofReal r ^ _), ← mul_assoc, ENNReal.div_mul_cancel hM0 hMt]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun y => f y - f z) hp0 hp
    (hfr.sub aestronglyMeasurable_const)]
  calc (∫⁻ y in ball z r, ‖f y - f z‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (ε ^ p.toReal * ENNReal.ofReal r ^ finrank ℝ E) ^ (1 / p.toReal) := by gcongr
    _ = ε * ENNReal.ofReal r ^ ((finrank ℝ E : ℝ) / p.toReal) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
        ENNReal.rpow_rpow_inv hq.ne', ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_eq_mul_inv]

end MeasureTheory

end
