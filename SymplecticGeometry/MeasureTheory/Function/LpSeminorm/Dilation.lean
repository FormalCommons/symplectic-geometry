/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Continuity of dilation in `Lᵖ`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`. For a
function `f ∈ Lᵖ(μ)` with `p < ∞`, the dilates `f (c • ·)` tend to `f` in `Lᵖ` as the real
factor `c` tends to `1` (`MeasureTheory.MemLp.tendsto_eLpNorm_comp_smul_sub`), and so do the
normalized dilates `c • f (c • ·)` for values in a real normed space
(`MeasureTheory.MemLp.tendsto_eLpNorm_smul_comp_smul_sub`). Dilation by a nonzero factor preserves
`Lᵖ` (`MeasureTheory.MemLp.comp_smul`).

The proof is by density. A continuous compactly supported function `g` has dilates that converge
pointwise and, for `c` near `1`, are supported in a fixed compact set and bounded, so dominated
convergence applies (`HasCompactSupport.tendsto_eLpNorm_comp_smul_sub`). For `c` near `1` the
dilation multiplies the `Lᵖ` seminorm by a bounded factor
(`MeasureTheory.Measure.eLpNorm_comp_inv_smul`), which controls `f - g` after dilation, so the
convergence passes to every `Lᵖ` limit of such approximations
(`MeasureTheory.tendsto_eLpNorm_comp_smul_sub_of_approx`). For values
in a real normed space, continuous compactly supported functions are dense in `Lᵖ`; for a general
normed group, the indicator of a set of finite measure times a constant reduces to the real case,
and simple functions are dense.

The density argument follows that of Tau Ceti's
`MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_sub`, for translations, with the dilation scaling
law in place of the invariance of the measure under translation.

## References

* [L. C. Evans, *Partial differential equations*][Evans2010], §5.3.3, where dilations are used to
  approximate functions on a domain.
-/

public section

open Filter Module Topology
open scoped ENNReal Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : MeasureTheory.Measure E} [NormedAddCommGroup F] {p : ℝ≥0∞}

namespace HasCompactSupport

open MeasureTheory

/-- Let `μ` be a measure on a real normed space `E` that is finite on compact sets, and `p < ∞`.
For a continuous compactly supported function `g` on `E`, the dilates `g (c • ·)` tend to `g` in
`Lᵖ(μ)` as `c → 1`. -/
theorem tendsto_eLpNorm_comp_smul_sub [IsFiniteMeasureOnCompacts μ] {g : E → F}
    (hg : HasCompactSupport g) (hgc : Continuous g) (hp : p ≠ ∞) :
    Tendsto (fun c : ℝ ↦ eLpNorm (fun x ↦ g (c • x) - g x) p μ) (𝓝 1) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hgc.bounded_above_of_compact_support hg
  -- For `1 / 2 < c`, the supports of `g` and of `g (c • ·)` lie in `K`.
  set K := Set.Icc (0 : ℝ) 2 • tsupport g
  have hK : IsCompact K := isCompact_Icc.smul_set hg.isCompact
  have hb : MemLp (K.indicator fun _ ↦ 2 * C) p μ :=
    memLp_indicator_const p hK.measurableSet.nullMeasurableSet _ (Or.inr hK.measure_lt_top.ne)
  have hnear : ∀ᶠ c : ℝ in 𝓝 1, 1 / 2 < c := eventually_gt_nhds (by norm_num)
  have hmeas : ∀ᶠ c : ℝ in 𝓝 1, AEStronglyMeasurable (fun x ↦ g (c • x)) μ :=
    hnear.mono fun c hc ↦
      ((hgc.comp (continuous_const_smul c)).stronglyMeasurable_of_hasCompactSupport
        (hg.comp_smul (by linarith))).aestronglyMeasurable
  have h := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := μ) (C := 1) hp
    (f := fun (c : ℝ) (x : E) ↦ g (c • x)) (g := g) hmeas hb
    (hnear.mono fun c hc ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ ?_)
  · exact h.congr fun c ↦ rfl
  · rw [ENNReal.coe_one, one_mul]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      refine eNorm_le_iff_norm_le.2 ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(norm_nonneg _).trans (hC x)])]
      exact (norm_sub_le _ _).trans (by linarith [hC (c • x), hC x])
    · rw [Set.indicator_of_notMem hx, eNorm_zero, nonpos_iff_eq_zero, eNorm_eq_zero, sub_eq_zero]
      have hc0 : 0 < c := by linarith
      have hx₁ : x ∉ tsupport g := fun h ↦
        hx ⟨1, ⟨zero_le_one, one_le_two⟩, x, h, one_smul ℝ x⟩
      have hx₂ : c • x ∉ tsupport g := fun h ↦ by
        refine hx ⟨c⁻¹, ⟨(inv_pos.2 hc0).le, ?_⟩, c • x, h, inv_smul_smul₀ hc0.ne' x⟩
        rw [inv_le_comm₀ hc0 two_pos]
        linarith
      rw [image_eq_zero_of_notMem_tsupport hx₁, image_eq_zero_of_notMem_tsupport hx₂]
  · have hcont : Continuous fun c : ℝ ↦ g (c • x) := hgc.comp (continuous_id.smul continuous_const)
    simpa using hcont.tendsto 1

end HasCompactSupport

namespace MeasureTheory

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- Dilating by a nonzero real factor preserves `Lᵖ` for an additive Haar measure: if
`f ∈ Lᵖ(μ)` and `c ≠ 0`, then `f (c • ·) ∈ Lᵖ(μ)`. -/
theorem MemLp.comp_smul {f : E → F} (hf : MemLp f p μ) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun x ↦ f (c • x)) p μ := by
  refine MemLp.comp_of_map (g := f) (f := (c • ·)) ?_ (measurable_const_smul c).aemeasurable
  rw [Measure.map_addHaar_smul μ hc]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- If `f` is approximated arbitrarily well in `Lᵖ` by functions whose dilates `g (c • ·)` tend
to `g` in `Lᵖ` as `c → 1`, then the dilates of `f` tend to `f` in `Lᵖ` as `c → 1`. Near
`c = 1`, dilation multiplies `Lᵖ` seminorms by at most a fixed factor. -/
theorem tendsto_eLpNorm_comp_smul_sub_of_approx {f : E → F}
    (happrox : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ g : E → F, eLpNorm (f - g) p μ ≤ ε ∧
      Tendsto (fun c : ℝ ↦ eLpNorm (fun x ↦ g (c • x) - g x) p μ) (𝓝 1) (𝓝 0)) :
    Tendsto (fun c : ℝ ↦ eLpNorm (fun x ↦ f (c • x) - f x) p μ) (𝓝 1) (𝓝 0) := by
  set A : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) / p.toReal))
  have hA0 : A ≠ 0 := by simp only [A, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hAtop : A ≠ ∞ := ENNReal.ofReal_ne_top
  -- For `c > 1 / 2`, dilating by `c` multiplies the `Lᵖ` seminorm by at most `A`.
  have hscale (u : E → F) {c : ℝ} (hc : 1 / 2 < c) :
      eLpNorm (fun x ↦ u (c • x)) p μ ≤ A * eLpNorm u p μ := by
    have hc0 : c⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    have := Measure.eLpNorm_comp_inv_smul μ u hc0 p
    rw [inv_inv] at this
    rw [this]
    gcongr
    rw [abs_of_pos (inv_pos.2 (by linarith))]
    have hc' : c⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hc' (by positivity))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨η₁, hη₁, H₁⟩ := exists_Lp_half F μ p hε.ne'
  obtain ⟨η₂, hη₂, H₂⟩ := exists_Lp_half F μ p hη₁.ne'
  have hδ : min η₂ (η₁ / A) ≠ 0 :=
    (lt_min hη₂ (ENNReal.div_pos hη₁.ne' hAtop)).ne'
  obtain ⟨g, hfg, hg⟩ := happrox _ hδ
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hg) η₂ hη₂,
    eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with c hgc hc
  have hshift : eLpNorm (fun x ↦ (f - g) (c • x)) p μ ≤ η₁ :=
    calc eLpNorm (fun x ↦ (f - g) (c • x)) p μ ≤ A * eLpNorm (f - g) p μ := hscale _ hc
      _ ≤ A * (η₁ / A) := by gcongr; exact hfg.trans (min_le_right _ _)
      _ = η₁ := ENNReal.mul_div_cancel hA0 hAtop
  have hgf : eLpNorm (g - f) p μ ≤ η₂ := by
    rw [eLpNorm_sub_comm]
    exact hfg.trans (min_le_left _ _)
  refine le_of_eq_of_le (congrArg (eLpNorm · p μ) (funext fun x ↦ ?_))
    (H₁ _ _ hshift (H₂ _ _ hgc hgf).le).le
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

/-- The case of `MemLp.tendsto_eLpNorm_comp_smul_sub` with values in a real normed space, where
continuous compactly supported functions are dense in `Lᵖ`. -/
private theorem tendsto_eLpNorm_comp_smul_sub_of_normedSpace {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → G} (hf : MemLp f p μ) (hp : p ≠ ∞) :
    Tendsto (fun c : ℝ ↦ eLpNorm (fun x ↦ f (c • x) - f x) p μ) (𝓝 1) (𝓝 0) :=
  tendsto_eLpNorm_comp_smul_sub_of_approx fun _ hε ↦
    let ⟨g, hg, hfg, hgc, _⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp hε
    ⟨g, hfg, hg.tendsto_eLpNorm_comp_smul_sub hgc hp⟩

/-- **Continuity of dilation in `Lᵖ`.** Let `E` be a real normed space of finite
dimension with an additive Haar measure. For `f ∈ Lᵖ` on `E` with `p < ∞`, the dilates
`f (c • ·)` tend to `f` in `Lᵖ` as the real factor `c` tends to `1`. -/
theorem MemLp.tendsto_eLpNorm_comp_smul_sub {f : E → F} (hf : MemLp f p μ) (hp : p ≠ ∞) :
    Tendsto (fun c : ℝ ↦ eLpNorm (fun x ↦ f (c • x) - f x) p μ) (𝓝 1) (𝓝 0) := by
  let P : (E → F) → Prop := fun g ↦
    Tendsto (fun c : ℝ ↦ eLpNorm (fun x ↦ g (c • x) - g x) p μ) (𝓝 1) (𝓝 0)
  have hadd (f g : E → F) (hf : P f) (hg : P g) : P (f + g) := by
    have hlim := ENNReal.Tendsto.const_mul (hf.add hg) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
    rw [add_zero, mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun c ↦ le_of_eq_of_le (congrArg (eLpNorm · p μ) (funext fun x ↦ ?_)) (eLpNorm_add_le' p)
    simp only [Pi.add_apply]
    abel
  -- An indicator times a constant reduces to the real-valued indicator.
  have hind (a : F) {s : Set E} (hs : MeasurableSet s) (hμs : μ s < ∞) :
      P (s.indicator fun _ ↦ a) := by
    have hreal := tendsto_eLpNorm_comp_smul_sub_of_normedSpace (μ := μ)
      (memLp_indicator_const p hs.nullMeasurableSet (1 : ℝ) (Or.inr hμs.ne)) hp
    have hlim := ENNReal.Tendsto.const_mul hreal (Or.inr (eNorm_ne_top (x := a)))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun c ↦ eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
        ((((stronglyMeasurable_const.indicator hs).comp_measurable (measurable_const_smul c)).sub
          (stronglyMeasurable_const.indicator hs)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    by_cases h₁ : c • x ∈ s <;> by_cases h₂ : x ∈ s <;> simp [h₁, h₂]
  exact tendsto_eLpNorm_comp_smul_sub_of_approx fun _ hε ↦
    hf.induction_dense hp P (fun a s hs hμs _ _ ↦ ⟨_, by simp, hind a hs hμs⟩) hadd hε

/-- **Continuity of the normalized dilation in `Lᵖ`.** Let `μ` be an additive Haar measure on
`E`, of finite dimension, and `p < ∞`. For `f ∈ Lᵖ(μ)`, the maps `c • f (c • ·)` tend to `f` in
`Lᵖ(μ)` as the real factor `c` tends to `1`. If `f` is a weak derivative of `u`, then
`c • f (c • ·)` is one of `u (c • ·)`. -/
theorem MemLp.tendsto_eLpNorm_smul_comp_smul_sub {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → G} (hf : MemLp f p μ) (hp : p ≠ ∞) :
    Tendsto (fun c : ℝ ↦ eLpNorm (fun x ↦ c • f (c • x) - f x) p μ) (𝓝 1) (𝓝 0) := by
  -- `c • f (c • x) - f x = c • (f (c • x) - f x) + (c - 1) • f x`.
  have hnorm (a : ℝ) : Tendsto (fun c : ℝ ↦ ‖c - a‖ₑ) (𝓝 1) (𝓝 ‖1 - a‖ₑ) :=
    (continuous_id.sub continuous_const).eNorm.tendsto 1
  have hlim := ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.mul (hnorm 0) (by simp)
    (hf.tendsto_eLpNorm_comp_smul_sub hp) (by simp)).add
    (ENNReal.Tendsto.mul_const (hnorm 1) (Or.inr hf.eLpNorm_lt_top.ne)))
    (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  simp only [sub_zero, sub_self, eNorm_zero, mul_zero, zero_mul, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun c ↦ le_of_eq_of_le ?_ ((eLpNorm_add_le' (f := c • fun x ↦ f (c • x) - f x)
      (g := (c - 1) • f) (μ := μ) p).trans ?_)
  · congr 1
    ext1 x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub, sub_smul, one_smul]
    abel
  · rw [eLpNorm_const_smul, eLpNorm_const_smul]

end MeasureTheory

end
