/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Support
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic

/-!
# Improper integrals of derivatives

For `F : ℝ → ℝ` of class `C^(k+1)` with compact support,
`∫₀^∞ s ^ k / k! * F⁽ᵏ⁺¹⁾ (-s) ds = F 0`
(`MeasureTheory.integral_Ioi_pow_div_factorial_mul_iteratedDeriv_neg`).

The proof is by induction on `k`. The case `k = 0` is the fundamental theorem of calculus on a
half-line, Mathlib's `HasCompactSupport.integral_Ioi_deriv_eq`, and each further step is an
integration by parts, Mathlib's `MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul`. The identity
is Taylor's formula with integral remainder (Mathlib's `taylor_integral_remainder`) expanded at a
point to the left of the support of `F`.

A real function `f` whose derivative `f'` on `[a, ∞)` is integrable on `(a, ∞)` is bounded below
on `[a, ∞)`, by `f a - ∫ t in Ioi a, ‖f' t‖`
(`MeasureTheory.bddBelow_image_Ici_of_hasDerivAt_of_integrableOn_Ioi`). This is the fundamental
theorem of calculus on `[a, t]`, Mathlib's `intervalIntegral.integral_eq_sub_of_hasDerivAt`.

A real function with a nonpositive derivative everywhere and a limit at both `-∞` and `+∞` has an
integrable derivative on `ℝ` (`MeasureTheory.integrable_deriv_of_nonpos`). Mathlib has this only on
half-lines (`MeasureTheory.integrableOn_Ioi_deriv_of_nonneg`); on `ℝ` it follows from Mathlib's
`MeasureTheory.integrable_of_intervalIntegral_norm_tendsto`, since the integral of `|g'|` over
`[a, b]` is `g a - g b`.

A function that is nonnegative on a half-strip `[a, ∞) × T`, and integrable on each truncation
`[a, b] × T`, is integrable on the half-strip once its integrals
over the truncations are bounded
(`MeasureTheory.integrableOn_Ici_prod_of_setIntegral_Icc_prod_le`). The proof adapts Tau Ceti's
`TauCeti.integrableOn_univ_prod_of_setIntegral_Icc_prod_le`, for the whole strip: it applies
Mathlib's `MeasureTheory.AECover.integrable_of_integral_bounded_of_nonneg_ae` to the cover by
truncations.
-/

public section

open Set Filter Topology

namespace MeasureTheory

variable {F : ℝ → ℝ}

/-- For `F` of class `C^(k+1)` with compact support,
`∫₀^∞ s ^ k / k! * F⁽ᵏ⁺¹⁾ (-s) ds = F 0`. -/
theorem integral_Ioi_pow_div_factorial_mul_iteratedDeriv_neg {k : ℕ} (hF : ContDiff ℝ (k + 1) F)
    (hFc : HasCompactSupport F) :
    ∫ s in Ioi 0, s ^ k / k.factorial * iteratedDeriv (k + 1) F (-s) = F 0 := by
  induction k with
  | zero =>
    have hG : ContDiff ℝ 1 fun s ↦ F (-s) := (hF.comp contDiff_neg).of_le (by simp)
    have hGc : HasCompactSupport fun s ↦ F (-s) :=
      hFc.comp_isClosedEmbedding (Homeomorph.neg ℝ).isClosedEmbedding
    have := hGc.integral_Ioi_deriv_eq hG 0
    simp only [deriv_comp_neg, integral_neg, neg_zero, neg_inj] at this
    simpa using this
  | succ k ih =>
    have hc : Continuous (iteratedDeriv (k + 1) F) :=
      hF.continuous_iteratedDeriv _ (by norm_cast; omega)
    have hc' : Continuous (iteratedDeriv (k + 2) F) :=
      hF.continuous_iteratedDeriv _ (by norm_cast)
    have hd (s : ℝ) : HasDerivAt (iteratedDeriv (k + 1) F) (iteratedDeriv (k + 2) F s) s :=
      hF.hasDerivAt_iteratedDeriv (by norm_cast; omega) s
    let u : ℝ → ℝ := fun s ↦ s ^ (k + 1) / (k + 1).factorial
    let v : ℝ → ℝ := fun s ↦ -iteratedDeriv (k + 1) F (-s)
    have hu : ∀ s, HasDerivAt u (s ^ k / k.factorial) s := by
      intro s
      convert (hasDerivAt_pow (k + 1) s).div_const ((k + 1).factorial : ℝ) using 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have hv : ∀ s, HasDerivAt v (iteratedDeriv (k + 2) F (-s)) s := by
      intro s
      convert ((hd (-s)).comp s (hasDerivAt_neg s)).neg using 1
      · -- `v` is `-(F⁽ᵏ⁺¹⁾ ∘ Neg.neg)` by its definition.
        rfl
      · ring
    have hcpt (m : ℕ) : HasCompactSupport fun s ↦ iteratedDeriv m F (-s) :=
      (hFc.iteratedDeriv m).comp_isClosedEmbedding (Homeomorph.neg ℝ).isClosedEmbedding
    have huc : Continuous u := by fun_prop
    have hu'c : Continuous fun s : ℝ ↦ s ^ k / k.factorial := by fun_prop
    have huv' : IntegrableOn (u * fun s ↦ iteratedDeriv (k + 2) F (-s)) (Ioi 0) :=
      ((huc.mul (hc'.comp continuous_neg)).integrable_of_hasCompactSupport
        (hcpt _).mul_left).integrableOn
    have hu'v : IntegrableOn ((fun s : ℝ ↦ s ^ k / k.factorial) * v) (Ioi 0) :=
      ((hu'c.mul (hc.comp continuous_neg).neg).integrable_of_hasCompactSupport
        (hcpt _).neg.mul_left).integrableOn
    have huvc : Continuous (u * v) := huc.mul (hc.comp continuous_neg).neg
    have h0 : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
      have := (huvc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [u, v] using this
    have hinf : Tendsto (u * v) atTop (𝓝 0) :=
      ((hcpt (k + 1)).neg.mul_left (f := u)).is_zero_at_infty.mono_left atTop_le_cocompact
    have := integral_Ioi_mul_deriv_eq_deriv_mul (fun s _ ↦ hu s) (fun s _ ↦ hv s) huv' hu'v h0
      hinf
    simp only [sub_self, zero_sub, u, v, mul_neg, integral_neg, neg_neg] at this
    rw [this, ih (hF.of_le (by norm_cast; omega))]

/-- A function `f : ℝ → ℝ` with derivative `f' t` at every `t ≥ a`, where `f'` is integrable on
`(a, ∞)`, is bounded below on `[a, ∞)`. -/
theorem bddBelow_image_Ici_of_hasDerivAt_of_integrableOn_Ioi {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ∈ Ici a, HasDerivAt f (f' t) t) (hf' : IntegrableOn f' (Ioi a)) :
    BddBelow (f '' Ici a) := by
  refine ⟨f a - ∫ t in Ioi a, ‖f' t‖, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hf s (uIcc_of_le ht ▸ hs).1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hf'.mono_set Ioc_subset_Ioi_self))
  have hle := (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq
    (intervalIntegral.integral_of_le ht) |>.trans (setIntegral_mono_set hf'.norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _) Ioc_subset_Ioi_self.eventuallySubset)
  linarith [neg_abs_le (∫ s in a..t, f' s), (Real.norm_eq_abs _).symm.trans_le hle]

/-- A function `g : ℝ → ℝ` with a nonpositive derivative everywhere and a limit at both `-∞` and
`+∞` has an integrable derivative on `ℝ`. -/
theorem integrable_deriv_of_nonpos {g g' : ℝ → ℝ} {l l' : ℝ}
    (hderiv : ∀ x, HasDerivAt g (g' x) x) (g'neg : ∀ x, g' x ≤ 0)
    (hbot : Tendsto g atBot (𝓝 l)) (htop : Tendsto g atTop (𝓝 l')) : Integrable g' := by
  have hint (a b : ℝ) : IntervalIntegrable g' volume a b := by
    simpa only [neg_neg] using (intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (a := a) (b := b) (g := -g) (g' := -g')
      (fun x _ ↦ (hderiv x).continuousAt.neg.continuousWithinAt)
      (fun x _ ↦ (hderiv x).neg) (fun x _ ↦ neg_nonneg.2 (g'neg x))).neg
  have hnorm (a b : ℝ) : ∫ x in a..b, ‖g' x‖ = g a - g b := by
    simp only [Real.norm_eq_abs, abs_of_nonpos (g'neg _), intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) (hint a b), neg_sub]
  refine integrable_of_intervalIntegral_norm_tendsto (l - l') (fun i ↦ (hint _ _).1)
    tendsto_neg_atTop_atBot tendsto_id ?_
  simpa only [hnorm, id, Function.comp_apply] using (hbot.comp tendsto_neg_atTop_atBot).sub htop

/-- **Integrability over a half-strip from bounded truncations.** Let `T` be measurable and `f`
nonnegative on the half-strip `[a, ∞) × T` and integrable on each truncation `[a, b] × T`. If the
integrals of `f` over the truncations are at most `C`, then `f` is integrable on the half-strip. -/
theorem integrableOn_Ici_prod_of_setIntegral_Icc_prod_le {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {a C : ℝ} {T : Set β} (hT : MeasurableSet T) {f : ℝ × β → ℝ}
    (hf : ∀ z ∈ Ici a ×ˢ T, 0 ≤ f z) (hfi : ∀ b, IntegrableOn f (Icc a b ×ˢ T) μ)
    (hle : ∀ b, a ≤ b → ∫ z in Icc a b ×ˢ T, f z ∂μ ≤ C) :
    IntegrableOn f (Ici a ×ˢ T) μ := by
  have hS : MeasurableSet (Ici a ×ˢ T) := measurableSet_Ici.prod hT
  -- The truncations `[a, a + n] × T` exhaust the half-strip.
  have hφ : AECover (μ.restrict (Ici a ×ˢ T)) atTop fun n : ℕ ↦ Icc a (a + n) ×ˢ T :=
    aecover_restrict_of_ae_imp hS (ae_of_all _ fun z hz ↦
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (z.1 - a)).mono fun _ hn ↦
        ⟨⟨hz.1, by linarith⟩, hz.2⟩) fun _ ↦ measurableSet_Icc.prod hT
  have hres (n : ℕ) : (μ.restrict (Ici a ×ˢ T)).restrict (Icc a (a + n) ×ˢ T) =
      μ.restrict (Icc a (a + n) ×ˢ T) := by
    rw [Measure.restrict_restrict (measurableSet_Icc.prod hT),
      inter_eq_left.2 (prod_mono Icc_subset_Ici_self subset_rfl)]
  refine hφ.integrable_of_integral_bounded_of_nonneg_ae C (fun n ↦ ?_)
    ((ae_restrict_iff' hS).2 (ae_of_all _ hf)) (Eventually.of_forall fun n ↦ ?_)
  · rw [IntegrableOn, hres]
    exact hfi _
  · simpa only [hres] using hle _ (le_add_of_nonneg_right n.cast_nonneg)

end MeasureTheory

end
