/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import SymplecticGeometry.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Analysis.MeanInequalities
import SymplecticGeometry.Analysis.MeanInequalities

/-!
# Integrals over the windows `I × [0, 1]` of the strip

Elementary estimates for a continuous map `f : ℝ × ℝ → G` into a normed group, integrated over the
windows `I × [0, 1]`, as they appear in the window estimates on the cylinder `ℝ × ℝ/ℤ`.

## Main results

* `Real.volume_prod_Icc_zero_one`: the volume of `I × [0, 1]` is that of `I`.
* `Real.isProbabilityMeasure_restrict_Icc_prod_Icc`: a unit window `[s, s + 1] × [0, 1]`
  carries a probability measure.
* `MeasureTheory.volume_restrict_prod_Icc_le_stripMeasure`: Lebesgue measure on a window
  `I × [0, 1]` is at most Lebesgue measure on the strip `ℝ × [0, 1]`.
* `MeasureTheory.eLpNorm_restrict_Icc_prod_Icc_le_eLpNorm_stripMeasure`: for `p ≤ q`, the `Lᵖ`
  seminorm on a unit window is at most the `L^q` seminorm on the strip `ℝ × [0, 1]`.
* `MeasureTheory.setLIntegral_enorm_rpow_prod_Icc_le_of_intervalIntegral_le`: by Tonelli, if
  `∫₀¹ ‖f (s, t)‖ᵖ dt ≤ Q` for every `s ∈ I`, then `∫_{I × [0, 1]} ‖f‖ᵖ ≤ |I| Q`.
* `MeasureTheory.setLIntegral_Ioo_prod_Icc_le_four_mul`: the integral over `(c - 2, c + 2) × [0, 1]`
  is at most four times a bound for the integrals over the four unit windows that cover it.
* `MeasureTheory.eLpNorm_restrict_Icc_prod_Icc_le_sum`: for `1 ≤ p`, the `Lᵖ` seminorm on
  `[a, a + n] × [0, 1]` is at most the sum of those on the `n` unit windows that cover it, by
  Tau Ceti's `MeasureTheory.eLpNorm_restrict_biUnion_finset_le`.
* `MeasureTheory.lintegral_stripMeasure_eq_tsum` and
  `MeasureTheory.eLpNorm_stripMeasure_rpow_eq_tsum`: integrals over the strip `ℝ × [0, 1]` are
  sums over the unit windows `[n, n + 1] × [0, 1]`, `n ∈ ℤ`, so the `L^r` seminorm on the strip
  is the `ℓ^r` norm of the window seminorms.
* `MeasureTheory.eLpNorm_stripMeasure_le_three_mul_of_forall_eLpNorm_le`: for `1 ≤ p ≤ r < ∞`,
  bounds of the `L^r` seminorm of `f` on each unit window by `C` times the `Lᵖ` seminorms of `g`
  on that window and its two neighbours give `‖f‖_{L^r} ≤ 3 C ‖g‖_{Lᵖ}` on the strip, by
  Minkowski's inequality in `ℓ^r` (Tau Ceti's `ENNReal.Lp_add_le_tsum`) and the inclusion
  `ℓᵖ ⊂ ℓ^r` (`ENNReal.tsum_rpow_le_rpow_tsum`).
* `MeasureTheory.setLIntegral_Ioo_prod_Icc_enorm_rpow_le_of_eLpNorm_le`: bounds
  `‖f‖_{Lᵖ} ≤ C e^{l r}` on those four unit windows give
  `∫_{(c - 2, c + 2) × [0, 1]} ‖f‖ᵖ ≤ 4 |C|ᵖ e^{2 p |l|} e^{p l c}`.
* `MeasureTheory.exists_eLpNorm_le_mul_exp_of_setLIntegral_rpow_le`: if `p₀ ≠ 0` and
  `∫_{[s, s + 1] × [0, 1]} ‖f‖^{p₀} ≤ E e^{p₀ l s}` for the `s ∈ T` outside a compact interval,
  then there is `C` with `‖f‖_{Lᵖ([s, s + 1] × [0, 1])} ≤ C e^{l s}` for every `s ∈ T` and every
  `p ≤ p₀`. The compact interval is covered by the continuity of `f`, and the exponents `p < p₀`
  by Hölder's inequality on a window of measure one
  (`MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`).
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

variable {G : Type*} [NormedAddCommGroup G]

/-- The volume of the rectangle `I × [0, 1]` is the volume of `I`. -/
theorem Real.volume_prod_Icc_zero_one (I : Set ℝ) :
    volume (I ×ˢ Icc (0 : ℝ) 1) = volume I := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one]

/-- Lebesgue measure restricted to a unit window `[s, s + 1] × [0, 1]` is a probability
measure. -/
instance Real.isProbabilityMeasure_restrict_Icc_prod_Icc (s : ℝ) :
    IsProbabilityMeasure (volume.restrict (Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_prod_Icc_zero_one, Real.volume_Icc,
    add_sub_cancel_left, ENNReal.ofReal_one]⟩

namespace MeasureTheory

open TauCeti.StripSobolev (stripMeasure)

/-- Lebesgue measure restricted to a window `I × [0, 1]` is at most `stripMeasure`, Lebesgue
measure on the whole strip `ℝ × [0, 1]`. -/
theorem volume_restrict_prod_Icc_le_stripMeasure (I : Set ℝ) :
    volume.restrict (I ×ˢ Icc (0 : ℝ) 1) ≤ stripMeasure :=
  Measure.restrict_mono (prod_mono (subset_univ _) le_rfl) le_rfl

/-- **A unit window against the strip.** For `p ≤ q`, the `Lᵖ` seminorm of `f` on a unit window
`[s, s + 1] × [0, 1]` is at most its `L^q` seminorm on the strip `ℝ × [0, 1]`: the window carries
a probability measure, so the exponent can be lowered, and that measure is at most
`stripMeasure`. -/
theorem eLpNorm_restrict_Icc_prod_Icc_le_eLpNorm_stripMeasure (f : ℝ × ℝ → G) {p q : ℝ≥0∞}
    (hpq : p ≤ q) (s : ℝ) :
    eLpNorm f p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤ eLpNorm f q stripMeasure :=
  (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans
    (eLpNorm_mono_measure _ (volume_restrict_prod_Icc_le_stripMeasure _))

/-- **Slice bounds give a bound on a window.** If `f` is continuous, `0 ≤ p`, and
`∫₀¹ ‖f (s, t)‖ᵖ dt ≤ Q` for every `s` in a measurable set `I`, then
`∫_{I × [0, 1]} ‖f‖ᵖ ≤ |I| Q`. -/
theorem setLIntegral_enorm_rpow_prod_Icc_le_of_intervalIntegral_le {f : ℝ × ℝ → G}
    (hf : Continuous f) {I : Set ℝ} (hI : MeasurableSet I) {p Q : ℝ} (hp : 0 ≤ p)
    (hQ : ∀ s ∈ I, ∫ t in 0..1, ‖f (s, t)‖ ^ p ≤ Q) :
    ∫⁻ z in I ×ˢ Icc 0 1, ‖f z‖ₑ ^ p ≤ volume I * ENNReal.ofReal Q := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (hf.eNorm.measurable.pow_const _).aemeasurable]
  calc ∫⁻ s in I, ∫⁻ t in Icc 0 1, ‖f (s, t)‖ₑ ^ p
      ≤ ∫⁻ _ in I, ENNReal.ofReal Q := by
        refine setLIntegral_mono' hI fun s hs ↦ ?_
        have hc : Continuous fun t ↦ ‖f (s, t)‖ ^ p :=
          (by fun_prop : Continuous fun t ↦ ‖f (s, t)‖).rpow_const fun _ ↦ Or.inr hp
        calc ∫⁻ t in Icc 0 1, ‖f (s, t)‖ₑ ^ p
            = ENNReal.ofReal (∫ t in Icc 0 1, ‖f (s, t)‖ ^ p) := by
              rw [ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
                (Eventually.of_forall fun t ↦ by positivity)]
              refine lintegral_congr fun t ↦ ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
          _ ≤ ENNReal.ofReal Q := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
              exact hQ s hs
    _ = volume I * ENNReal.ofReal Q := by rw [setLIntegral_const, mul_comm]

/-- **A window of width four by four unit windows.** If the integral of `g` over each of the unit
windows `[r, r + 1] × [0, 1]`, `r = c - 2, c - 1, c, c + 1`, is at most `B`, then its integral over
`(c - 2, c + 2) × [0, 1]` is at most `4 B`. -/
theorem setLIntegral_Ioo_prod_Icc_le_four_mul {g : ℝ × ℝ → ℝ≥0∞} {c : ℝ} {B : ℝ≥0∞}
    (h : ∀ r ∈ ({c - 2, c - 1, c, c + 1} : Set ℝ),
      ∫⁻ z in Icc r (r + 1) ×ˢ Icc 0 1, g z ≤ B) :
    ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, g z ≤ 4 * B := by
  have hcover : Ioo (c - 2) (c + 2) ×ˢ Icc (0 : ℝ) 1 ⊆
      ((Icc (c - 2) (c - 2 + 1) ×ˢ Icc 0 1 ∪ Icc (c - 1) (c - 1 + 1) ×ˢ Icc 0 1) ∪
        Icc c (c + 1) ×ˢ Icc 0 1) ∪ Icc (c + 1) (c + 1 + 1) ×ˢ Icc 0 1 := by
    rintro ⟨a, b⟩ ⟨⟨h₁, h₂⟩, hb⟩
    simp only [mem_union, mem_prod, mem_Icc] at hb ⊢
    rcases le_total a (c - 1) with h₃ | h₃
    · exact Or.inl (Or.inl (Or.inl ⟨⟨h₁.le, by linarith⟩, hb⟩))
    rcases le_total a c with h₄ | h₄
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h₃, by linarith⟩, hb⟩))
    rcases le_total a (c + 1) with h₅ | h₅
    · exact Or.inl (Or.inr ⟨⟨h₄, h₅⟩, hb⟩)
    · exact Or.inr ⟨⟨h₅, by linarith⟩, hb⟩
  calc ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, g z
      ≤ _ := lintegral_mono_set hcover
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add_left (lintegral_union_le _ _ _) _
    _ ≤ _ := add_le_add_left (add_le_add_left (lintegral_union_le _ _ _) _) _
    _ ≤ B + B + B + B := by
        gcongr <;> refine h _ ?_ <;> simp
    _ = 4 * B := by ring

/-- **The `Lᵖ` seminorm on a window of integer width.** For `1 ≤ p`, the `Lᵖ` seminorm of `f`
on `[a, a + n] × [0, 1]` is at most the sum of its `Lᵖ` seminorms on the `n` unit windows
`[a + i, a + i + 1] × [0, 1]`, `i < n`, that cover it. -/
theorem eLpNorm_restrict_Icc_prod_Icc_le_sum {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    [TopologicalSpace.PseudoMetrizableSpace ε] (f : ℝ × ℝ → ε) {p : ℝ≥0∞} (hp : 1 ≤ p) (a : ℝ)
    (n : ℕ) :
    eLpNorm f p (volume.restrict (Icc a (a + n) ×ˢ Icc 0 1)) ≤
      ∑ i ∈ Finset.range n, eLpNorm f p (volume.restrict (Icc (a + i) (a + i + 1) ×ˢ Icc 0 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Measure.restrict_eq_zero.2 (by simp [Real.volume_prod_Icc_zero_one])]
    simp
  refine (eLpNorm_mono_measure f (Measure.restrict_mono_set _ ?_)).trans
    (eLpNorm_restrict_biUnion_finset_le f hp (Finset.range n)
      fun i : ℕ ↦ Icc (a + i) (a + i + 1) ×ˢ Icc (0 : ℝ) 1)
  rintro ⟨x, y⟩ ⟨⟨hx₁, hx₂⟩, hy⟩
  have hxa : 0 ≤ x - a := by linarith
  refine mem_iUnion₂.2 ⟨min ⌊x - a⌋₊ (n - 1),
    Finset.mem_range.2 ((min_le_right _ _).trans_lt (Nat.sub_lt hn one_pos)), ⟨?_, ?_⟩, hy⟩
  · have hk : ((min ⌊x - a⌋₊ (n - 1) : ℕ) : ℝ) ≤ ⌊x - a⌋₊ := by
      exact_mod_cast min_le_left _ _
    linarith [Nat.floor_le hxa]
  · rcases min_choice ⌊x - a⌋₊ (n - 1) with h | h <;> rw [h]
    · linarith [Nat.lt_floor_add_one (x - a)]
    · rw [Nat.cast_sub hn]
      push_cast
      linarith

/-- **Exponential `Lᵖ` bounds on four unit windows bound the window of width four.** If `f` is
continuous, `p ≠ 0`, and `‖f‖_{Lᵖ([r, r + 1] × [0, 1])} ≤ C e^{l r}` for
`r = c - 2, c - 1, c, c + 1`, then
`∫_{(c - 2, c + 2) × [0, 1]} ‖f‖ᵖ ≤ 4 |C|ᵖ e^{2 p |l|} e^{p l c}`. -/
theorem setLIntegral_Ioo_prod_Icc_enorm_rpow_le_of_eLpNorm_le {f : ℝ × ℝ → G} (hf : Continuous f)
    {p : ℝ≥0} (hp : p ≠ 0) {c C l : ℝ}
    (h : ∀ r ∈ ({c - 2, c - 1, c, c + 1} : Set ℝ),
      eLpNorm f p (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
        ENNReal.ofReal (C * Real.exp (l * r))) :
    ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (p : ℝ) ≤
      ENNReal.ofReal (4 * |C| ^ (p : ℝ) * Real.exp (2 * p * |l|) * Real.exp (p * (l * c))) := by
  have hp0 : (0 : ℝ) ≤ p := p.coe_nonneg
  refine (setLIntegral_Ioo_prod_Icc_le_four_mul (B := ENNReal.ofReal (|C| ^ (p : ℝ) *
    Real.exp (2 * p * |l|) * Real.exp (p * (l * c)))) fun r hr ↦ ?_).trans_eq ?_
  · have hrc : |r - c| ≤ 2 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hr
      rw [abs_le]
      rcases hr with rfl | rfl | rfl | rfl <;> constructor <;> linarith
    have hl : l * (r - c) ≤ 2 * |l| :=
      (le_abs_self _).trans (by rw [abs_mul, mul_comm]; gcongr)
    rw [← eLpNorm_nnreal_pow_eq_lintegral hp hf.aestronglyMeasurable]
    calc eLpNorm f p (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ^ (p : ℝ)
        ≤ ENNReal.ofReal (|C| * Real.exp (l * r)) ^ (p : ℝ) := by
          gcongr
          exact (h r hr).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _))
      _ ≤ ENNReal.ofReal (|C| ^ (p : ℝ) * Real.exp (2 * p * |l|) * Real.exp (p * (l * c))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
            Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
            mul_assoc (|C| ^ (p : ℝ)), ← Real.exp_add]
          gcongr
          nlinarith
  · rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

/-- **From `Lᵖ` bounds away from a compact interval to bounds on every window.** Let `f` be
continuous, `p₀ ≠ 0`, `E ≠ ∞`, and `∫_{[s, s + 1] × [0, 1]} ‖f‖^{p₀} ≤ E e^{p₀ l s}` for every
`s ∈ T` outside `[s₁, s₂]`. Then there is `C` such that `‖f‖_{Lᵖ([s, s + 1] × [0, 1])} ≤ C e^{l s}`
for every `p ≤ p₀` and every `s ∈ T`. -/
theorem exists_eLpNorm_le_mul_exp_of_setLIntegral_rpow_le {f : ℝ × ℝ → G} (hf : Continuous f)
    {p₀ : ℝ≥0} (hp₀ : p₀ ≠ 0) {T : Set ℝ} {s₁ s₂ l : ℝ} {E : ℝ≥0∞} (hE : E ≠ ∞)
    (hfar : ∀ s ∈ T, s ∉ Icc s₁ s₂ → ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (p₀ : ℝ) ≤
      E * ENNReal.ofReal (Real.exp (p₀ * (l * s)))) :
    ∃ C : ℝ, ∀ p : ℝ≥0∞, p ≤ p₀ → ∀ s ∈ T,
      eLpNorm f p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
        ENNReal.ofReal (C * Real.exp (l * s)) := by
  have hp₀' : (0 : ℝ) < p₀ := by positivity
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    |>.exists_bound_of_continuousOn (s := Icc s₁ (s₂ + 1) ×ˢ Icc 0 1) hf.continuousOn
  set E' := E + ENNReal.ofReal B ^ (p₀ : ℝ) *
    ENNReal.ofReal (Real.exp (|p₀ * l| * max |s₁| |s₂|))
  have hE' : E' ≠ ∞ := ENNReal.add_ne_top.2 ⟨hE, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp₀'.le ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top⟩
  have hLp : ∀ s ∈ T, ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (p₀ : ℝ) ≤
      E' * ENNReal.ofReal (Real.exp (p₀ * (l * s))) := by
    intro s hs
    by_cases hs' : s ∈ Icc s₁ s₂
    · calc ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (p₀ : ℝ)
          ≤ ∫⁻ _ in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal B ^ (p₀ : ℝ) := by
            refine setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
            have hzB := hB z ⟨⟨hs'.1.trans hz.1.1, hz.1.2.trans (by linarith [hs'.2])⟩, hz.2⟩
            rw [← ofReal_norm]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hzB) hp₀'.le
        _ = ENNReal.ofReal B ^ (p₀ : ℝ) := by
            rw [setLIntegral_const, Real.volume_prod_Icc_zero_one, Real.volume_Icc,
              add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
        _ ≤ ENNReal.ofReal B ^ (p₀ : ℝ) *
              ENNReal.ofReal (Real.exp (|p₀ * l| * max |s₁| |s₂|) *
                Real.exp (p₀ * (l * s))) := by
            refine le_mul_of_one_le_right zero_le ?_
            rw [ENNReal.one_le_ofReal, ← mul_assoc]
            exact Real.one_le_exp_mul_exp_of_abs_le (abs_le_max_abs_abs hs'.1 hs'.2)
        _ ≤ E' * ENNReal.ofReal (Real.exp (p₀ * (l * s))) := by
            rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc]
            gcongr
            exact le_add_self
    · exact (hfar s hs hs').trans (by gcongr; exact le_self_add)
  refine ⟨(E' ^ (1 / (p₀ : ℝ))).toReal, fun p hp s hs ↦ ?_⟩
  refine (eLpNorm_le_eLpNorm_of_exponent_le hp).trans ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.coe_ne_zero.2 hp₀) ENNReal.coe_ne_top
    hf.aestronglyMeasurable, ENNReal.coe_toReal]
  calc (∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (p₀ : ℝ)) ^ (1 / (p₀ : ℝ))
      ≤ (E' * ENNReal.ofReal (Real.exp (p₀ * (l * s)))) ^ (1 / (p₀ : ℝ)) :=
        ENNReal.rpow_le_rpow (hLp s hs) (by positivity)
    _ = ENNReal.ofReal ((E' ^ (1 / (p₀ : ℝ))).toReal * Real.exp (l * s)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hE')]
        congr 3
        field_simp

/-- **The strip as a union of unit windows.** The integral of a function `g ≥ 0` over the strip
`ℝ × [0, 1]` is the sum of its integrals over the windows `[n, n + 1] × [0, 1]`, `n ∈ ℤ`, which
overlap only on null sets. -/
theorem lintegral_stripMeasure_eq_tsum (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z, g z ∂stripMeasure = ∑' n : ℤ, ∫⁻ z in Icc (n : ℝ) (n + 1) ×ˢ Icc 0 1, g z := by
  have hU : (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 = ⋃ n : ℤ, Ico (n : ℝ) (n + 1) ×ˢ Icc 0 1 := by
    rw [← iUnion_prod_const, iUnion_Ico_intCast]
  rw [stripMeasure, hU, lintegral_iUnion (fun n ↦ measurableSet_Ico.prod measurableSet_Icc)
    (fun m n hmn ↦ ((pairwise_disjoint_Ico_intCast ℝ hmn).set_prod_left _ _))]
  refine tsum_congr fun n ↦ setLIntegral_congr ?_
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc (by rfl)

/-- For `0 < r < ∞`, the `r`-th power of the `L^r` seminorm of `f` on the strip `ℝ × [0, 1]` is
the sum of the `r`-th powers of its `L^r` seminorms on the windows `[n, n + 1] × [0, 1]`,
`n ∈ ℤ`. -/
theorem eLpNorm_stripMeasure_rpow_eq_tsum {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {f : ℝ × ℝ → ε} (hf : AEStronglyMeasurable f stripMeasure) {r : ℝ≥0∞} (hr : r ≠ 0)
    (hrt : r ≠ ∞) :
    eLpNorm f r stripMeasure ^ r.toReal =
      ∑' n : ℤ, eLpNorm f r (volume.restrict (Icc (n : ℝ) (n + 1) ×ˢ Icc 0 1)) ^ r.toReal := by
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr hrt
  have hw : ∀ n : ℤ, eLpNorm f r (volume.restrict (Icc (n : ℝ) (n + 1) ×ˢ Icc 0 1)) ^ r.toReal =
      ∫⁻ z in Icc (n : ℝ) (n + 1) ×ˢ Icc 0 1, ‖f z‖ₑ ^ r.toReal := fun n ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr hrt
      (hf.mono_measure (volume_restrict_prod_Icc_le_stripMeasure _)), ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr hrt hf, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one, lintegral_stripMeasure_eq_tsum]
  exact tsum_congr fun n ↦ (hw n).symm

/-- **From window bounds to a bound on the strip.** Let `1 ≤ p ≤ r < ∞`. If the `L^r` seminorm
of `f` on each window `W_n = [n, n + 1] × [0, 1]`, `n ∈ ℤ`, is at most `C` times the sum of the
`Lᵖ` seminorms of `g` on `W_{n - 1}`, `W_n` and `W_{n + 1}`, then
`‖f‖_{L^r(ℝ × [0, 1])} ≤ 3 C ‖g‖_{Lᵖ(ℝ × [0, 1])}`. The `L^r` seminorm on the strip is the
`ℓ^r` norm of the window seminorms; Minkowski's inequality in `ℓ^r` and the inclusion
`ℓᵖ ⊂ ℓ^r` of norm one give the bound. -/
theorem eLpNorm_stripMeasure_le_three_mul_of_forall_eLpNorm_le {ε ε' : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] [TopologicalSpace ε'] [ContinuousENorm ε'] {f : ℝ × ℝ → ε}
    {g : ℝ × ℝ → ε'} (hf : AEStronglyMeasurable f stripMeasure)
    (hg : AEStronglyMeasurable g stripMeasure) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hpr : p ≤ r)
    (hr : r ≠ ∞) {C : ℝ≥0∞}
    (h : ∀ n : ℤ, eLpNorm f r (volume.restrict (Icc (n : ℝ) (n + 1) ×ˢ Icc 0 1)) ≤
      C * (eLpNorm g p (volume.restrict (Icc ((n : ℝ) - 1) n ×ˢ Icc 0 1)) +
        eLpNorm g p (volume.restrict (Icc (n : ℝ) (n + 1) ×ˢ Icc 0 1)) +
        eLpNorm g p (volume.restrict (Icc ((n : ℝ) + 1) (n + 2) ×ˢ Icc 0 1)))) :
    eLpNorm f r stripMeasure ≤ 3 * C * eLpNorm g p stripMeasure := by
  have hr0 : r ≠ 0 := (one_pos.trans_le (hp.trans hpr)).ne'
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top hr hpr
  have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr (hp.trans hpr)
  have hpr' : p.toReal ≤ r.toReal := ENNReal.toReal_mono hr hpr
  have hp1 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  -- Both seminorms are the `ℓ^r` and `ℓᵖ` norms of the sequences of window seminorms.
  have hroot : ∀ {q : ℝ≥0∞} (x : ℝ≥0∞), q ≠ 0 → q ≠ ∞ → (x ^ q.toReal) ^ (1 / q.toReal) = x :=
    fun x hq hqt ↦ by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (ENNReal.toReal_pos hq hqt).ne',
        ENNReal.rpow_one]
  rw [← hroot (eLpNorm f r stripMeasure) hr0 hr, ← hroot (eLpNorm g p stripMeasure) hp0 hpt,
    eLpNorm_stripMeasure_rpow_eq_tsum hf hr0 hr, eLpNorm_stripMeasure_rpow_eq_tsum hg hp0 hpt]
  set b : ℤ → ℝ≥0∞ := fun n ↦ eLpNorm g p (volume.restrict (Icc (n : ℝ) (n + 1) ×ˢ Icc 0 1))
  have hb : ∀ n : ℤ, eLpNorm f r (volume.restrict (Icc (n : ℝ) (n + 1) ×ˢ Icc 0 1)) ≤
      C * (b (n + -1) + b n + b (n + 1)) := fun n ↦ by
    convert h n using 4 <;> simp [b] <;> ring_nf
  set N : (ℤ → ℝ≥0∞) → ℝ≥0∞ := fun c ↦ (∑' n, c n ^ r.toReal) ^ (1 / r.toReal)
  have hshift : ∀ m : ℤ, N (fun n ↦ b (n + m)) = N b := fun m ↦ by
    simp only [N]
    congr 1
    exact (Equiv.addRight m).tsum_eq (fun n ↦ b n ^ r.toReal)
  have hadd : ∀ c d : ℤ → ℝ≥0∞, N (c + d) ≤ N c + N d := fun c d ↦
    ENNReal.Lp_add_le_tsum c d hr1
  have hNmono : ∀ c d : ℤ → ℝ≥0∞, c ≤ d → N c ≤ N d := fun c d hcd ↦ by
    simp only [N]
    gcongr with n
    exact hcd n
  have hNmul : ∀ c : ℤ → ℝ≥0∞, N (fun n ↦ C * c n) = C * N c := fun c ↦ by
    simp only [N, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ r.toReal),
      ENNReal.tsum_mul_left]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hroot C hr0 hr]
  -- `ℓᵖ ⊂ ℓ^r` with norm one.
  have hlp : N b ≤ (∑' n, b n ^ p.toReal) ^ (1 / p.toReal) := by
    have h1 := ENNReal.tsum_rpow_le_rpow_tsum (fun n ↦ b n ^ p.toReal)
      (t := r.toReal / p.toReal) ((one_le_div hp1).2 hpr')
    simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp1.ne'] at h1
    calc N b ≤ ((∑' n, b n ^ p.toReal) ^ (r.toReal / p.toReal)) ^ (1 / r.toReal) := by
          simp only [N]; gcongr
      _ = _ := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
  calc N _ ≤ N (fun n ↦ C * ((fun n ↦ b (n + -1)) + b + fun n ↦ b (n + 1)) n) := hNmono _ _ hb
    _ = C * N ((fun n ↦ b (n + -1)) + b + fun n ↦ b (n + 1)) := hNmul _
    _ ≤ C * (N b + N b + N b) := by
        gcongr
        refine (hadd _ _).trans (add_le_add ((hadd _ _).trans ?_) (hshift 1).le)
        rw [hshift]
    _ = 3 * C * N b := by ring
    _ ≤ _ := by gcongr

end MeasureTheory

end
