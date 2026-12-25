/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Weighted `Lᵖ` bounds on the strip from decaying window norms

A function whose `Lᵖ` norms on the pieces of a countable cover decay geometrically lies in `Lᵖ`.
On the strip `ℝ × [0, 1]`, with its measure `TauCeti.StripSobolev.stripMeasure`, this turns
exponentially decaying bounds on the windows `[s, s + 1] × [0, 1]` into global integrability, also
after multiplication by an exponential weight of smaller rate.

## Main results

* `MeasureTheory.memLp_restrict_of_subset_iUnion_of_eLpNorm_le_geometric`: if a set is covered by
  sets `S n` on which the `Lᵖ` norm of `f` is at most `K rⁿ`, with `0 ≤ r < 1` and `0 < p < ∞`,
  then `f` is in `Lᵖ` on that set.
* `TauCeti.StripSobolev.memLp_jet_exp_smul_of_eLpNorm_le`: let `ζ` be `C¹` and `κ` be `C¹` with
  bounded derivative and `κ s ≤ δ |s| + c`. If the `Lᵖ` norms of `jet ζ` on the windows
  `[s, s + 1] × [0, 1]` are at most `C₀ e^{-μ s}` for `s ≥ s₀` and `C₁ e^{μ s}` for `s ≤ s₁`, with
  `δ < μ` and `0 < p < ∞`, then the jet of `e^{κ(s)} ζ` is in `Lᵖ` of the strip.

## Proof

The jet of `e^{κ(s)} ζ` is `e^{κ(s)} jet ζ` plus `e^{κ(s)} κ'(s) ζ` in the `s` slot
(`TauCeti.StripSobolev.jet_smul_fst`), so its norm is at most `(1 + L) e^{κ(s)} ‖jet ζ‖` when
`|κ'| ≤ L`. On the window at `s` the weight is at most `e^{δ |s| + |δ| + c}`, so the windows beyond
`max s₀ 0` and below `min s₁ 0` contribute geometric series of ratio `e^{-(μ - δ)}`, and the
compact middle part is covered by continuity. Tau Ceti's
`MeasureTheory.MemLp.restrict_of_subset_iUnion` glues the three parts.

The summation over the cover takes the steps of Tau Ceti's `TauCeti.lintegral_le_of_shells`
(monotonicity in the set, `MeasureTheory.lintegral_iUnion_le`, a geometric series), for a cover
of a set rather than of the support and with the bounds on `Lᵖ` norms rather than on integrals.
The arguments are standard and follow no particular published source.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}

/-- **`Lᵖ` from geometrically decaying norms on a cover.** If `T ⊆ ⋃ n, S n`, `f` is almost
everywhere strongly measurable on `T`, and the `Lᵖ` norm of `f` on `S n` is at most `K rⁿ` with
`0 ≤ r < 1`, then `f` is in `Lᵖ` on `T`, for `0 < p < ∞`. -/
theorem memLp_restrict_of_subset_iUnion_of_eLpNorm_le_geometric {f : α → E} {T : Set α}
    {S : ℕ → Set α} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hf : AEStronglyMeasurable f (μ.restrict T))
    (hT : T ⊆ ⋃ n, S n) {K r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n, eLpNorm f p (μ.restrict (S n)) ≤ ENNReal.ofReal (K * r ^ n)) :
    MemLp f p (μ.restrict T) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp hf]
  have hTS : T ⊆ ⋃ n, T ∩ S n := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hT hx)
    exact mem_iUnion.2 ⟨n, hx, hn⟩
  calc ∫⁻ x in T, ‖f x‖ₑ ^ p.toReal ∂μ ≤ ∫⁻ x in ⋃ n, T ∩ S n, ‖f x‖ₑ ^ p.toReal ∂μ :=
        lintegral_mono_set hTS
    _ ≤ ∑' n, ∫⁻ x in T ∩ S n, ‖f x‖ₑ ^ p.toReal ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal K ^ p.toReal * (ENNReal.ofReal r ^ p.toReal) ^ n := by
        refine tsum_le_tsum fun n ↦ ?_
        have hfn : AEStronglyMeasurable f (μ.restrict (T ∩ S n)) :=
          hf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
        have hle : eLpNorm f p (μ.restrict (T ∩ S n)) ≤
            ENNReal.ofReal K * ENNReal.ofReal r ^ n := by
          refine (eLpNorm_mono_measure f (Measure.restrict_mono inter_subset_right le_rfl)).trans
            ((h n).trans_eq ?_)
          rw [← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul' (pow_nonneg hr0 n)]
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hfn] at hle
        calc ∫⁻ x in T ∩ S n, ‖f x‖ₑ ^ p.toReal ∂μ
            = ((∫⁻ x in T ∩ S n, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)) ^ p.toReal := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
          _ ≤ (ENNReal.ofReal K * ENNReal.ofReal r ^ n) ^ p.toReal := by gcongr
          _ = _ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_natCast,
                ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm p.toReal]
    _ = ENNReal.ofReal K ^ p.toReal * (1 - ENNReal.ofReal r ^ p.toReal)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ∞ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top) ?_
        refine ENNReal.inv_lt_top.2 (tsub_pos_of_lt ?_)
        exact ENNReal.rpow_lt_one (ENNReal.ofReal_lt_one.2 hr1) hq
/-- **A weight on a window.** On the window `[s, s + 1] × [0, 1]`, a weight `e^{κ(σ)}` with
`κ σ ≤ δ |σ| + c` multiplies the `Lᵖ` norm of `g` by at most `e^{δ |s| + |δ| + c}`. -/
theorem eLpNorm_exp_mul_norm_restrict_Icc_prod_le {g : ℝ × ℝ → E} {s : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1))) {κ : ℝ → ℝ}
    (hκ : Continuous κ) {δ c : ℝ} (hκle : ∀ σ, κ σ ≤ δ * |σ| + c) :
    eLpNorm (fun z ↦ Real.exp (κ z.1) * ‖g z‖) p
        (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Real.exp (δ * |s| + |δ| + c)) *
        eLpNorm g p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((Real.continuous_exp.comp (hκ.comp continuous_fst)).aestronglyMeasurable.mul hg.norm) ?_ p
  refine ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  gcongr
  refine (hκle z.1).trans ?_
  have h1 : |z.1 - s| ≤ 1 := abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have h2 : δ * |z.1| - δ * |s| ≤ |δ| := by
    calc δ * |z.1| - δ * |s| = δ * (|z.1| - |s|) := by ring
      _ ≤ |δ * (|z.1| - |s|)| := le_abs_self _
      _ = |δ| * |(|z.1| - |s|)| := abs_mul _ _
      _ ≤ |δ| * 1 := by gcongr; exact (abs_abs_sub_abs_le_abs_sub _ _).trans h1
      _ = |δ| := mul_one _
  linarith

end MeasureTheory

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- **The jet of an exponentially weighted section.** If `κ` is differentiable at `z.1` with
`|κ'(z.1)| ≤ L` and `ζ` is differentiable at `z`, then the jet of `w ↦ e^{κ(w.1)} ζ w` at `z` has
norm at most `(1 + L) e^{κ(z.1)} ‖jet ζ z‖`. -/
theorem norm_jet_exp_smul_le {κ : ℝ → ℝ} {ζ : ℝ × ℝ → V} {z : ℝ × ℝ} {L : ℝ}
    (hκ : DifferentiableAt ℝ κ z.1) (hζ : DifferentiableAt ℝ ζ z) (hL : |deriv κ z.1| ≤ L) :
    ‖jet (fun w ↦ Real.exp (κ w.1) • ζ w) z‖ ≤ (1 + L) * (Real.exp (κ z.1) * ‖jet ζ z‖) := by
  have hv : ‖((0 : V), (Real.exp (κ z.1) * deriv κ z.1) • ζ z, (0 : V))‖ =
      Real.exp (κ z.1) * |deriv κ z.1| * ‖ζ z‖ := by
    have ha : 0 ≤ Real.exp (κ z.1) * |deriv κ z.1| * ‖ζ z‖ := by positivity
    simp only [Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    rw [max_eq_left ha, max_eq_right ha]
  have h0 : Real.exp (κ z.1) * |deriv κ z.1| * ‖ζ z‖ ≤ L * (Real.exp (κ z.1) * ‖jet ζ z‖) := by
    rw [mul_comm (Real.exp _), mul_assoc]
    exact mul_le_mul hL (by gcongr; exact norm_le_norm_jet ζ z) (by positivity)
      ((abs_nonneg _).trans hL)
  rw [jet_smul_fst hκ.hasDerivAt.exp hζ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hv]
  linarith

/-- **Weighted `Lᵖ` integrability from exponentially decaying window bounds.** Let `ζ` be `C¹`
on `ℝ × ℝ`, and `κ` be `C¹` with `|κ'| ≤ L` and `κ s ≤ δ |s| + c`, where `δ < μ`. If the `Lᵖ`
norms of `jet ζ` on the windows `[s, s + 1] × [0, 1]` are at most `C₀ e^{-μ s}` for `s ≥ s₀` and at
most `C₁ e^{μ s}` for `s ≤ s₁`, then the jet of `e^{κ(s)} ζ` is in `Lᵖ` of the strip, for
`0 < p < ∞`. -/
theorem memLp_jet_exp_smul_of_eLpNorm_le (hp0 : p ≠ 0) (hp : p ≠ ∞) {ζ : ℝ × ℝ → V}
    (hζ : ContDiff ℝ 1 ζ) {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) {L : ℝ}
    (hκ' : ∀ s, |deriv κ s| ≤ L) {δ μ c : ℝ} (hδμ : δ < μ) (hκle : ∀ s, κ s ≤ δ * |s| + c)
    {s₀ s₁ C₀ C₁ : ℝ}
    (htop : ∀ s ≥ s₀, eLpNorm (jet ζ) p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (C₀ * Real.exp (-μ * s)))
    (hbot : ∀ s ≤ s₁, eLpNorm (jet ζ) p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (C₁ * Real.exp (μ * s))) :
    MemLp (jet fun z ↦ Real.exp (κ z.1) • ζ z) p stripMeasure := by
  set h : ℝ × ℝ → ℝ := fun z ↦ Real.exp (κ z.1) * ‖jet ζ z‖ with hh
  have hjc : Continuous (jet ζ) := continuous_jet hζ
  have hκc : Continuous κ := hκ.continuous
  have hhc : Continuous h :=
    (Real.continuous_exp.comp (hκc.comp continuous_fst)).mul hjc.norm
  have hwin (s : ℝ) := eLpNorm_exp_mul_norm_restrict_Icc_prod_le (p := p) (s := s)
    hjc.aestronglyMeasurable hκc hκle
  set ε := μ - δ
  have hε0 : 0 < ε := sub_pos.2 hδμ
  have hr0 : 0 ≤ Real.exp (-ε) := (Real.exp_pos _).le
  have hr1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hε0)
  set a := max s₀ 0
  set b := min s₁ 0
  -- The end `s ≥ a`.
  have hA : MemLp h p (volume.restrict (Ici a ×ˢ Icc 0 1)) := by
    refine memLp_restrict_of_subset_iUnion_of_eLpNorm_le_geometric
      (S := fun n : ℕ ↦ Icc (a + n) (a + n + 1) ×ˢ Icc 0 1) hp0 hp hhc.aestronglyMeasurable
      ?_ hr0 hr1 (K := C₀ * Real.exp (|δ| + c - ε * a)) fun n ↦ ?_
    · rintro z ⟨hz1, hz2⟩
      have hz : 0 ≤ z.1 - a := sub_nonneg.2 hz1
      refine mem_iUnion.2 ⟨⌊z.1 - a⌋₊, ⟨?_, ?_⟩, hz2⟩
      · linarith [Nat.floor_le hz]
      · linarith [Nat.lt_floor_add_one (z.1 - a)]
    · have hs : 0 ≤ a + n := by positivity
      refine (hwin (a + n)).trans ?_
      refine (mul_le_mul_right (htop _ (le_add_of_le_of_nonneg (le_max_left _ _)
        n.cast_nonneg)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, abs_of_nonneg hs, ← Real.exp_natCast_mul]
      congr 1
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      simp only [ε, a]
      ring
  -- The end `s ≤ b`.
  have hB : MemLp h p (volume.restrict (Iic b ×ˢ Icc 0 1)) := by
    refine memLp_restrict_of_subset_iUnion_of_eLpNorm_le_geometric
      (S := fun n : ℕ ↦ Icc (b - n - 1) (b - n - 1 + 1) ×ˢ Icc 0 1) hp0 hp
      hhc.aestronglyMeasurable ?_ hr0 hr1 (K := C₁ * Real.exp (|δ| + c + ε * (b - 1)))
      fun n ↦ ?_
    · rintro z ⟨hz1, hz2⟩
      have hz : 0 ≤ b - z.1 := sub_nonneg.2 hz1
      refine mem_iUnion.2 ⟨⌊b - z.1⌋₊, ⟨?_, ?_⟩, hz2⟩
      · linarith [Nat.lt_floor_add_one (b - z.1)]
      · linarith [Nat.floor_le hz]
    · have hs : b - n - 1 ≤ 0 := by
        have : b ≤ 0 := min_le_right _ _
        linarith [n.cast_nonneg (α := ℝ)]
      refine (hwin (b - n - 1)).trans ?_
      refine (mul_le_mul_right (hbot _ (by
        have : b ≤ s₁ := min_le_left _ _
        linarith [n.cast_nonneg (α := ℝ)])) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, abs_of_nonpos hs, ← Real.exp_natCast_mul]
      congr 1
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      simp only [ε, b]
      ring
  -- The compact middle part.
  have hM : MemLp h p (volume.restrict (Icc b a ×ˢ Icc 0 1)) := by
    have hK : IsCompact (Icc b a ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have : IsFiniteMeasure (volume.restrict (Icc b a ×ˢ Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hhc.continuousOn
    exact MemLp.of_bound hhc.aestronglyMeasurable B
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) hB)
  have hstrip : MemLp h p stripMeasure := by
    refine MemLp.restrict_of_subset_iUnion
      (t := ![Iic b ×ˢ Icc 0 1, Icc b a ×ˢ Icc 0 1, Ici a ×ˢ Icc 0 1]) ?_ ?_
    · rintro z ⟨-, hz2⟩
      rcases le_total z.1 b with h1 | h1
      · exact mem_iUnion.2 ⟨0, h1, hz2⟩
      rcases le_total z.1 a with h2 | h2
      · exact mem_iUnion.2 ⟨1, ⟨h1, h2⟩, hz2⟩
      · exact mem_iUnion.2 ⟨2, h2, hz2⟩
    · intro i
      fin_cases i
      exacts [hB, hM, hA]
  -- The pointwise bound on the jet of the weighted section.
  -- The pointwise bound on the jet of the weighted section.
  have hd : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ Real.exp (κ z.1) • ζ z :=
    (Real.contDiff_exp.comp (hκ.comp contDiff_fst)).smul hζ
  refine hstrip.of_le_mul (c := 1 + L) (continuous_jet hd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [hh, Real.norm_of_nonneg (by positivity)]
  exact norm_jet_exp_smul_le ((hκ.differentiable one_ne_zero) z.1)
    ((hζ.differentiable one_ne_zero) z) (hκ' z.1)

end TauCeti.StripSobolev

end
