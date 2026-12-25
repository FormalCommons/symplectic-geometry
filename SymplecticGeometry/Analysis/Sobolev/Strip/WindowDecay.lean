/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SymplecticGeometry.MeasureTheory.Function.LpSeminorm.Cover
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Weighted `Lᵖ` bounds on the strip from decaying window norms

On the strip `ℝ × [0, 1]`, with its measure `TauCeti.StripSobolev.stripMeasure`, this file turns
exponentially decaying bounds on the `Lᵖ` norms over the windows `[s, s + 1] × [0, 1]` into global
integrability, also after multiplication by an exponential weight of smaller rate.

## Main results

* `MeasureTheory.eLpNorm_exp_mul_norm_restrict_Icc_prod_le`: on a window `[s, s + 1] × t`, a
  weight `e^{κ(σ)}` with `κ σ ≤ δ |σ| + c` raises the `Lᵖ` norm by at most a factor
  `e^{δ |s| + |δ| + c}`.
* `TauCeti.StripSobolev.memLp_stripMeasure_of_eLpNorm_le_exp`: a continuous function whose window
  norms are at most `C₀ e^{-ε s}` for `s ≥ s₀` and `C₁ e^{ε s}` for `s ≤ s₁`, with `0 < ε` and
  `0 < p < ∞`, is in `Lᵖ` of the strip.
* `TauCeti.StripSobolev.memLp_jet_exp_smul_of_eLpNorm_le`: let `ζ` be `C¹` and `κ` be `C¹` with
  bounded derivative and `κ s ≤ δ |s| + c`. If the `Lᵖ` norms of `jet ζ` on the windows are at
  most `C₀ e^{-μ s}` for `s ≥ s₀` and `C₁ e^{μ s}` for `s ≤ s₁`, with `δ < μ` and `0 < p < ∞`,
  then the jet of `e^{κ(s)} ζ` is in `Lᵖ` of the strip.

## Proof

The two ends of the strip are covered by unit windows on which the norms decay geometrically, so
`MeasureTheory.memLp_restrict_of_subset_iUnion_of_eLpNorm_le_geometric` applies to each. The
compact middle part is covered by continuity (Tau Ceti's
`ContinuousOn.memLp_restrict_of_subset_isCompact`), and Tau Ceti's
`MeasureTheory.MemLp.restrict_of_subset_iUnion` glues the three parts.

The jet of `e^{κ(s)} ζ` is `e^{κ(s)} jet ζ` plus `e^{κ(s)} κ'(s) ζ` in the `s` slot
(`TauCeti.StripSobolev.jet_smul_fst`), so its norm is at most `(1 + L) e^{κ(s)} ‖jet ζ‖` when
`|κ'| ≤ L`. On the window at `s` the weight is at most `e^{δ |s| + |δ| + c}`, which turns bounds
of rate `μ` on `jet ζ` into bounds of rate `μ - δ` on the weighted norm.

The arguments are standard and follow no particular published source.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {β E : Type*} [MeasurableSpace β] [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- **A weight on a window.** On the window `[s, s + 1] × t`, a weight `e^{κ(σ)}` with
`κ σ ≤ δ |σ| + c` multiplies the `Lᵖ` norm of `g` by at most `e^{δ |s| + |δ| + c}`. -/
theorem eLpNorm_exp_mul_norm_restrict_Icc_prod_le {ν : Measure (ℝ × β)} {t : Set β}
    (ht : MeasurableSet t) {g : ℝ × β → E} {s : ℝ}
    (hg : AEStronglyMeasurable g (ν.restrict (Icc s (s + 1) ×ˢ t))) {κ : ℝ → ℝ}
    (hκ : Measurable κ) {δ c : ℝ} (hκle : ∀ σ, κ σ ≤ δ * |σ| + c) :
    eLpNorm (fun z ↦ Real.exp (κ z.1) * ‖g z‖) p (ν.restrict (Icc s (s + 1) ×ˢ t)) ≤
      ENNReal.ofReal (Real.exp (δ * |s| + |δ| + c)) *
        eLpNorm g p (ν.restrict (Icc s (s + 1) ×ˢ t)) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((Real.measurable_exp.comp (hκ.comp measurable_fst)).aestronglyMeasurable.mul hg.norm) ?_ p
  refine ae_restrict_of_forall_mem (measurableSet_Icc.prod ht) fun z hz ↦ ?_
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

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞}

/-- One end of the strip: a function whose norms on the windows `[x n, x n + 1] × [0, 1]` are at
most `C e^{k - ε n}`, with `0 < ε`, is in `Lᵖ` on any set that these windows cover. -/
private lemma memLp_restrict_of_eLpNorm_window_le {h : ℝ × ℝ → E} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {T : Set (ℝ × ℝ)} (hh : AEStronglyMeasurable h (volume.restrict T)) {x : ℕ → ℝ}
    (hT : T ⊆ ⋃ n, Icc (x n) (x n + 1) ×ˢ Icc 0 1) {ε C k : ℝ} (hε : 0 < ε)
    (hwin : ∀ n : ℕ, eLpNorm h p (volume.restrict (Icc (x n) (x n + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (C * Real.exp (k - ε * n))) :
    MemLp h p (volume.restrict T) := by
  refine memLp_restrict_of_subset_iUnion_of_eLpNorm_le_geometric hp0 hp hh hT
    (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_neg_of_pos hε)) (K := C * Real.exp k)
    fun n ↦ (hwin n).trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_natCast_mul, mul_assoc, mul_neg, mul_comm ε]

/-- **`Lᵖ` on the strip from exponentially decaying window norms.** A continuous function whose
`Lᵖ` norms on the windows `[s, s + 1] × [0, 1]` are at most `C₀ e^{-ε s}` for `s ≥ s₀` and at most
`C₁ e^{ε s}` for `s ≤ s₁`, with `0 < ε`, is in `Lᵖ` of the strip, for `0 < p < ∞`. -/
theorem memLp_stripMeasure_of_eLpNorm_le_exp (hp0 : p ≠ 0) (hp : p ≠ ∞) {h : ℝ × ℝ → E}
    (hh : Continuous h) {ε s₀ s₁ C₀ C₁ : ℝ} (hε : 0 < ε)
    (htop : ∀ s ≥ s₀, eLpNorm h p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (C₀ * Real.exp (-ε * s)))
    (hbot : ∀ s ≤ s₁, eLpNorm h p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (C₁ * Real.exp (ε * s))) :
    MemLp h p stripMeasure := by
  have hA : MemLp h p (volume.restrict (Ici s₀ ×ˢ Icc 0 1)) := by
    refine memLp_restrict_of_eLpNorm_window_le (x := fun n ↦ s₀ + n) (k := -ε * s₀) hp0 hp
      hh.aestronglyMeasurable ?_ hε fun n ↦
        (htop _ (le_add_of_nonneg_right n.cast_nonneg)).trans_eq (by ring_nf)
    rintro z ⟨hz1, hz2⟩
    have hz : 0 ≤ z.1 - s₀ := sub_nonneg.2 hz1
    refine mem_iUnion.2 ⟨⌊z.1 - s₀⌋₊, ⟨?_, ?_⟩, hz2⟩
    · linarith [Nat.floor_le hz]
    · linarith [Nat.lt_floor_add_one (z.1 - s₀)]
  have hB : MemLp h p (volume.restrict (Iic s₁ ×ˢ Icc 0 1)) := by
    refine memLp_restrict_of_eLpNorm_window_le (x := fun n ↦ s₁ - n - 1) (k := ε * (s₁ - 1))
      hp0 hp hh.aestronglyMeasurable ?_ hε fun n ↦
        (hbot _ (by linarith [n.cast_nonneg (α := ℝ)])).trans_eq (by ring_nf)
    rintro z ⟨hz1, hz2⟩
    have hz : 0 ≤ s₁ - z.1 := sub_nonneg.2 hz1
    refine mem_iUnion.2 ⟨⌊s₁ - z.1⌋₊, ⟨?_, ?_⟩, hz2⟩
    · linarith [Nat.lt_floor_add_one (s₁ - z.1)]
    · linarith [Nat.floor_le hz]
  have hM : MemLp h p (volume.restrict (Icc s₁ s₀ ×ˢ Icc 0 1)) :=
    hh.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      (measurableSet_Icc.prod measurableSet_Icc) subset_rfl p
  refine MemLp.restrict_of_subset_iUnion
    (t := ![Iic s₁ ×ˢ Icc 0 1, Icc s₁ s₀ ×ˢ Icc 0 1, Ici s₀ ×ˢ Icc 0 1]) ?_ ?_
  · rintro z ⟨-, hz2⟩
    rcases le_total z.1 s₁ with h1 | h1
    · exact mem_iUnion.2 ⟨0, h1, hz2⟩
    rcases le_total z.1 s₀ with h2 | h2
    · exact mem_iUnion.2 ⟨1, ⟨h1, h2⟩, hz2⟩
    · exact mem_iUnion.2 ⟨2, h2, hz2⟩
  · intro i
    fin_cases i
    exacts [hB, hM, hA]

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
  have hjc : Continuous (jet ζ) := continuous_jet hζ
  have hκc : Continuous κ := hκ.continuous
  have hwin (s : ℝ) := eLpNorm_exp_mul_norm_restrict_Icc_prod_le (p := p) (s := s)
    (ν := volume) (t := Icc (0 : ℝ) 1)
    measurableSet_Icc hjc.aestronglyMeasurable hκc.measurable hκle
  -- The weighted norm `e^{κ(s)} ‖jet ζ‖` has window bounds of rate `μ - δ`.
  have hstrip : MemLp (fun z ↦ Real.exp (κ z.1) * ‖jet ζ z‖) p stripMeasure := by
    refine memLp_stripMeasure_of_eLpNorm_le_exp hp0 hp
      ((Real.continuous_exp.comp (hκc.comp continuous_fst)).mul hjc.norm) (sub_pos.2 hδμ)
      (s₀ := max s₀ 0) (s₁ := min s₁ 0) (C₀ := C₀ * Real.exp (|δ| + c))
      (C₁ := C₁ * Real.exp (|δ| + c)) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · refine (hwin s).trans ((mul_le_mul_right (htop s (le_of_max_le_left hs)) _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, abs_of_nonneg (le_of_max_le_right hs)]
      congr 1
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      ring_nf
    · refine (hwin s).trans ((mul_le_mul_right (hbot s (le_min_iff.1 hs).1) _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, abs_of_nonpos (le_min_iff.1 hs).2]
      congr 1
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      ring_nf
  -- The pointwise bound on the jet of the weighted section.
  have hd : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ Real.exp (κ z.1) • ζ z :=
    (Real.contDiff_exp.comp (hκ.comp contDiff_fst)).smul hζ
  refine hstrip.of_le_mul (c := 1 + L) (continuous_jet hd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_jet_exp_smul_le ((hκ.differentiable one_ne_zero) z.1)
    ((hζ.differentiable one_ne_zero) z) (hκ' z.1)

end TauCeti.StripSobolev

end
