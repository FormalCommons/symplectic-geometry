/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Window
import SymplecticGeometry.Topology.Compactness.Periodic
import TauCeti.Analysis.Sobolev.Cylinder.Morrey
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# The Sobolev embedding on unit windows of the cylinder

Sections of the trivial bundle with fibre `V` over the cylinder `ℝ × ℝ/ℤ` are maps
`ξ : ℝ × ℝ → V` of period one in `t`, and `TauCeti.StripSobolev.jet ξ = (ξ, ∂ₛξ, ∂ₜξ)` is their
jet. The cylinder has dimension two, so `W^{1,2}` embeds in every `L^q` with `q < ∞`, locally.
This file proves the window form of that embedding, and the exponential window bounds that it
gives.

## Main results

* `TauCeti.CylinderSobolev.eLpNorm_restrict_ball_le_three_mul_of_periodic`: the `Lᵖ` norm on a
  ball of radius one of a function of period one in `t` is at most three times its `Lᵖ` norm on a
  window of width two.
* `TauCeti.CylinderSobolev.eLpNorm_restrict_ball_le_three_mul_add_of_periodic`: the same norm on
  the ball of radius one about the centre of `W_s` is at most three times the sum of its `Lᵖ`
  norms on `W_{s - 1}`, `W_s` and `W_{s + 1}`, where `W_r = [r, r + 1] × [0, 1]`.
* `TauCeti.CylinderSobolev.eLpNorm_restrict_ball_le_three_mul_eLpNorm_add_eLpNorm_of_periodic`: the
  same norm on the ball of radius one about `z` is at most three times the sum of its `Lᵖ` norms
  on `W_{z.1 - 1}` and `W_{z.1}`.
* `TauCeti.CylinderSobolev.exists_eLpNorm_le_mul_eLpNorm_jet_restrict_ball`: for `1 ≤ q < ∞`,
  `‖ξ‖_{L^q([s, s + 1] × [0, 1])} ≤ C ‖jet ξ‖_{L²(B)}` for every `C¹` map `ξ`, periodic or not,
  where `B` is the ball of radius one about the centre of the window.
* `TauCeti.CylinderSobolev.exists_eLpNorm_le_mul_add_eLpNorm_jet`: for `1 ≤ q < ∞` and `ξ` of
  period one in `t`, `‖ξ‖_{L^q(W_s)} ≤ C (‖jet ξ‖_{L²(W_{s - 1})} + ‖jet ξ‖_{L²(W_s)} +
  ‖jet ξ‖_{L²(W_{s + 1})})`, where `W_r = [r, r + 1] × [0, 1]`.
* `TauCeti.CylinderSobolev.exists_eLpNorm_le_mul_exp_of_eLpNorm_jet_le`: bounds
  `‖jet ξ‖_{L²(W_r)} ≤ A e^{l r}` give bounds `‖ξ‖_{L^q(W_s)} ≤ C e^{l s}`.
* `TauCeti.CylinderSobolev.exists_enorm_le_mul_add_eLpNorm_jet`: for `2 < p < ∞` and `ξ` of
  period one in `t`, `‖ξ z‖ ≤ K (‖jet ξ‖_{Lᵖ(W_{z.1 - 1})} + ‖jet ξ‖_{Lᵖ(W_{z.1})})`.
* `TauCeti.CylinderSobolev.exists_norm_le_mul_exp_of_eLpNorm_jet_le`: for `2 < p < ∞`, bounds
  `‖jet ξ‖_{Lᵖ(W_r)} ≤ A e^{l r}` give pointwise bounds `‖ξ (s, t)‖ ≤ C e^{l s}`.

## Proof

Multiply `ξ` by the translate of a fixed bump function that is `1` on the square
`[s, s + 1] × [0, 1]` and vanishes outside the ball `U` of radius one about its centre. The
Gagliardo–Nirenberg–Sobolev inequality (`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`), with
`p = 2q / (q + 1) < 2` and Sobolev conjugate `2q`, bounds the `L^{2q}` norm of the product by the
`Lᵖ` norm of its derivative; the Leibniz rule (`TauCeti.eLpNorm_fderiv_le_of_eqOn_smul`) bounds
this by the `Lᵖ(U)` norm of `jet ξ`, and Hölder's inequality by its `L²(U)` norm. On the window
itself, `L^q` is bounded by `L^{2q}` since the window has measure one. This local step follows
Tau Ceti's `TauCeti.CylinderSobolev.exists_enorm_le_mul_eLpNorm_jet_restrict_ball`, with
Gagliardo–Nirenberg–Sobolev in place of Morrey; its cut-off step has the shape of Tau Ceti's
`TauCeti.Manifold.exists_mem_nhds_eLpNorm_restrict_le_mul_eLpNorm_mgradient_add`. For `ξ` of
period one in `t`, the ball `U` lies in three periods of a window of width two
(`TauCeti.CylinderSobolev.setLIntegral_ball_le_three_mul_setLIntegral_Ioo_prod_of_periodic`, taken
to `Lᵖ` norms by `TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le`), which the three unit windows
cover (`MeasureTheory.eLpNorm_restrict_le_sum_of_subset_iUnion`). For the exponential bounds, the
windows near a compact interval are handled by
`MeasureTheory.exists_eLpNorm_le_mul_exp_of_setLIntegral_rpow_le`, applied to `jet ξ`.

The pointwise bounds, for `p > 2`, follow the proof of Tau Ceti's private
`TauCeti.CylinderSobolev.exists_enorm_rpow_le_setLIntegral_jet`: Morrey's estimate on the unit ball
about `z`, which lies in three periods of the window `(z.1 - 1, z.1 + 1) × [0, 1]`; that window is
covered by the two unit windows `W_{z.1 - 1}` and `W_{z.1}`. For the exponential bounds, `ξ` is
bounded on the band over a compact interval, by continuity and periodicity.

## References

* L. C. Evans, *Partial Differential Equations*, §5.6.1, on the Gagliardo–Nirenberg–Sobolev
  inequality.
* L. C. Evans, *Partial Differential Equations*, §5.6.2, Theorem 4, on Morrey's inequality.
-/

public section

namespace TauCeti.CylinderSobolev

open MeasureTheory Metric Set Module
open StripSobolev (jet continuous_jet eLpNorm_le_eLpNorm_jet eLpNorm_fderiv_le_two_mul_eLpNorm_jet)
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **`Lᵖ` norms over unit balls of the cylinder and windows.** For `1 ≤ p < ∞`, the `Lᵖ` norm
over the ball of radius one about `z` of a function of period one in `t` that is a.e. strongly
measurable on that ball is at most three times its `Lᵖ` norm on the window
`(z.1 - 1, z.1 + 1) × [0, 1]`. -/
theorem eLpNorm_restrict_ball_le_three_mul_of_periodic {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} {z : ℝ × ℝ} (hf : AEStronglyMeasurable f (volume.restrict (ball z 1)))
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {p : ℝ≥0} (hp : 1 ≤ p) :
    eLpNorm f p (volume.restrict (ball z 1)) ≤
      3 * eLpNorm f p (volume.restrict (Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1)) := by
  have h3 : (3 : ℝ≥0∞) ≤ ENNReal.ofReal (3 ^ (p : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal
      (Real.self_le_rpow_of_one_le (by norm_num) (by exact_mod_cast hp))
  simpa using TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le (c := 3) (by norm_num)
    ENNReal.coe_ne_top hf (w := f)
    ((setLIntegral_ball_le_three_mul_setLIntegral_Ioo_prod_of_periodic
      (fun s t ↦ by rw [hper]) z).trans (by gcongr; simpa using h3))

/-- **`Lᵖ` norms over unit balls of the cylinder and unit windows.** For `1 ≤ p < ∞`, the `Lᵖ`
norm over the ball of radius one about the centre `(s + 1 / 2, 1 / 2)` of the window
`W_s = [s, s + 1] × [0, 1]` of a function of period one in `t` that is a.e. strongly measurable
on that ball is at most three times the sum of its `Lᵖ` norms on `W_{s - 1}`, `W_s` and
`W_{s + 1}`. -/
theorem eLpNorm_restrict_ball_le_three_mul_add_of_periodic {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} {s : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (ball (s + 1 / 2, 1 / 2) 1)))
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {p : ℝ≥0} (hp : 1 ≤ p) :
    eLpNorm f p (volume.restrict (ball (s + 1 / 2, 1 / 2) 1)) ≤
      3 * (eLpNorm f p (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) +
        eLpNorm f p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) +
        eLpNorm f p (volume.restrict (Icc (s + 1) (s + 2) ×ˢ Icc 0 1))) := by
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  set w : Fin 3 → Set (ℝ × ℝ) :=
    ![Icc (s - 1) s ×ˢ Icc 0 1, Icc s (s + 1) ×ˢ Icc 0 1, Icc (s + 1) (s + 2) ×ˢ Icc 0 1]
  have hcover : Ioo (s + 1 / 2 - 1) (s + 1 / 2 + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ ⋃ i, w i := by
    rintro ⟨a, b⟩ ⟨⟨h₁, h₂⟩, hb⟩
    rw [mem_iUnion]
    rcases le_total a s with h | h
    · exact ⟨0, ⟨by linarith, h⟩, hb⟩
    rcases le_total a (s + 1) with h' | h'
    · exact ⟨1, ⟨h, h'⟩, hb⟩
    · exact ⟨2, ⟨h', by linarith⟩, hb⟩
  calc eLpNorm f p (volume.restrict (ball (s + 1 / 2, 1 / 2) 1))
      ≤ 3 * ∑ i, eLpNorm f p (volume.restrict (w i)) :=
        (eLpNorm_restrict_ball_le_three_mul_of_periodic hf hper hp).trans
          (by gcongr; exact eLpNorm_restrict_le_sum_of_subset_iUnion _ hp' hcover)
    _ = _ := by
        rw [Fin.sum_univ_three]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]

/-- **`Lᵖ` norms over unit balls of the cylinder and two unit windows.** For `1 ≤ p < ∞`, the
`Lᵖ` norm over the ball of radius one about `z` of a function of period one in `t` that is a.e.
strongly measurable on that ball is at most three times the sum of its `Lᵖ` norms on
`W_{z.1 - 1}` and `W_{z.1}`, where `W_r = [r, r + 1] × [0, 1]`. -/
theorem eLpNorm_restrict_ball_le_three_mul_eLpNorm_add_eLpNorm_of_periodic {E : Type*}
    [NormedAddCommGroup E] {f : ℝ × ℝ → E} {z : ℝ × ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (ball z 1)))
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {p : ℝ≥0} (hp : 1 ≤ p) :
    eLpNorm f p (volume.restrict (ball z 1)) ≤
      3 * (eLpNorm f p (volume.restrict (Icc (z.1 - 1) z.1 ×ˢ Icc 0 1)) +
        eLpNorm f p (volume.restrict (Icc z.1 (z.1 + 1) ×ˢ Icc 0 1))) := by
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  set w : Fin 2 → Set (ℝ × ℝ) := ![Icc (z.1 - 1) z.1 ×ˢ Icc 0 1, Icc z.1 (z.1 + 1) ×ˢ Icc 0 1]
  have hcover : Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ ⋃ i, w i := by
    rintro ⟨a, b⟩ ⟨⟨ha₁, ha₂⟩, hb⟩
    rw [mem_iUnion]
    rcases le_total a z.1 with h | h
    · exact ⟨0, ⟨ha₁.le, h⟩, hb⟩
    · exact ⟨1, ⟨h, ha₂.le⟩, hb⟩
  calc eLpNorm f p (volume.restrict (ball z 1))
      ≤ 3 * ∑ i, eLpNorm f p (volume.restrict (w i)) :=
        (eLpNorm_restrict_ball_le_three_mul_of_periodic hf hper hp).trans
          (by gcongr; exact eLpNorm_restrict_le_sum_of_subset_iUnion _ hp' hcover)
    _ = _ := by
        rw [Fin.sum_univ_two]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **The Sobolev embedding on unit windows, local form.** For `1 ≤ q < ∞` there is a constant
`C` such that every `C¹` map `ξ : ℝ × ℝ → V` satisfies, for every `s`,
`‖ξ‖_{L^q([s, s + 1] × [0, 1])} ≤ C ‖jet ξ‖_{L²(B)}`, where `B` is the ball of radius one about
the centre `(s + 1 / 2, 1 / 2)` of the window. -/
theorem exists_eLpNorm_le_mul_eLpNorm_jet_restrict_ball [FiniteDimensional ℝ V] {q : ℝ≥0}
    (hq : 1 ≤ q) :
    ∃ C : ℝ≥0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ 1 ξ → ∀ s : ℝ,
      eLpNorm ξ q (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
        C * eLpNorm (jet ξ) 2 (volume.restrict (ball (s + 1 / 2, 1 / 2) 1)) := by
  -- The exponents: `p = 2q / (q + 1)` has Sobolev conjugate `2q` in dimension two.
  set p : ℝ≥0 := 2 * q / (q + 1)
  have hpR : (p : ℝ) = 2 * q / (q + 1) := by simp [p]
  have hp1 : 1 ≤ p := by
    rw [← NNReal.coe_le_coe, hpR, NNReal.coe_one, le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hp2 : (p : ℝ) ≤ 2 := by
    rw [hpR, div_le_iff₀ (by positivity)]
    linarith
  have hfin : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hp' : ((2 * q : ℝ≥0) : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ (ℝ × ℝ) : ℝ)⁻¹ := by
    rw [hfin, hpR]
    push_cast
    field_simp
    ring
  -- A fixed bump function, `1` on the closed ball of radius `1 / 2` about `0` and supported in
  -- the ball of radius `3 / 4`.
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := (φ.contDiff (n := 1).continuous_fderiv one_ne_zero)
    |>.bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
  set K := SNormLESNormFDerivOfEqConst V (volume : Measure (ℝ × ℝ)) p
  set W := volume (ball (0 : ℝ × ℝ) 1) ^ (1 / (p : ℝ) - 1 / 2)
  have hW : W ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) hp2)) measure_ball_lt_top.ne
  refine ⟨K * (2 + B.toNNReal) * W.toNNReal, fun {ξ} hξ s ↦ ?_⟩
  set c : ℝ × ℝ := (s + 1 / 2, 1 / 2)
  set ψ : ℝ × ℝ → ℝ := fun x ↦ φ (x - c)
  set v : ℝ × ℝ → V := fun x ↦ ψ x • ξ x
  have hψ : ContDiff ℝ 1 ψ := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hv : ContDiff ℝ 1 v := hψ.smul hξ
  have hψs : tsupport ψ ⊆ closedBall c (3 / 4) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    have hx' : x - c ∈ Function.support φ := hx
    rw [φ.support_eq, mem_ball_zero_iff] at hx'
    exact (mem_closedBall_iff_norm.2 hx'.le)
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (3 / 4))
      (subset_closure.trans hψs)
  have hvc : HasCompactSupport v := hψc.smul_right
  set U := ball c 1
  have hvU : tsupport v ⊆ U := (tsupport_smul_subset_left ψ ξ).trans
    (hψs.trans (closedBall_subset_ball (by norm_num)))
  set Wd := Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1
  -- On the window, `ψ = 1`, so `v = ξ`.
  have hvξ : ξ =ᵐ[volume.restrict Wd] v := by
    refine ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun x hx ↦ ?_
    have hx' : x - c ∈ closedBall (0 : ℝ × ℝ) φ.rIn := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hx
      exact max_le (abs_le.2 ⟨by simp [c, φ]; linarith, by simp [c, φ]; linarith⟩)
        (abs_le.2 ⟨by simp [c, φ]; linarith, by simp [c, φ]; linarith⟩)
    simp only [v, ψ, φ.one_of_mem_closedBall hx', one_smul]
  have hjet := continuous_jet hξ
  have hderiv : eLpNorm (fderiv ℝ v) p volume ≤
      (2 + B.toNNReal) * eLpNorm (jet ξ) p (volume.restrict U) := by
    rw [← eLpNorm_restrict_eq_of_support_subset
      (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable ((support_fderiv_subset ℝ).trans hvU)]
    refine (eLpNorm_fderiv_le_of_eqOn_smul (A := 1) (B := B.toNNReal) (ENNReal.one_le_coe_iff.2 hp1)
      isOpen_ball isOpen_ball.measurableSet subset_rfl hψ.differentiable_one.differentiableOn
      hξ.differentiable_one.differentiableOn (fun _ _ ↦ rfl) (fun z _ ↦ ?_) (fun z _ ↦ ?_)
      (fun z hz hz' ↦ absurd hz hz')).trans ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg φ.nonneg, NNReal.coe_one]
      exact φ.le_one
    · rw [fderiv_comp_sub]
      exact (hB _).trans (Real.le_coe_toNNReal B)
    · rw [ENNReal.coe_one, one_mul, add_mul]
      gcongr
      · exact eLpNorm_fderiv_le_two_mul_eLpNorm_jet
          (hξ.continuous_fderiv one_ne_zero).aestronglyMeasurable _
      · exact eLpNorm_le_eLpNorm_jet hξ.continuous.aestronglyMeasurable _
  have hHolder : eLpNorm (jet ξ) p (volume.restrict U) ≤
      eLpNorm (jet ξ) 2 (volume.restrict U) * W := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by exact_mod_cast hp2 : (p : ℝ≥0∞) ≤ 2)
      hjet.aestronglyMeasurable).trans_eq ?_
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center, ENNReal.coe_toReal,
      ENNReal.toReal_ofNat]
  calc eLpNorm ξ q (volume.restrict Wd)
      = eLpNorm v q (volume.restrict Wd) := eLpNorm_congr_ae hvξ
    _ ≤ eLpNorm v (2 * q : ℝ≥0) (volume.restrict Wd) :=
        eLpNorm_le_eLpNorm_of_exponent_le (by
          exact_mod_cast le_mul_of_one_le_left bot_le one_le_two)
    _ ≤ eLpNorm v (2 * q : ℝ≥0) volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ K * eLpNorm (fderiv ℝ v) p volume :=
        eLpNorm_le_eLpNorm_fderiv_of_eq volume hv hvc hp1 (by rw [hfin]; norm_num)
          hp'
    _ ≤ K * ((2 + B.toNNReal) * (eLpNorm (jet ξ) 2 (volume.restrict U) * W)) := by
        gcongr
        exact hderiv.trans (by gcongr)
    _ = _ := by
        push_cast
        rw [ENNReal.coe_toNNReal hW]
        ring

/-- **The Sobolev embedding on unit windows of the cylinder.** For `1 ≤ q < ∞` there is a
constant `C` such that every `C¹` map `ξ : ℝ × ℝ → V` of period one in `t` satisfies, for every
`s`, `‖ξ‖_{L^q([s, s + 1] × [0, 1])} ≤ C (‖jet ξ‖_{L²(W_{s - 1})} + ‖jet ξ‖_{L²(W_s)} +
‖jet ξ‖_{L²(W_{s + 1})})`, where `W_r = [r, r + 1] × [0, 1]`. -/
theorem exists_eLpNorm_le_mul_add_eLpNorm_jet [FiniteDimensional ℝ V] {q : ℝ≥0} (hq : 1 ≤ q) :
    ∃ C : ℝ≥0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ s : ℝ,
      eLpNorm ξ q (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
        C * (eLpNorm (jet ξ) 2 (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) +
          eLpNorm (jet ξ) 2 (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) +
          eLpNorm (jet ξ) 2 (volume.restrict (Icc (s + 1) (s + 2) ×ˢ Icc 0 1))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_eLpNorm_jet_restrict_ball (V := V) hq
  refine ⟨C * 3, fun {ξ} hξ hper s ↦ ?_⟩
  calc eLpNorm ξ q (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1))
      ≤ C * eLpNorm (jet ξ) 2 (volume.restrict (ball (s + 1 / 2, 1 / 2) 1)) := hC hξ s
    _ ≤ C * (3 * (eLpNorm (jet ξ) 2 (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) +
          eLpNorm (jet ξ) 2 (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) +
          eLpNorm (jet ξ) 2 (volume.restrict (Icc (s + 1) (s + 2) ×ˢ Icc 0 1)))) := by
        gcongr
        exact eLpNorm_restrict_ball_le_three_mul_add_of_periodic
          (continuous_jet hξ).aestronglyMeasurable (jet_add_one_of_periodic hper) one_le_two
    _ = _ := by
        push_cast
        ring

/-- **Morrey's estimate on unit windows of the cylinder.** For `2 < p < ∞` there is a constant
`K` such that every `C¹` map `ξ : ℝ × ℝ → V` of period one in `t` satisfies, at every point `z`,
`‖ξ z‖ ≤ K (‖jet ξ‖_{Lᵖ(W_{z.1 - 1})} + ‖jet ξ‖_{Lᵖ(W_{z.1})})`, where
`W_r = [r, r + 1] × [0, 1]`. -/
theorem exists_enorm_le_mul_add_eLpNorm_jet [CompleteSpace V] {p : ℝ≥0} (hp : 2 < p) :
    ∃ K : ℝ≥0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z : ℝ × ℝ, ‖ξ z‖ₑ ≤
        K * (eLpNorm (jet ξ) p (volume.restrict (Icc (z.1 - 1) z.1 ×ˢ Icc 0 1)) +
          eLpNorm (jet ξ) p (volume.restrict (Icc z.1 (z.1 + 1) ×ˢ Icc 0 1))) := by
  obtain ⟨K, hK⟩ := exists_enorm_le_mul_eLpNorm_jet_restrict_ball (V := V) hp
  refine ⟨3 * K, fun {ξ} hξ hper z ↦ ?_⟩
  calc ‖ξ z‖ₑ ≤ K * eLpNorm (jet ξ) p (volume.restrict (ball z 1)) := hK hξ z
    _ ≤ K * (3 * (eLpNorm (jet ξ) p (volume.restrict (Icc (z.1 - 1) z.1 ×ˢ Icc 0 1)) +
          eLpNorm (jet ξ) p (volume.restrict (Icc z.1 (z.1 + 1) ×ˢ Icc 0 1)))) := by
        gcongr
        exact eLpNorm_restrict_ball_le_three_mul_eLpNorm_add_eLpNorm_of_periodic
          (continuous_jet hξ).aestronglyMeasurable (jet_add_one_of_periodic hper)
          (one_lt_two.trans hp).le
    _ = _ := by
        push_cast
        ring

/-- **Exponential window bounds of a section from those of its jet.** Fix `1 ≤ q < ∞` and a `C¹`
map `ξ : ℝ × ℝ → V`, periodic in `t` with period one. Suppose that, for every `r` in a set `T`,
`‖jet ξ‖_{L²(W_r)} ≤ A e^{l r}`, where `W_r = [r, r + 1] × [0, 1]`, and that `r - 1` and `r + 1`
lie in `T` for every `r ∈ T` outside a compact interval `[s₁, s₂]`. Then there is `C` such that
`‖ξ‖_{L^q(W_s)} ≤ C e^{l s}` for every `s ∈ T`. -/
theorem exists_eLpNorm_le_mul_exp_of_eLpNorm_jet_le [FiniteDimensional ℝ V] {q : ℝ≥0}
    (hq : 1 ≤ q) {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    {T : Set ℝ} {s₁ s₂ l A : ℝ} (hT : ∀ r ∈ T, r ∉ Icc s₁ s₂ → r - 1 ∈ T ∧ r + 1 ∈ T)
    (hjet : ∀ r ∈ T, eLpNorm (jet ξ) 2 (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (A * Real.exp (l * r))) :
    ∃ C : ℝ, ∀ s ∈ T, eLpNorm ξ q (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (C * Real.exp (l * s)) := by
  obtain ⟨K, hK⟩ := exists_eLpNorm_le_mul_add_eLpNorm_jet (V := V) hq
  -- The windows at `r` with `r`, `r + 1` or `r - 1` in `T`; away from `[s₁ - 1, s₂ + 1]`, these
  -- `r` lie in `T`.
  set T' : Set ℝ := {r | r ∈ T ∨ r + 1 ∈ T ∨ r - 1 ∈ T}
  have hfar : ∀ r ∈ T', r ∉ Icc (s₁ - 1) (s₂ + 1) →
      ∫⁻ z in Icc r (r + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (Real.exp (2 * (l * r))) := by
    intro r hr hr'
    have hrT : r ∈ T := by
      rcases hr with hr | hr | hr
      · exact hr
      · have h : r + 1 ∉ Icc s₁ s₂ := fun h ↦ hr' ⟨by linarith [h.1], by linarith [h.2]⟩
        simpa using (hT _ hr h).1
      · have h : r - 1 ∉ Icc s₁ s₂ := fun h ↦ hr' ⟨by linarith [h.1], by linarith [h.2]⟩
        simpa using (hT _ hr h).2
    have h := hjet r hrT
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (continuous_jet hξ).aestronglyMeasurable, ENNReal.toReal_ofNat] at h
    calc ∫⁻ z in Icc r (r + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (2 : ℝ)
        = ((∫⁻ z in Icc r (r + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ ENNReal.ofReal (A * Real.exp (l * r)) ^ (2 : ℝ) := by gcongr
      _ ≤ _ := by
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg A)]
          rcases le_total 0 (A * Real.exp (l * r)) with h | h
          · rw [← ENNReal.ofReal_pow h, mul_pow, ← Real.exp_natCast_mul]
            norm_num
          · simp [ENNReal.ofReal_of_nonpos h]
  obtain ⟨C₀, hC₀⟩ := MeasureTheory.exists_eLpNorm_le_mul_exp_of_setLIntegral_rpow_le
    (continuous_jet hξ) (p₀ := 2) two_ne_zero ENNReal.ofReal_ne_top
    (by simpa only [NNReal.coe_ofNat] using hfar)
  have hN : ∀ r ∈ T', eLpNorm (jet ξ) 2 (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (|C₀| * Real.exp (l * r)) := fun r hr ↦
    (hC₀ 2 (by simp) r hr).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self C₀))
  refine ⟨K * |C₀| * (Real.exp (-l) + 1 + Real.exp l), fun s hs ↦ ?_⟩
  have h₃ := hN (s + 1) (Or.inr (Or.inr (by simpa using hs)))
  rw [show s + 1 + 1 = s + 2 by ring] at h₃
  have h₀ := hN (s - 1) (Or.inr (Or.inl (by simpa using hs)))
  rw [sub_add_cancel] at h₀
  refine (hK hξ hper s).trans ((mul_le_mul' le_rfl
    (add_le_add (add_le_add h₀ (hN s (Or.inl hs))) h₃)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e₁ : Real.exp (l * (s - 1)) = Real.exp (-l) * Real.exp (l * s) := by
    rw [← Real.exp_add]; ring_nf
  have e₃ : Real.exp (l * (s + 1)) = Real.exp l * Real.exp (l * s) := by
    rw [← Real.exp_add]; ring_nf
  rw [e₁, e₃]
  ring

/-- **Pointwise exponential bounds of a section from window bounds of its jet.** Fix `2 < p < ∞`
and a `C¹` map `ξ : ℝ × ℝ → V`, periodic in `t` with period one. Suppose that
`‖jet ξ‖_{Lᵖ(W_r)} ≤ A e^{l r}` for every `r` with `r` and `r + 1` in a set `T`, where
`W_r = [r, r + 1] × [0, 1]`, and that `r - 1` and `r + 1` lie in `T` for every `r ∈ T` outside a
compact interval `[s₁, s₂]`. Then there is `C` such that `‖ξ z‖ ≤ C e^{l z.1}` at every point `z`
with `z.1 ∈ T`. -/
theorem exists_norm_le_mul_exp_of_eLpNorm_jet_le [CompleteSpace V] {p : ℝ≥0} (hp : 2 < p)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    {T : Set ℝ} {s₁ s₂ l A : ℝ} (hT : ∀ r ∈ T, r ∉ Icc s₁ s₂ → r - 1 ∈ T ∧ r + 1 ∈ T)
    (hjet : ∀ r ∈ T, r + 1 ∈ T →
      eLpNorm (jet ξ) p (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
        ENNReal.ofReal (A * Real.exp (l * r))) :
    ∃ C : ℝ, ∀ z : ℝ × ℝ, z.1 ∈ T → ‖ξ z‖ ≤ C * Real.exp (l * z.1) := by
  obtain ⟨K, hK⟩ := exists_enorm_le_mul_add_eLpNorm_jet (V := V) hp
  have hN : ∀ r ∈ T, r + 1 ∈ T →
      eLpNorm (jet ξ) p (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
        ENNReal.ofReal (|A| * Real.exp (l * r)) := fun r hr hr' ↦
    (hjet r hr hr').trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self A))
  -- On the band `[s₁, s₂] × ℝ`, `ξ` is bounded by a multiple of `e^{l s}`, by periodicity and
  -- compactness.
  obtain ⟨B, hB0, hB⟩ := (hξ.continuous.continuousOn (s := Icc s₁ s₂ ×ˢ univ))
    |>.exists_forall_norm_le_mul_exp_of_periodic one_ne_zero hper l
  refine ⟨K * |A| * (Real.exp (-l) + 1) + B, fun z hz ↦ ?_⟩
  have hE := (Real.exp_pos (l * z.1)).le
  have hKA : 0 ≤ K * |A| * (Real.exp (-l) + 1) := by positivity
  have hBE : 0 ≤ B * Real.exp (l * z.1) := by positivity
  by_cases hband : z.1 ∈ Icc s₁ s₂
  · calc ‖ξ z‖ ≤ B * Real.exp (l * z.1) := hB z hband
      _ ≤ _ := by nlinarith
  obtain ⟨h₀, h₂⟩ := hT _ hz hband
  have hw₀ := hN _ h₀ (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at hw₀
  have h := (hK hξ hper z).trans (mul_le_mul' le_rfl (add_le_add hw₀ (hN _ hz h₂)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have e : Real.exp (l * (z.1 - 1)) = Real.exp (-l) * Real.exp (l * z.1) := by
    rw [← Real.exp_add]; ring_nf
  rw [e] at h
  nlinarith

end TauCeti.CylinderSobolev

end
