/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import SymplecticGeometry.Analysis.Sobolev.Cylinder.LpEstimate
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Linear
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.RightHandSide

/-!
# Window `Lᵖ` bounds, `1 ≤ p ≤ 2`, for a solution of a linear Floer equation at a nondegenerate end

Under the hypotheses of `SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atTop`
(a field `a` with principal part `(0, b, c) ↦ b + i c` tending uniformly in `t` to the stationary
operator of a loop `S` whose shifted loops `S - δ i`, `δ ∈ [0, μ]`, are nondegenerate, and a `C¹`
map `ζ`, `1`-periodic in `t` and bounded near `+∞`, with `‖a z (jet ζ z)‖ ≤ C e^{-ν s}` there,
`0 ≤ μ ≤ ν`), the `Lᵖ` norm of `jet ζ` on the window `[s, s + 1] × [0, 1]` is at most
`C_p e^{-μ s}` for every `1 ≤ p ≤ 2` and every `s ≥ s₀`; and the same at `-∞`, on the windows
`[s - 1, s] × [0, 1]`, with `e^{μ s}`.

## Main results

* `SymplecticGeometry.Floer.setLIntegral_enorm_jet_sq_le_of_norm_le`: the local `L²` estimate on
  a window, for a map on which `∂ₛζ + i ∂ₜζ` is bounded by a constant plus a multiple of `‖ζ‖`
  and whose slices have bounded `L²` norms.
* `SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop`: the window bounds at `+∞`.
* `SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atBot`: the window bounds at `-∞`.

## Proof

Near the end, `∂ₛζ + i ∂ₜζ` is `a (jet ζ)` plus a term of order zero, bounded by a multiple of
`‖ζ‖` since `a` converges uniformly to the stationary operator
(`SymplecticGeometry.Floer.exists_eventually_norm_stationaryJetCoeff_apply_le`). Tau Ceti's local
estimate on windows, `TauCeti.CylinderSobolev.exists_setLIntegral_jet_le` (copied in
`SymplecticGeometry.Analysis.Sobolev.Cylinder.LpEstimate`), bounds the `L²` norm of `jet ζ` on a
window by those of `∂ₛζ + i ∂ₜζ` and of `ζ` on a wider window, and the `L²` decay of the slices
(`SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atTop`) bounds the latter
by Tonelli. The windows whose wider window leaves the region where these bounds hold lie in one
compact set, on which `jet ζ` is bounded. Hölder's inequality on a window, which has measure one
(`MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos`), gives `1 ≤ p < 2`.

These are steps of linear versions of the exponential decay of Floer trajectories, whose argument
for the linear equation follows Salamon's lectures [Salamon1999]; they were not compared with the
statements there.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

namespace SymplecticGeometry.Floer

open Filter Set Topology Complex MeasureTheory TauCeti TauCeti.Floer TauCeti.CircleSobolev
open TauCeti.StripSobolev (jet jet_apply continuous_jet)
open scoped ENNReal NNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The volume of the rectangle `I ×ˢ [0, 1]` is the length of the interval `I`. -/
private theorem volume_prod_Icc_zero_one {I : Set ℝ} :
    volume (I ×ˢ Icc (0 : ℝ) 1) = volume I := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one]

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- If the slices of a continuous map `ζ` have `L²` norms at most `Q` for
`s ∈ (c - 2, c + 2)`, then `∫_{(c - 2, c + 2) × [0, 1]} ‖ζ‖² ≤ 4 Q`. -/
private theorem setLIntegral_enorm_sq_le_of_intervalIntegral_le {ζ : ℝ × ℝ → F}
    (hζ : Continuous ζ) {c Q : ℝ}
    (hQ : ∀ s ∈ Ioo (c - 2) (c + 2), ∫ t in 0..1, ‖ζ (s, t)‖ ^ 2 ≤ Q) :
    ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ζ z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (4 * Q) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (hζ.eNorm.measurable.pow_const _).aemeasurable]
  calc ∫⁻ s in Ioo (c - 2) (c + 2), ∫⁻ t in Icc 0 1, ‖ζ (s, t)‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ _ in Ioo (c - 2) (c + 2), ENNReal.ofReal Q := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        have hc : Continuous fun t ↦ ‖ζ (s, t)‖ ^ 2 := by fun_prop
        calc ∫⁻ t in Icc 0 1, ‖ζ (s, t)‖ₑ ^ (2 : ℝ)
            = ENNReal.ofReal (∫ t in Icc 0 1, ‖ζ (s, t)‖ ^ 2) := by
              rw [ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
                (Eventually.of_forall fun t ↦ by positivity)]
              refine lintegral_congr fun t ↦ ?_
              rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
          _ ≤ ENNReal.ofReal Q := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
              exact hQ s hs
    _ = ENNReal.ofReal (4 * Q) := by
        rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
        by_cases hQ0 : 0 ≤ Q
        · rw [← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
        · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hQ0),
            ENNReal.ofReal_of_nonpos (by linarith : 4 * Q ≤ 0)]

/-- **The local `L²` estimate on a window, with the term of order zero absorbed.** There is a
constant `A` such that, if `ζ` is `C¹` and `1`-periodic in `t`, and on
`(c - 2, c + 2) × [0, 1]` both `‖∂ₛζ + i ∂ₜζ‖ ≤ R + K ‖ζ‖` and
`∫₀¹ ‖ζ(s, t)‖² dt ≤ Q` hold, then
`∫_{[c - 1, c + 1] × [0, 1]} ‖jet ζ‖² ≤ A (8 R² + (8 K² + 4) Q)`. -/
theorem setLIntegral_enorm_jet_sq_le_of_norm_le :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      ∀ c R K Q : ℝ,
      (∀ z ∈ Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
        ‖fderiv ℝ ζ z (1, 0) + I • fderiv ℝ ζ z (0, 1)‖ ≤ R + K * ‖ζ z‖) →
      (∀ s ∈ Ioo (c - 2) (c + 2), ∫ t in 0..1, ‖ζ (s, t)‖ ^ 2 ≤ Q) →
      ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (2 : ℝ) ≤
        A * ENNReal.ofReal (8 * R ^ 2 + (8 * K ^ 2 + 4) * Q) := by
  obtain ⟨A, hA, hAu⟩ :=
    CylinderSobolev.exists_setLIntegral_jet_le (F := F) (p := 2) one_lt_two
  refine ⟨A, hA, fun ζ hζ hper c R K Q hpt hQ ↦ ?_⟩
  have h := hAu ζ hζ hper c
  simp only [NNReal.coe_ofNat] at h
  refine h.trans ?_
  gcongr A * ?_
  have hζ2 := setLIntegral_enorm_sq_le_of_intervalIntegral_le hζ.continuous hQ
  have hQ0 : 0 ≤ Q := by
    have := hQ c (by constructor <;> linarith)
    exact le_trans (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity) this
  set U := ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ζ z‖ₑ ^ (2 : ℝ)
  have hD : ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
      ‖fderiv ℝ ζ z (1, 0) + I • fderiv ℝ ζ z (0, 1)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * R ^ 2) * 4 + ENNReal.ofReal (2 * K ^ 2) * U := by
    calc ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
          ‖fderiv ℝ ζ z (1, 0) + I • fderiv ℝ ζ z (0, 1)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
            (ENNReal.ofReal (2 * R ^ 2) + ENNReal.ofReal (2 * K ^ 2) * ‖ζ z‖ₑ ^ (2 : ℝ)) := by
          refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Icc) fun z hz ↦ ?_
          have h1 := hpt z hz
          have h2 : ‖fderiv ℝ ζ z (1, 0) + I • fderiv ℝ ζ z (0, 1)‖ ^ 2 ≤
              2 * R ^ 2 + 2 * K ^ 2 * ‖ζ z‖ ^ 2 := by
            nlinarith [norm_nonneg (fderiv ℝ ζ z (1, 0) + I • fderiv ℝ ζ z (0, 1)),
              sq_nonneg (R - K * ‖ζ z‖)]
          rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          exact ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal (2 * R ^ 2) * 4 + ENNReal.ofReal (2 * K ^ 2) * U := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul _ (hζ.continuous.eNorm.measurable.pow_const _),
            volume_prod_Icc_zero_one, Real.volume_Ioo]
          norm_num [U]
  calc _ ≤ ENNReal.ofReal (2 * R ^ 2) * 4 + ENNReal.ofReal (2 * K ^ 2) * U + U := by gcongr
    _ ≤ ENNReal.ofReal (2 * R ^ 2) * ENNReal.ofReal 4 +
          ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (4 * Q) + ENNReal.ofReal (4 * Q) := by
        rw [ENNReal.ofReal_ofNat]
        gcongr
    _ = ENNReal.ofReal (8 * R ^ 2 + (8 * K ^ 2 + 4) * Q) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- From a bound `∫_u ‖f‖² ≤ E e^{2 x}` on a set `u` of measure one, Hölder's inequality gives
`‖f‖_{Lᵖ(u)} ≤ E^{1/2} e^{x}` for every `p ∈ [1, 2]`. -/
private theorem eLpNorm_le_ofReal_of_setLIntegral_sq_le {G : Type*} [NormedAddCommGroup G]
    {f : ℝ × ℝ → G} {u : Set (ℝ × ℝ)} (hu : volume u = 1) (hf : Continuous f) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {E : ℝ≥0∞} (hE : E ≠ ∞) {x : ℝ}
    (h : ∫⁻ z in u, ‖f z‖ₑ ^ (2 : ℝ) ≤ E * ENNReal.ofReal (Real.exp (2 * x))) :
    eLpNorm f p (volume.restrict u) ≤ ENNReal.ofReal ((E ^ (1 / 2 : ℝ)).toReal * Real.exp x) := by
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp2
    (zero_lt_one.trans_le hp1)).trans ?_
  rw [Measure.restrict_apply_univ, hu, ENNReal.one_rpow, mul_one,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  calc (∫⁻ z in u, ‖f z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (E * ENNReal.ofReal (Real.exp (2 * x))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal ((E ^ (1 / 2 : ℝ)).toReal * Real.exp x) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hE)]
        ring_nf

omit [FiniteDimensional ℂ F] in
/-- On a compact window, the `L²` integral of `jet ζ` is bounded uniformly in the window: for
`s ∈ [s₁, s₂]`, `∫_{[s, s + 1] × [0, 1]} ‖jet ζ‖² ≤ B`. -/
private theorem exists_setLIntegral_jet_sq_le_of_mem_Icc {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ)
    (s₁ s₂ : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc s₁ s₂,
      ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    |>.exists_bound_of_continuousOn
    (s := Icc s₁ (s₂ + 1) ×ˢ Icc 0 1) (continuous_jet hζ).continuousOn
  refine ⟨B ^ 2, by positivity, fun s hs ↦ ?_⟩
  calc ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ z in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal (B ^ 2) := by
        refine setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
        have hzB := hB z ⟨⟨hs.1.trans hz.1.1, hz.1.2.trans (by linarith [hs.2])⟩, hz.2⟩
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hzB 2)
    _ = ENNReal.ofReal (B ^ 2) := by
        rw [setLIntegral_const, volume_prod_Icc_zero_one, Real.volume_Icc]
        simp
/-- Where the stationary operator of `S` is bounded on `jet ζ` by `r + e ‖ζ‖`,
`‖∂ₛζ + i ∂ₜζ‖ ≤ r + (e + ‖S‖) ‖ζ‖`. -/
private theorem norm_fderiv_add_I_smul_le_of_stationaryJetCoeff
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {ζ : ℝ × ℝ → F} {z : ℝ × ℝ} {e r : ℝ}
    (h : ‖stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun t : ℝ ↦ S t) z (jet ζ z)‖ ≤ r + e * ‖ζ z‖) :
    ‖fderiv ℝ ζ z (1, 0) + I • fderiv ℝ ζ z (0, 1)‖ ≤ r + (e + ‖S‖) * ‖ζ z‖ := by
  simp only [stationaryJetCoeff_apply, jet_apply,
    AlmostComplexStructure.ofComplexModule_apply] at h
  have heq : fderiv ℝ ζ z (1, 0) + I • fderiv ℝ ζ z (0, 1) =
      (fderiv ℝ ζ z (1, 0) + I • (fderiv ℝ ζ z (0, 1) - S z.2 (ζ z))) + I • S z.2 (ζ z) := by
    rw [smul_sub]
    abel
  have hS : ‖I • S z.2 (ζ z)‖ ≤ ‖S‖ * ‖ζ z‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact ((S _).le_opNorm _).trans (by gcongr; exact S.norm_coe_le_norm _)
  rw [heq]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ r + e * ‖ζ z‖ + ‖S‖ * ‖ζ z‖ := add_le_add h hS
    _ = _ := by ring

/-- **Window `Lᵖ` bounds, `1 ≤ p ≤ 2`, at `+∞`.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atTop`, for every
`p ∈ [1, 2]` there is `C_p` such that the `Lᵖ` norm of `jet ζ` on the window
`[s, s + 1] × [0, 1]` is at most `C_p e^{-μ s}` for every `s ≥ s₀`. -/
theorem exists_eLpNorm_jet_le_mul_exp_atTop {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ ν : ℝ} (hμ : 0 ≤ μ)
    (hμν : μ ≤ ν)
    (hdet : ∀ δ ∈ Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ S t - δ • I • ContinuousLinearMap.id ℝ F) 1) : F →ₗ[ℝ] F)) ≠ 0)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) (0, t)) atTop (Icc 0 1))
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ M C : ℝ} (hM : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ M)
    (hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖a z (jet ζ z)‖ ≤ C * Real.exp (-ν * z.1))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ Cp : ℝ, ∀ s ≥ s₀, eLpNorm (jet ζ) p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cp * Real.exp (-μ * s)) := by
  obtain ⟨C', hC'⟩ := exists_intervalIntegral_norm_sq_le_mul_exp_atTop hS hμ hμν hdet hper ha
    hlim hζ hζper hM hC
  obtain ⟨ε, -, hε, hεb⟩ := exists_eventually_norm_stationaryJetCoeff_apply_le
    (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S := fun t : ℝ ↦ S t)
    (fun t ↦ by simp) hper (fun z b c ↦ by rw [ha, AlmostComplexStructure.ofComplexModule_apply])
    hlim
  obtain ⟨s₁, hs₁⟩ :=
    eventually_atTop.1 ((hε.eventually (eventually_le_nhds zero_lt_one)).and hεb)
  obtain ⟨A, hA, hAu⟩ := setLIntegral_enorm_jet_sq_le_of_norm_le (F := F)
  set s₂ := max (max s₀ s₁) 0 + 1
  set K := 1 + ‖S‖
  set D := (8 * C ^ 2 + (8 * K ^ 2 + 4) * max C' 0) * Real.exp (2 * μ)
  have hfar : ∀ s ≥ s₂, ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (2 : ℝ) ≤
      A * ENNReal.ofReal D * ENNReal.ofReal (Real.exp (2 * (-μ * s))) := by
    intro s hs
    have hsub : Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ Icc ((s + 1) - 1) ((s + 1) + 1) ×ˢ Icc 0 1 :=
      prod_mono (Icc_subset_Icc (by linarith) (by linarith)) le_rfl
    refine (lintegral_mono_set hsub).trans ((hAu ζ hζ hζper (s + 1)
      (|C| * Real.exp (-μ * (s - 1))) K (max C' 0 * Real.exp (-2 * μ * (s - 1)))
      ?_ ?_).trans ?_)
    · rintro z ⟨hz1, -⟩
      have hz : s - 1 < z.1 := by linarith [hz1.1]
      have hz₀ : s₀ ≤ z.1 := by linarith [le_max_left s₀ s₁, le_max_left (max s₀ s₁) 0]
      obtain ⟨hε1, hb⟩ := hs₁ z.1 (by linarith [le_max_right s₀ s₁, le_max_left (max s₀ s₁) 0])
      have h := hb z.2 (jet ζ z)
      have h1 : (jet ζ z).1 = ζ z := by rw [jet_apply]
      rw [h1] at h
      refine (norm_fderiv_add_I_smul_le_of_stationaryJetCoeff
        (h.trans (add_le_add_left (hC z hz₀) _))).trans ?_
      have hexp : Real.exp (-ν * z.1) ≤ Real.exp (-μ * (s - 1)) :=
        Real.exp_le_exp.2 (by nlinarith [le_max_right (max s₀ s₁) 0])
      gcongr
      all_goals first | exact le_abs_self C | linarith
    · intro s' hs'
      refine (hC' s' (by linarith [hs'.1, le_max_left s₀ s₁, le_max_left (max s₀ s₁) 0])).trans ?_
      exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (by nlinarith [hs'.1]))
        (Real.exp_pos _).le (le_max_right _ _)
    · rw [mul_assoc A, ← ENNReal.ofReal_mul (by positivity)]
      gcongr A * ?_
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      have e1 : Real.exp (-μ * (s - 1)) ^ 2 = Real.exp (-2 * μ * (s - 1)) := by
        rw [← Real.exp_natCast_mul]
        ring_nf
      have e2 : Real.exp (-2 * μ * (s - 1)) = Real.exp (2 * μ) * Real.exp (2 * (-μ * s)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [mul_pow, sq_abs, e1, e2]
      ring
  obtain ⟨B, hB0, hB⟩ := exists_setLIntegral_jet_sq_le_of_mem_Icc hζ s₀ s₂
  set E : ℝ≥0∞ := A * ENNReal.ofReal D + ENNReal.ofReal (B * Real.exp (2 * μ * s₂))
  have hE : E ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top⟩
  refine ⟨(E ^ (1 / 2 : ℝ)).toReal, fun s hs ↦ eLpNorm_le_ofReal_of_setLIntegral_sq_le
    (by rw [volume_prod_Icc_zero_one, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one])
    (continuous_jet hζ) hp1 hp2 hE ?_⟩
  rcases le_or_gt s₂ s with h | h
  · exact (hfar s h).trans (by gcongr; exact le_self_add)
  · refine (hB s ⟨hs, h.le⟩).trans ?_
    calc ENNReal.ofReal B
        ≤ ENNReal.ofReal (B * Real.exp (2 * μ * s₂) * Real.exp (2 * (-μ * s))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc, ← Real.exp_add]
          exact le_mul_of_one_le_right hB0 (Real.one_le_exp (by nlinarith))
      _ ≤ E * ENNReal.ofReal (Real.exp (2 * (-μ * s))) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact le_add_self
/-- **Window `Lᵖ` bounds, `1 ≤ p ≤ 2`, at `-∞`.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atBot`, for every
`p ∈ [1, 2]` there is `C_p` such that the `Lᵖ` norm of `jet ζ` on the window
`[s - 1, s] × [0, 1]` is at most `C_p e^{μ s}` for every `s ≤ s₀`. -/
theorem exists_eLpNorm_jet_le_mul_exp_atBot {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ ν : ℝ} (hμ : 0 ≤ μ)
    (hμν : μ ≤ ν)
    (hdet : ∀ δ ∈ Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ S t + δ • I • ContinuousLinearMap.id ℝ F) 1) : F →ₗ[ℝ] F)) ≠ 0)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) (0, t)) atBot (Icc 0 1))
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ M C : ℝ} (hM : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ M)
    (hC : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖a z (jet ζ z)‖ ≤ C * Real.exp (ν * z.1))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ Cp : ℝ, ∀ s ≤ s₀, eLpNorm (jet ζ) p (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cp * Real.exp (μ * s)) := by
  obtain ⟨C', hC'⟩ := exists_intervalIntegral_norm_sq_le_mul_exp_atBot hS hμ hμν hdet hper ha
    hlim hζ hζper hM hC
  obtain ⟨ε, -, hε, hεb⟩ := exists_eventually_norm_stationaryJetCoeff_apply_le
    (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S := fun t : ℝ ↦ S t)
    (fun t ↦ by simp) hper (fun z b c ↦ by rw [ha, AlmostComplexStructure.ofComplexModule_apply])
    hlim
  obtain ⟨s₁, hs₁⟩ :=
    eventually_atBot.1 ((hε.eventually (eventually_le_nhds zero_lt_one)).and hεb)
  obtain ⟨A, hA, hAu⟩ := setLIntegral_enorm_jet_sq_le_of_norm_le (F := F)
  set s₂ := min (min s₀ s₁) 0 - 1
  set K := 1 + ‖S‖
  set D := (8 * C ^ 2 + (8 * K ^ 2 + 4) * max C' 0) * Real.exp (2 * μ)
  have hfar : ∀ s ≤ s₂, ∫⁻ z in Icc (s - 1) s ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (2 : ℝ) ≤
      A * ENNReal.ofReal D * ENNReal.ofReal (Real.exp (2 * (μ * s))) := by
    intro s hs
    have hsub : Icc (s - 1) s ×ˢ Icc (0 : ℝ) 1 ⊆ Icc ((s - 1) - 1) ((s - 1) + 1) ×ˢ Icc 0 1 :=
      prod_mono (Icc_subset_Icc (by linarith) (by linarith)) le_rfl
    refine (lintegral_mono_set hsub).trans ((hAu ζ hζ hζper (s - 1)
      (|C| * Real.exp (μ * (s + 1))) K (max C' 0 * Real.exp (2 * μ * (s + 1)))
      ?_ ?_).trans ?_)
    · rintro z ⟨hz1, -⟩
      have hz : z.1 < s + 1 := by linarith [hz1.2]
      have hz₀ : z.1 ≤ s₀ := by linarith [min_le_left s₀ s₁, min_le_left (min s₀ s₁) 0]
      obtain ⟨hε1, hb⟩ := hs₁ z.1 (by linarith [min_le_right s₀ s₁, min_le_left (min s₀ s₁) 0])
      have h := hb z.2 (jet ζ z)
      have h1 : (jet ζ z).1 = ζ z := by rw [jet_apply]
      rw [h1] at h
      refine (norm_fderiv_add_I_smul_le_of_stationaryJetCoeff
        (h.trans (add_le_add_left (hC z hz₀) _))).trans ?_
      have hexp : Real.exp (ν * z.1) ≤ Real.exp (μ * (s + 1)) :=
        Real.exp_le_exp.2 (by nlinarith [min_le_right (min s₀ s₁) 0])
      gcongr
      all_goals first | exact le_abs_self C | linarith
    · intro s' hs'
      refine (hC' s' (by linarith [hs'.2, min_le_left s₀ s₁, min_le_left (min s₀ s₁) 0])).trans ?_
      exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (by nlinarith [hs'.2]))
        (Real.exp_pos _).le (le_max_right _ _)
    · rw [mul_assoc A, ← ENNReal.ofReal_mul (by positivity)]
      gcongr A * ?_
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      have e1 : Real.exp (μ * (s + 1)) ^ 2 = Real.exp (2 * μ * (s + 1)) := by
        rw [← Real.exp_natCast_mul]
        ring_nf
      have e2 : Real.exp (2 * μ * (s + 1)) = Real.exp (2 * μ) * Real.exp (2 * (μ * s)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [mul_pow, sq_abs, e1, e2]
      ring
  obtain ⟨B, hB0, hB⟩ := exists_setLIntegral_jet_sq_le_of_mem_Icc hζ (s₂ - 1) (s₀ - 1)
  set E : ℝ≥0∞ := A * ENNReal.ofReal D + ENNReal.ofReal (B * Real.exp (-2 * μ * s₂))
  have hE : E ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top⟩
  refine ⟨(E ^ (1 / 2 : ℝ)).toReal, fun s hs ↦ eLpNorm_le_ofReal_of_setLIntegral_sq_le
    (by rw [volume_prod_Icc_zero_one, Real.volume_Icc, sub_sub_cancel, ENNReal.ofReal_one])
    (continuous_jet hζ) hp1 hp2 hE ?_⟩
  rcases le_or_gt s s₂ with h | h
  · exact (hfar s h).trans (by gcongr; exact le_self_add)
  · have hB' := hB (s - 1) ⟨by linarith, by linarith⟩
    rw [sub_add_cancel] at hB'
    refine hB'.trans ?_
    calc ENNReal.ofReal B
        ≤ ENNReal.ofReal (B * Real.exp (-2 * μ * s₂) * Real.exp (2 * (μ * s))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc, ← Real.exp_add]
          exact le_mul_of_one_le_right hB0 (Real.one_le_exp (by nlinarith))
      _ ≤ E * ENNReal.ofReal (Real.exp (2 * (μ * s))) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact le_add_self

end SymplecticGeometry.Floer

end
