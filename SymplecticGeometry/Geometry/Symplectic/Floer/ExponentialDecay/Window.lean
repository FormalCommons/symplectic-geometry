/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Embedding
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Window
import SymplecticGeometry.Analysis.Sobolev.Cylinder.LpEstimate
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Linear
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.RightHandSide

/-!
# Window `Lᵖ` bounds for a solution of a linear Floer equation at a nondegenerate end

Under the hypotheses of `SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atTop`
(a field `a` with principal part `(0, b, c) ↦ b + i c` tending uniformly in `t` to the stationary
operator of a loop `S` whose shifted loops `S - δ i`, `δ ∈ [0, μ]`, are nondegenerate, and a `C¹`
map `ζ`, `1`-periodic in `t` and bounded near `+∞`, with `‖a z (jet ζ z)‖ ≤ C e^{-ν s}` there,
`0 ≤ μ ≤ ν`), there is one constant `C_p` such that the `Lᵖ` norm of `jet ζ` on the window
`[s, s + 1] × [0, 1]` is at most `C_p e^{-μ s}` for every `p ≤ 2`, in particular every
`1 ≤ p ≤ 2`, and every `s ≥ s₀`; and the same at `-∞`, on the windows `[s - 1, s] × [0, 1]`, with
`e^{μ s}`. For every `1 ≤ q < ∞`, the `L^q` norm of `ζ` on these windows has bounds of the same
form, with constants `C_q`.

## Main results

* `SymplecticGeometry.Floer.exists_setLIntegral_enorm_jet_sq_le_mul_exp`: the local `L²` estimate
  on a window, for a map on which the stationary operator is bounded by `R e^{κ s} + ‖ζ‖` and
  whose slices have `L²` norms at most `Q e^{2 κ s}`.
* `SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop`: the window bounds at `+∞`.
* `SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atBot`: the window bounds at `-∞`.
* `SymplecticGeometry.Floer.exists_eLpNorm_le_mul_exp_atTop`,
  `SymplecticGeometry.Floer.exists_eLpNorm_le_mul_exp_atBot`: for every `1 ≤ q < ∞`, the
  `L^q` norm of `ζ` itself on the same windows is at most `C_q e^{∓μ s}`.

## Proof

The stationary operator of `S` applied to `jet ζ` is `∂ₛζ + i ∂ₜζ` plus the order-zero term
`-i S_t ζ`, bounded by `‖S‖ ‖ζ‖`, so Tau Ceti's local estimate with a term of order zero,
`TauCeti.CylinderSobolev.setLIntegral_window_jet_le` (copied in
`SymplecticGeometry.Analysis.Sobolev.Cylinder.LpEstimate`), bounds the `L²` norm of `jet ζ` on a
window by those of the stationary operator on `jet ζ` and of `ζ` on a wider window. Near the end,
the first is at most `‖a (jet ζ)‖ + ‖ζ‖` since `a` converges uniformly to the stationary operator
(`SymplecticGeometry.Floer.exists_eventually_norm_stationaryJetCoeff_apply_le`), and the `L²`
decay of the slices (`SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atTop`)
bounds the `L²` norm of `ζ` by Tonelli
(`MeasureTheory.setLIntegral_enorm_rpow_prod_Icc_le_of_intervalIntegral_le`). The remaining
windows, and the exponents `p < 2`, are handled by
`MeasureTheory.exists_eLpNorm_le_mul_exp_of_setLIntegral_sq_le`.

The `L^q` bounds of `ζ` follow from the `L²` bounds of `jet ζ` on the window and its two
neighbours by the Sobolev embedding on windows of the cylinder
(`TauCeti.CylinderSobolev.exists_eLpNorm_le_mul_add_eLpNorm_jet`, from the
Gagliardo–Nirenberg–Sobolev inequality); on the windows next to `s₀`, where a neighbour leaves the
range of the hypotheses, the bound `‖ζ‖ ≤ M` suffices.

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

/-- **The local `L²` estimate near an exponentially decaying end.** There is a constant `A` such
that, if `ζ` is `C¹` and `1`-periodic in `t`, and on `(c - 2, c + 2) × [0, 1]` both
`‖∂ₛζ + i (∂ₜζ - S_t ζ)‖ ≤ R e^{κ s} + ‖ζ‖` and `∫₀¹ ‖ζ(s, t)‖² dt ≤ Q e^{2 κ s}` hold, then
`∫_{(c - 1, c + 1) × [0, 1]} ‖jet ζ‖² ≤ A (8 R² + 12 |Q|) e^{4 |κ|} e^{2 κ c}`. -/
theorem exists_setLIntegral_enorm_jet_sq_le_mul_exp (S : C(AddCircle (1 : ℝ), F →L[ℝ] F)) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      ∀ κ R Q c : ℝ,
      (∀ z ∈ Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
        ‖stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t)
          z (jet ζ z)‖ ≤ R * Real.exp (κ * z.1) + ‖ζ z‖) →
      (∀ s ∈ Ioo (c - 2) (c + 2), ∫ t in 0..1, ‖ζ (s, t)‖ ^ 2 ≤ Q * Real.exp (2 * (κ * s))) →
      ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (2 : ℝ) ≤
        A * ENNReal.ofReal ((8 * R ^ 2 + 12 * |Q|) * Real.exp (4 * |κ|)) *
          ENNReal.ofReal (Real.exp (2 * (κ * c))) := by
  set M := stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun t : ℝ ↦ S t)
  have hMc : Continuous M :=
    continuous_stationaryJetCoeff continuous_const (S.continuous.comp (AddCircle.continuous_mk' 1))
  have hM : ∀ (z : ℝ × ℝ) v,
      M z v = v.2.1 + I • v.2.2 + ((-I) • S (z.2 : AddCircle (1 : ℝ))) v.1 := fun z v ↦ by
    rw [stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply,
      IsSMulApply.smul_apply, smul_sub, neg_smul, ← sub_eq_add_neg, add_sub_assoc]
  have hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
      ‖(-I) • S ((z : ℝ × ℝ).2 : AddCircle (1 : ℝ))‖ ≤ (‖S‖₊ : ℝ) :=
    fun z _ ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [IsSMulApply.smul_apply, norm_smul, norm_neg, Complex.norm_I, one_mul, coe_nnNorm]
      exact ((S _).le_opNorm x).trans (by gcongr; exact S.norm_coe_le_norm _)
  have h2 : (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top
  obtain ⟨A₀, hA₀, hA₀u⟩ := CylinderSobolev.exists_setLIntegral_jet_le (F := F) (p := 2) one_lt_two
  refine ⟨A₀ * (2 ^ ((2 : ℝ) - 1) + (2 ^ ((2 : ℝ) - 1) * (‖S‖₊ : ℝ≥0∞) ^ (2 : ℝ) + 1)),
    ENNReal.mul_ne_top hA₀ (ENNReal.add_ne_top.2 ⟨h2, ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top h2 (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.coe_ne_top),
        ENNReal.one_ne_top⟩⟩), fun ζ hζ hper κ R Q c hpt hQ ↦ ?_⟩
  have h := CylinderSobolev.setLIntegral_window_jet_le one_lt_two hMc hM hBK hA₀u hζ hper c
  simp only [NNReal.coe_ofNat] at h
  refine h.trans ?_
  rw [mul_assoc _ (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity)]
  gcongr _ * ?_
  -- On the wide window, `e^{κ s} ≤ Y`.
  set Y := Real.exp (κ * c + 2 * |κ|)
  have hY : ∀ x ∈ Ioo (c - 2) (c + 2), Real.exp (κ * x) ≤ Y := fun x hx ↦ by
    refine Real.exp_le_exp.2 ?_
    have h1 : |x - c| ≤ 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : κ * (x - c) ≤ |κ| * 2 :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    linarith
  set W := Ioo (c - 2) (c + 2) ×ˢ Icc (0 : ℝ) 1
  set U := ∫⁻ z in W, ‖ζ z‖ₑ ^ (2 : ℝ) with hU_def
  have hU : U ≤ ENNReal.ofReal (4 * (|Q| * Y ^ 2)) := by
    refine (setLIntegral_enorm_rpow_prod_Icc_le_of_intervalIntegral_le hζ.continuous
      measurableSet_Ioo (Q := |Q| * Y ^ 2) zero_le_two fun s hs ↦ ?_).trans_eq ?_
    · simp only [Real.rpow_two]
      refine (hQ s hs).trans ?_
      rw [mul_comm 2, Real.exp_mul, Real.rpow_two]
      gcongr
      · exact le_abs_self Q
      · exact hY s hs
    · rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
  have hD : ∫⁻ z in W, ‖M z (jet ζ z)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (8 * (|R| * Y) ^ 2) + 2 * U := by
    calc ∫⁻ z in W, ‖M z (jet ζ z)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ z in W, (ENNReal.ofReal (2 * (|R| * Y) ^ 2) + 2 * ‖ζ z‖ₑ ^ (2 : ℝ)) := by
          refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Icc) fun z hz ↦ ?_
          have h1 : ‖M z (jet ζ z)‖ ≤ |R| * Y + ‖ζ z‖ := (hpt z hz).trans (add_le_add
            ((mul_le_mul_of_nonneg_right (le_abs_self R) (Real.exp_pos _).le).trans
              (mul_le_mul_of_nonneg_left (hY z.1 hz.1) (abs_nonneg R))) le_rfl)
          have h2 : ‖M z (jet ζ z)‖ ^ 2 ≤ 2 * (|R| * Y) ^ 2 + 2 * ‖ζ z‖ ^ 2 := by
            nlinarith [norm_nonneg (M z (jet ζ z)), sq_nonneg (|R| * Y - ‖ζ z‖)]
          rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal (8 * (|R| * Y) ^ 2) + 2 * U := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul _ (hζ.continuous.eNorm.measurable.pow_const _),
            Real.volume_prod_Icc_zero_one, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity),
            ← hU_def]
          ring_nf
  calc (∫⁻ z in W, ‖M z (jet ζ z)‖ₑ ^ (2 : ℝ)) + U
      ≤ ENNReal.ofReal (8 * (|R| * Y) ^ 2) + 3 * ENNReal.ofReal (4 * (|Q| * Y ^ 2)) := by
        calc _ ≤ ENNReal.ofReal (8 * (|R| * Y) ^ 2) + 2 * U + U := by gcongr
          _ = ENNReal.ofReal (8 * (|R| * Y) ^ 2) + 3 * U := by ring
          _ ≤ _ := by gcongr
    _ = ENNReal.ofReal ((8 * R ^ 2 + 12 * |Q|) * Real.exp (4 * |κ|) *
          Real.exp (2 * (κ * c))) := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have hY2 : Y ^ 2 = Real.exp (4 * |κ|) * Real.exp (2 * (κ * c)) := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]
          ring_nf
        rw [mul_pow, sq_abs, hY2]
        ring

/-- **Window `Lᵖ` bounds, `p ≤ 2`, at `+∞`.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atTop`, there is `C_p` such
that, for every `p ≤ 2` and every `s ≥ s₀`, the `Lᵖ` norm of `jet ζ` on the window
`[s, s + 1] × [0, 1]` is at most `C_p e^{-μ s}`. -/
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
    (hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖a z (jet ζ z)‖ ≤
      C * Real.exp (-ν * z.1)) :
    ∃ Cp : ℝ, ∀ p : ℝ≥0∞, p ≤ 2 → ∀ s ≥ s₀,
      eLpNorm (jet ζ) p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
        ENNReal.ofReal (Cp * Real.exp (-μ * s)) := by
  obtain ⟨C', hC'⟩ := exists_intervalIntegral_norm_sq_le_mul_exp_atTop hS hμ hμν hdet hper ha
    hlim hζ hζper hM hC
  have hev := eventually_norm_stationaryJetCoeff_apply_le
    (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S := fun t : ℝ ↦ S t)
    (fun t ↦ by simp) hper (fun z b c ↦ by rw [ha, AlmostComplexStructure.ofComplexModule_apply])
    hlim
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hev
  obtain ⟨A, hA, hAu⟩ := exists_setLIntegral_enorm_jet_sq_le_mul_exp (F := F) S
  set m := max (max s₀ s₁) 0
  set E := A * ENNReal.ofReal ((8 * |C| ^ 2 + 12 * |C'|) * Real.exp (4 * |-μ|)) *
    ENNReal.ofReal (Real.exp (-μ))
  have hfar : ∀ s ∈ Ici s₀, s ∉ Icc s₀ (m + 2) →
      ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (2 : ℝ) ≤
        E * ENNReal.ofReal (Real.exp (2 * (-μ * s))) := by
    intro s hs hs'
    have hs2 : m + 2 < s := lt_of_not_ge fun h ↦ hs' ⟨hs, h⟩
    refine (lintegral_mono_set (Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      le_rfl)).trans ((hAu ζ hζ hζper (-μ) |C| C' (s + 1 / 2) (fun z hz ↦ ?_)
        (fun s' hs' ↦ ?_)).trans_eq ?_)
    · have hz : m ≤ z.1 := by linarith [hz.1.1]
      have h := hs₁ z.1 (by linarith [le_max_right s₀ s₁, le_max_left (max s₀ s₁) 0]) z.2
        (jet ζ z)
      have h1 : (jet ζ z).1 = ζ z := by rw [jet_apply]
      rw [Prod.mk.eta, h1] at h
      refine h.trans (add_le_add ((hC z ?_).trans ?_) le_rfl)
      · linarith [le_max_left s₀ s₁, le_max_left (max s₀ s₁) 0]
      · exact mul_le_mul (le_abs_self C)
          (Real.exp_le_exp.2 (by nlinarith [le_max_right (max s₀ s₁) 0]))
          (Real.exp_pos _).le (abs_nonneg C)
    · refine (hC' s' (by linarith [hs'.1, le_max_left s₀ s₁, le_max_left (max s₀ s₁) 0])).trans_eq
        ?_
      ring_nf
    · simp only [E, mul_assoc]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
  obtain ⟨Cp, hCp⟩ := exists_eLpNorm_le_mul_exp_of_setLIntegral_sq_le (continuous_jet hζ)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hfar
  exact ⟨Cp, fun p hp s hs ↦ hCp p hp s hs⟩

/-- **Window `Lᵖ` bounds, `p ≤ 2`, at `-∞`.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atBot`, there is `C_p` such
that, for every `p ≤ 2` and every `s ≤ s₀`, the `Lᵖ` norm of `jet ζ` on the window
`[s - 1, s] × [0, 1]` is at most `C_p e^{μ s}`. -/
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
    (hC : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖a z (jet ζ z)‖ ≤
      C * Real.exp (ν * z.1)) :
    ∃ Cp : ℝ, ∀ p : ℝ≥0∞, p ≤ 2 → ∀ s ≤ s₀,
      eLpNorm (jet ζ) p (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) ≤
        ENNReal.ofReal (Cp * Real.exp (μ * s)) := by
  obtain ⟨C', hC'⟩ := exists_intervalIntegral_norm_sq_le_mul_exp_atBot hS hμ hμν hdet hper ha
    hlim hζ hζper hM hC
  have hev := eventually_norm_stationaryJetCoeff_apply_le
    (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S := fun t : ℝ ↦ S t)
    (fun t ↦ by simp) hper (fun z b c ↦ by rw [ha, AlmostComplexStructure.ofComplexModule_apply])
    hlim
  obtain ⟨s₁, hs₁⟩ := eventually_atBot.1 hev
  obtain ⟨A, hA, hAu⟩ := exists_setLIntegral_enorm_jet_sq_le_mul_exp (F := F) S
  set m := min (min s₀ s₁) 0
  set E := A * ENNReal.ofReal ((8 * |C| ^ 2 + 12 * |C'|) * Real.exp (4 * |μ|)) *
    ENNReal.ofReal (Real.exp μ)
  have hfar : ∀ s ∈ Iic (s₀ - 1), s ∉ Icc (m - 3) (s₀ - 1) →
      ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (2 : ℝ) ≤
        E * ENNReal.ofReal (Real.exp (2 * (μ * s))) := by
    intro s hs hs'
    have hs2 : s < m - 3 := lt_of_not_ge fun h ↦ hs' ⟨h, hs⟩
    refine (lintegral_mono_set (Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      le_rfl)).trans ((hAu ζ hζ hζper μ |C| C' (s + 1 / 2) (fun z hz ↦ ?_)
        (fun s' hs' ↦ ?_)).trans_eq ?_)
    · have hz : z.1 ≤ m := by linarith [hz.1.2]
      have h := hs₁ z.1 (by linarith [min_le_right s₀ s₁, min_le_left (min s₀ s₁) 0]) z.2
        (jet ζ z)
      have h1 : (jet ζ z).1 = ζ z := by rw [jet_apply]
      rw [Prod.mk.eta, h1] at h
      refine h.trans (add_le_add ((hC z ?_).trans ?_) le_rfl)
      · linarith [min_le_left s₀ s₁, min_le_left (min s₀ s₁) 0]
      · exact mul_le_mul (le_abs_self C)
          (Real.exp_le_exp.2 (by nlinarith [min_le_right (min s₀ s₁) 0]))
          (Real.exp_pos _).le (abs_nonneg C)
    · refine (hC' s' (by linarith [hs'.2, min_le_left s₀ s₁, min_le_left (min s₀ s₁) 0])).trans_eq
        ?_
      ring_nf
    · simp only [E, mul_assoc]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
  obtain ⟨Cp, hCp⟩ := exists_eLpNorm_le_mul_exp_of_setLIntegral_sq_le (continuous_jet hζ)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hfar
  refine ⟨Cp * Real.exp (-μ), fun p hp s hs ↦ ?_⟩
  have h := hCp p hp (s - 1) (by simp only [mem_Iic]; linarith)
  rw [sub_add_cancel] at h
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- **Window `L^q` bounds of `ζ`, `q < ∞`, at `+∞`.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop`, for every `1 ≤ q < ∞` there is
`C_q` such that, for every `s ≥ s₀`, the `L^q` norm of `ζ` on the window `[s, s + 1] × [0, 1]` is
at most `C_q e^{-μ s}`. -/
theorem exists_eLpNorm_le_mul_exp_atTop {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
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
    (hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖a z (jet ζ z)‖ ≤
      C * Real.exp (-ν * z.1)) {q : ℝ≥0} (hq : 1 ≤ q) :
    ∃ Cq : ℝ, ∀ s ≥ s₀, eLpNorm ζ q (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cq * Real.exp (-μ * s)) := by
  obtain ⟨Cp, hCp⟩ := exists_eLpNorm_jet_le_mul_exp_atTop hS hμ hμν hdet hper ha hlim hζ hζper
    hM hC
  obtain ⟨K, hK⟩ := CylinderSobolev.exists_eLpNorm_le_mul_add_eLpNorm_jet (V := F) hq
  have hN : ∀ r ≥ s₀, eLpNorm (jet ζ) 2 (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (|Cp| * Real.exp (-μ * r)) := fun r hr ↦
    (hCp 2 le_rfl r hr).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self Cp))
  refine ⟨K * |Cp| * (Real.exp μ + 1 + Real.exp (-μ)) + |M| * Real.exp (μ * (s₀ + 1)),
    fun s hs ↦ ?_⟩
  rcases le_or_gt (s₀ + 1) s with h1 | h1
  · -- Far out, the Sobolev embedding on windows and the `L²` bounds of `jet ζ`.
    have h₁ := hN (s - 1) (by linarith)
    rw [sub_add_cancel] at h₁
    have h₃ := hN (s + 1) (by linarith)
    rw [show s + 1 + 1 = s + 2 by ring] at h₃
    refine (hK ζ hζ hζper s).trans ((mul_le_mul' le_rfl
      (add_le_add (add_le_add h₁ (hN s (by linarith))) h₃)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have e₁ : Real.exp (-μ * (s - 1)) = Real.exp μ * Real.exp (-μ * s) := by
      rw [← Real.exp_add]; ring_nf
    have e₃ : Real.exp (-μ * (s + 1)) = Real.exp (-μ) * Real.exp (-μ * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [e₁, e₃, add_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · -- Near `s₀`, the bound `‖ζ‖ ≤ M` on a window of measure one.
    refine (eLpNorm_le_of_ae_bound hζ.continuous.aestronglyMeasurable (C := |M|)
      (ae_restrict_of_forall_mem
      (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
        (hM z (hs.trans hz.1.1)).trans (le_abs_self M))).trans ?_
    rw [Measure.restrict_apply_univ, Real.volume_prod_Icc_zero_one, Real.volume_Icc,
      add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : 1 ≤ Real.exp (μ * (s₀ + 1)) * Real.exp (-μ * s) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc |M| ≤ |M| * (Real.exp (μ * (s₀ + 1)) * Real.exp (-μ * s)) :=
          le_mul_of_one_le_right (abs_nonneg M) h
      _ ≤ _ := by
          rw [add_mul]
          exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

/-- **Window `L^q` bounds of `ζ`, `q < ∞`, at `-∞`.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atBot`, for every `1 ≤ q < ∞` there is
`C_q` such that, for every `s ≤ s₀`, the `L^q` norm of `ζ` on the window `[s - 1, s] × [0, 1]` is
at most `C_q e^{μ s}`. -/
theorem exists_eLpNorm_le_mul_exp_atBot {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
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
    (hC : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖a z (jet ζ z)‖ ≤
      C * Real.exp (ν * z.1)) {q : ℝ≥0} (hq : 1 ≤ q) :
    ∃ Cq : ℝ, ∀ s ≤ s₀, eLpNorm ζ q (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cq * Real.exp (μ * s)) := by
  obtain ⟨Cp, hCp⟩ := exists_eLpNorm_jet_le_mul_exp_atBot hS hμ hμν hdet hper ha hlim hζ hζper
    hM hC
  obtain ⟨K, hK⟩ := CylinderSobolev.exists_eLpNorm_le_mul_add_eLpNorm_jet (V := F) hq
  have hN : ∀ r ≤ s₀, eLpNorm (jet ζ) 2 (volume.restrict (Icc (r - 1) r ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (|Cp| * Real.exp (μ * r)) := fun r hr ↦
    (hCp 2 le_rfl r hr).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self Cp))
  refine ⟨K * |Cp| * (Real.exp (-μ) + 1 + Real.exp μ) + |M| * Real.exp (-μ * (s₀ - 1)),
    fun s hs ↦ ?_⟩
  rcases le_or_gt s (s₀ - 1) with h1 | h1
  · -- Far out, the Sobolev embedding on windows and the `L²` bounds of `jet ζ`.
    have h := hK ζ hζ hζper (s - 1)
    rw [sub_add_cancel, show s - 1 + 2 = s + 1 by ring] at h
    have h₃ := hN (s + 1) (by linarith)
    rw [add_sub_cancel_right] at h₃
    refine h.trans ((mul_le_mul' le_rfl
      (add_le_add (add_le_add (hN (s - 1) (by linarith)) (hN s hs)) h₃)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have e₁ : Real.exp (μ * (s - 1)) = Real.exp (-μ) * Real.exp (μ * s) := by
      rw [← Real.exp_add]; ring_nf
    have e₃ : Real.exp (μ * (s + 1)) = Real.exp μ * Real.exp (μ * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [e₁, e₃, add_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · -- Near `s₀`, the bound `‖ζ‖ ≤ M` on a window of measure one.
    refine (eLpNorm_le_of_ae_bound hζ.continuous.aestronglyMeasurable (C := |M|)
      (ae_restrict_of_forall_mem
      (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
        (hM z (hz.1.2.trans hs)).trans (le_abs_self M))).trans ?_
    rw [Measure.restrict_apply_univ, Real.volume_prod_Icc_zero_one, Real.volume_Icc,
      sub_sub_cancel, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : 1 ≤ Real.exp (-μ * (s₀ - 1)) * Real.exp (μ * s) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc |M| ≤ |M| * (Real.exp (-μ * (s₀ - 1)) * Real.exp (μ * s)) :=
          le_mul_of_one_le_right (abs_nonneg M) h
      _ ≤ _ := by
          rw [add_mul]
          exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

end SymplecticGeometry.Floer

end
