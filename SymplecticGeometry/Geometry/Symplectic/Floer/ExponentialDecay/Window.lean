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
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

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
form, with constants `C_q`, and so does the `Lᵖ` norm of `jet ζ` for every `p < ∞`, with
constants `C_p` that depend on `p`.

## Main results

* `SymplecticGeometry.Floer.exists_setLIntegral_enorm_jet_rpow_le_stationaryJetCoeff`: for
  `1 < p < ∞`, the local `Lᵖ` estimate on a window for the stationary operator of `S`.
* `SymplecticGeometry.Floer.exists_setLIntegral_enorm_jet_sq_le_mul_exp`: the local `L²` estimate
  on a window, for a map on which the stationary operator is bounded by `R e^{κ s} + ‖ζ‖` and
  whose slices have `L²` norms at most `Q e^{2 κ s}`.
* `SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop`: the window bounds at `+∞`.
* `SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atBot`: the window bounds at `-∞`.
* `SymplecticGeometry.Floer.exists_eLpNorm_le_mul_exp_atTop`,
  `SymplecticGeometry.Floer.exists_eLpNorm_le_mul_exp_atBot`: for every `1 ≤ q < ∞`, the
  `L^q` norm of `ζ` itself on the same windows is at most `C_q e^{∓μ s}`.
* `SymplecticGeometry.Floer.exists_setLIntegral_enorm_jet_rpow_le_mul_exp`: for `1 < p < ∞`,
  the local `Lᵖ` estimate on a window, for a map on which the stationary operator is bounded by
  `R e^{κ s} + ‖ζ‖` and whose `Lᵖ` integral on the wider window is at most `Q e^{p κ c}`.
* `SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top`,
  `SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atBot_of_ne_top`: for every `p < ∞`,
  the `Lᵖ` norm of `jet ζ` on the same windows is at most `C_p e^{∓μ s}`.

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
`MeasureTheory.exists_eLpNorm_le_mul_exp_of_setLIntegral_rpow_le`.

The `L^q` bounds of `ζ` follow from the `L²` bounds of `jet ζ` on the window and its two
neighbours by the Sobolev embedding on windows of the cylinder, through
`TauCeti.CylinderSobolev.exists_eLpNorm_le_mul_exp_of_eLpNorm_jet_le`, which bounds the windows
next to `s₀`, where a neighbour leaves the range of the hypotheses, by the continuity of `ζ`; at
`-∞` the windows `[s - 1, s] × [0, 1]` are reindexed as `[r, r + 1] × [0, 1]`.

For `p < ∞`, the local estimate is used again, with the exponent `P = max p 2`: the `L^P` bounds
of `ζ` on four unit windows (`MeasureTheory.setLIntegral_Ioo_prod_Icc_le_four_mul`) bound its
`L^P` integral on the wider window, and
`MeasureTheory.exists_eLpNorm_le_mul_exp_of_setLIntegral_rpow_le`
treats the windows near `s₀` and the exponents `p < P`.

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

/-- **The local `Lᵖ` estimate for a stationary operator.** For `1 < p < ∞` there is a constant `A`
such that every `C¹` map `ζ`, `1`-periodic in `t`, satisfies, for every `c`,
`∫_{(c - 1, c + 1) × [0, 1]} ‖jet ζ‖ᵖ ≤ A (∫_{(c - 2, c + 2) × [0, 1]} ‖∂ₛζ + i (∂ₜζ - S_t ζ)‖ᵖ +
∫_{(c - 2, c + 2) × [0, 1]} ‖ζ‖ᵖ)`. -/
theorem exists_setLIntegral_enorm_jet_rpow_le_stationaryJetCoeff
    (S : C(AddCircle (1 : ℝ), F →L[ℝ] F)) {p : ℝ≥0} (hp : 1 < p) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      ∀ c : ℝ, ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (p : ℝ) ≤
        A * ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
            ‖stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
              (fun t : ℝ ↦ S t) z (jet ζ z)‖ₑ ^ (p : ℝ)) +
          ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ζ z‖ₑ ^ (p : ℝ)) := by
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
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  have h2 : (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  obtain ⟨A₀, hA₀, hA₀u⟩ := CylinderSobolev.exists_setLIntegral_jet_le (F := F) hp
  exact ⟨A₀ * (2 ^ ((p : ℝ) - 1) + (2 ^ ((p : ℝ) - 1) * (‖S‖₊ : ℝ≥0∞) ^ (p : ℝ) + 1)),
    ENNReal.mul_ne_top hA₀ (ENNReal.add_ne_top.2 ⟨h2, ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top h2 (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top),
        ENNReal.one_ne_top⟩⟩),
    fun ζ hζ hper c ↦ CylinderSobolev.setLIntegral_window_jet_le hp hMc hM hBK hA₀u hζ hper c⟩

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
  obtain ⟨A, hA, hAu⟩ :=
    exists_setLIntegral_enorm_jet_rpow_le_stationaryJetCoeff S (p := 2) one_lt_two
  refine ⟨A, hA, fun ζ hζ hper κ R Q c hpt hQ ↦ ?_⟩
  have h := hAu ζ hζ hper c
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
  obtain ⟨Cp, hCp⟩ := exists_eLpNorm_le_mul_exp_of_setLIntegral_rpow_le (continuous_jet hζ)
    (p₀ := 2) two_ne_zero
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    (by simpa only [NNReal.coe_ofNat] using hfar)
  exact ⟨Cp, fun p hp s hs ↦ hCp p (hp.trans_eq (by simp)) s hs⟩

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
  obtain ⟨Cp, hCp⟩ := exists_eLpNorm_le_mul_exp_of_setLIntegral_rpow_le (continuous_jet hζ)
    (p₀ := 2) two_ne_zero
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    (by simpa only [NNReal.coe_ofNat] using hfar)
  refine ⟨Cp * Real.exp (-μ), fun p hp s hs ↦ ?_⟩
  have h := hCp p (hp.trans_eq (by simp)) (s - 1) (by simp only [mem_Iic]; linarith)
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
  refine CylinderSobolev.exists_eLpNorm_le_mul_exp_of_eLpNorm_jet_le hq hζ hζper (T := Ici s₀)
    (s₁ := s₀) (s₂ := s₀ + 1) (fun r hr hr' ↦ ?_) (fun r hr ↦ hCp 2 le_rfl r hr) |>.imp
    fun Cq hCq s hs ↦ hCq s (mem_Ici.2 hs)
  have h : s₀ + 1 < r := lt_of_not_ge fun h ↦ hr' ⟨hr, h⟩
  exact ⟨mem_Ici.2 (by linarith), mem_Ici.2 (by linarith)⟩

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
  -- The windows `[s - 1, s] × [0, 1]`, `s ≤ s₀`, are the windows `[r, r + 1] × [0, 1]`,
  -- `r ≤ s₀ - 1`.
  have hT : ∀ r ∈ Iic (s₀ - 1), r ∉ Icc (s₀ - 2) (s₀ - 1) → r - 1 ∈ Iic (s₀ - 1) ∧
      r + 1 ∈ Iic (s₀ - 1) := fun r hr hr' ↦ by
    have h : r < s₀ - 2 := lt_of_not_ge fun h ↦ hr' ⟨h, hr⟩
    exact ⟨mem_Iic.2 (by linarith), mem_Iic.2 (by linarith)⟩
  have hjet : ∀ r ∈ Iic (s₀ - 1), eLpNorm (jet ζ) 2 (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cp * Real.exp μ * Real.exp (μ * r)) := fun r hr ↦ by
    have h := hCp 2 le_rfl (r + 1) (by linarith [mem_Iic.1 hr])
    rw [add_sub_cancel_right] at h
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [mul_add, mul_one, Real.exp_add]
    ring
  obtain ⟨Cq, hCq⟩ :=
    CylinderSobolev.exists_eLpNorm_le_mul_exp_of_eLpNorm_jet_le hq hζ hζper hT hjet
  refine ⟨Cq * Real.exp (-μ), fun s hs ↦ ?_⟩
  have h := hCq (s - 1) (mem_Iic.2 (by linarith))
  rw [sub_add_cancel] at h
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- **The local `Lᵖ` estimate near an exponentially decaying end.** For `1 < p < ∞` there is a
constant `A` such that, if `ζ` is `C¹` and `1`-periodic in `t`, and on `(c - 2, c + 2) × [0, 1]`
both `‖∂ₛζ + i (∂ₜζ - S_t ζ)‖ ≤ R e^{κ s} + ‖ζ‖` and `∫_{(c - 2, c + 2) × [0, 1]} ‖ζ‖ᵖ ≤
Q e^{p κ c}` hold, then
`∫_{(c - 1, c + 1) × [0, 1]} ‖jet ζ‖ᵖ ≤ A (4 |R|ᵖ + |Q|) e^{2 p |κ|} e^{p κ c}`. -/
theorem exists_setLIntegral_enorm_jet_rpow_le_mul_exp (S : C(AddCircle (1 : ℝ), F →L[ℝ] F))
    {p : ℝ≥0} (hp : 1 < p) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      ∀ κ R Q c : ℝ,
      (∀ z ∈ Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
        ‖stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t)
          z (jet ζ z)‖ ≤ R * Real.exp (κ * z.1) + ‖ζ z‖) →
      (∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ζ z‖ₑ ^ (p : ℝ) ≤
        ENNReal.ofReal (Q * Real.exp (p * (κ * c)))) →
      ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (p : ℝ) ≤
        A * ENNReal.ofReal ((4 * |R| ^ (p : ℝ) + |Q|) * Real.exp (2 * p * |κ|)) *
          ENNReal.ofReal (Real.exp (p * (κ * c))) := by
  set M := stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun t : ℝ ↦ S t)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  have h2 : (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  obtain ⟨A, hA, hAu⟩ := exists_setLIntegral_enorm_jet_rpow_le_stationaryJetCoeff S hp
  refine ⟨A * (2 ^ ((p : ℝ) - 1) + 1), ENNReal.mul_ne_top hA
    (ENNReal.add_ne_top.2 ⟨h2, ENNReal.one_ne_top⟩), fun ζ hζ hper κ R Q c hpt hQ ↦ ?_⟩
  -- On the wide window, `e^{κ s} ≤ Y`.
  set Y := Real.exp (κ * c + 2 * |κ|)
  have hY : ∀ x ∈ Ioo (c - 2) (c + 2), Real.exp (κ * x) ≤ Y := fun x hx ↦ by
    refine Real.exp_le_exp.2 ?_
    have h1 : |x - c| ≤ 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : κ * (x - c) ≤ |κ| * 2 :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    linarith
  set W := Ioo (c - 2) (c + 2) ×ˢ Icc (0 : ℝ) 1
  set U := ∫⁻ z in W, ‖ζ z‖ₑ ^ (p : ℝ)
  set X := ENNReal.ofReal (|R| * Y) ^ (p : ℝ) with hX_def
  set e := ENNReal.ofReal (Real.exp (p * (κ * c)))
  have hD : ∫⁻ z in W, ‖M z (jet ζ z)‖ₑ ^ (p : ℝ) ≤ 2 ^ ((p : ℝ) - 1) * (4 * X + U) := by
    calc ∫⁻ z in W, ‖M z (jet ζ z)‖ₑ ^ (p : ℝ)
        ≤ ∫⁻ z in W, 2 ^ ((p : ℝ) - 1) * (X + ‖ζ z‖ₑ ^ (p : ℝ)) := by
          refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Icc) fun z hz ↦ ?_
          have h1 : ‖M z (jet ζ z)‖ ≤ ‖|R| * Y‖ + ‖ζ z‖ := by
            rw [Real.norm_of_nonneg (by positivity)]
            exact (hpt z hz).trans (add_le_add
              ((mul_le_mul_of_nonneg_right (le_abs_self R) (Real.exp_pos _).le).trans
                (mul_le_mul_of_nonneg_left (hY z.1 hz.1) (abs_nonneg R))) le_rfl)
          refine (ENNReal.enorm_rpow_le_two_rpow_mul_add_of_norm_le_add h1 hp1).trans_eq ?_
          rw [Real.eNorm_of_nonneg (by positivity)]
      _ = 2 ^ ((p : ℝ) - 1) * (4 * X + U) := by
          rw [lintegral_const_mul' _ _ h2, lintegral_add_left measurable_const, setLIntegral_const,
            Real.volume_prod_Icc_zero_one, Real.volume_Ioo, show c + 2 - (c - 2) = 4 by ring,
            ENNReal.ofReal_ofNat, mul_comm X]
  have hX : X = ENNReal.ofReal (|R| ^ (p : ℝ) * Real.exp (2 * p * |κ|)) * e := by
    rw [hX_def, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
      ← Real.exp_add]
    congr 3
    ring
  have hU : U ≤ ENNReal.ofReal (|Q| * Real.exp (2 * p * |κ|)) * e := by
    refine hQ.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self Q)
      (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by positivity)))
      (Real.exp_pos _).le (abs_nonneg Q))
  calc ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (p : ℝ)
      ≤ A * ((∫⁻ z in W, ‖M z (jet ζ z)‖ₑ ^ (p : ℝ)) + U) := hAu ζ hζ hper c
    _ ≤ A * (2 ^ ((p : ℝ) - 1) * (4 * X + U) + U) := by gcongr
    _ ≤ A * ((2 ^ ((p : ℝ) - 1) + 1) * (4 * X + U)) := by
        gcongr
        rw [add_mul, one_mul]
        gcongr
        exact le_add_self
    _ ≤ A * ((2 ^ ((p : ℝ) - 1) + 1) *
          (ENNReal.ofReal ((4 * |R| ^ (p : ℝ) + |Q|) * Real.exp (2 * p * |κ|)) * e)) := by
        gcongr
        have hsplit : ENNReal.ofReal ((4 * |R| ^ (p : ℝ) + |Q|) * Real.exp (2 * p * |κ|)) * e =
            4 * (ENNReal.ofReal (|R| ^ (p : ℝ) * Real.exp (2 * p * |κ|)) * e) +
              ENNReal.ofReal (|Q| * Real.exp (2 * p * |κ|)) * e := by
          rw [show (4 * |R| ^ (p : ℝ) + |Q|) * Real.exp (2 * p * |κ|) =
              4 * (|R| ^ (p : ℝ) * Real.exp (2 * p * |κ|)) + |Q| * Real.exp (2 * p * |κ|) by ring,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
          ring
        rw [hsplit, ← hX]
        exact add_le_add_right hU _
    _ = _ := by ring

/-- **Window `Lᵖ` bounds of `jet ζ`, `p < ∞`, at `+∞`.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop`, for every `p < ∞`, in particular
every `1 ≤ p < ∞`, there is `C_p` such that, for every `s ≥ s₀`, the `Lᵖ` norm of `jet ζ` on the
window `[s, s + 1] × [0, 1]` is at most `C_p e^{-μ s}`. -/
theorem exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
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
      C * Real.exp (-ν * z.1)) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ∃ Cp : ℝ, ∀ s ≥ s₀, eLpNorm (jet ζ) p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cp * Real.exp (-μ * s)) := by
  -- The bound for the exponent `P = max p 2` gives it for `p` on windows of measure one.
  set P : ℝ≥0 := max p.toNNReal 2
  have hP : 1 < P := one_lt_two.trans_le (le_max_right _ _)
  have hP0 : (0 : ℝ) < P := by positivity
  have hPne : P ≠ 0 := (zero_lt_one.trans hP).ne'
  have hpP : p ≤ P := (ENNReal.coe_toNNReal hp).symm.le.trans
    (ENNReal.coe_le_coe.2 (le_max_left _ _))
  obtain ⟨Cq, hCq⟩ := exists_eLpNorm_le_mul_exp_atTop hS hμ hμν hdet hper ha hlim hζ hζper hM hC
    hP.le
  have hev := eventually_norm_stationaryJetCoeff_apply_le
    (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S := fun t : ℝ ↦ S t)
    (fun t ↦ by simp) hper (fun z b c ↦ by rw [ha, AlmostComplexStructure.ofComplexModule_apply])
    hlim
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hev
  obtain ⟨A, hA, hAu⟩ := exists_setLIntegral_enorm_jet_rpow_le_mul_exp (F := F) S hP
  set m := max (max s₀ s₁) 0
  set Q := 4 * (|Cq| ^ (P : ℝ) * Real.exp (2 * P * μ))
  -- The `L^P` bounds of `ζ` on the windows of width four.
  have hwide : ∀ c, s₀ ≤ c - 2 → ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ζ z‖ₑ ^ (P : ℝ) ≤
      ENNReal.ofReal (Q * Real.exp (P * (-μ * c))) := by
    intro c hc
    refine (setLIntegral_Ioo_prod_Icc_le_four_mul (B := ENNReal.ofReal (|Cq| ^ (P : ℝ) *
      Real.exp (2 * P * μ) * Real.exp (P * (-μ * c)))) fun r hr ↦ ?_).trans_eq ?_
    · have hr' : c - 2 ≤ r := by
        simp only [mem_insert_iff, mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> linarith
      rw [← eLpNorm_nnreal_pow_eq_lintegral hPne hζ.continuous.aestronglyMeasurable]
      calc eLpNorm ζ P (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ^ (P : ℝ)
          ≤ ENNReal.ofReal (|Cq| * Real.exp (-μ * r)) ^ (P : ℝ) := by
            gcongr
            exact (hCq r (by linarith)).trans
              (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _))
        _ ≤ ENNReal.ofReal (|Cq| ^ (P : ℝ) * Real.exp (2 * P * μ) *
              Real.exp (P * (-μ * c))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hP0.le,
              Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
              mul_assoc (|Cq| ^ (P : ℝ)), ← Real.exp_add]
            gcongr
            nlinarith [mul_nonneg (mul_nonneg hP0.le hμ) (sub_nonneg.2 hr')]
    · rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
  set E := A * ENNReal.ofReal ((4 * |C| ^ (P : ℝ) + |Q|) * Real.exp (2 * P * |-μ|))
  have hfar : ∀ s ∈ Ici s₀, s ∉ Icc s₀ (m + 3) →
      ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (P : ℝ) ≤
        E * ENNReal.ofReal (Real.exp (P * (-μ * s))) := by
    intro s hs hs'
    have hs3 : m + 3 < s := lt_of_not_ge fun h ↦ hs' ⟨hs, h⟩
    have hc : s₀ ≤ s + 1 / 2 - 2 := by linarith [le_max_left s₀ s₁, le_max_left (max s₀ s₁) 0]
    refine (lintegral_mono_set (Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      le_rfl)).trans ((hAu ζ hζ hζper (-μ) |C| Q (s + 1 / 2) (fun z hz ↦ ?_)
        (hwide _ hc)).trans ?_)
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
    · rw [abs_abs]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      nlinarith [mul_nonneg hP0.le hμ]
  obtain ⟨Cp, hCp⟩ := exists_eLpNorm_le_mul_exp_of_setLIntegral_rpow_le (continuous_jet hζ)
    hPne (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) hfar
  exact ⟨Cp, fun s hs ↦ hCp p hpP s hs⟩

/-- **Window `Lᵖ` bounds of `jet ζ`, `p < ∞`, at `-∞`.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atBot`, for every `p < ∞`, in particular
every `1 ≤ p < ∞`, there is `C_p` such that, for every `s ≤ s₀`, the `Lᵖ` norm of `jet ζ` on the
window `[s - 1, s] × [0, 1]` is at most `C_p e^{μ s}`. -/
theorem exists_eLpNorm_jet_le_mul_exp_atBot_of_ne_top {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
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
      C * Real.exp (ν * z.1)) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ∃ Cp : ℝ, ∀ s ≤ s₀, eLpNorm (jet ζ) p (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (Cp * Real.exp (μ * s)) := by
  -- The bound for the exponent `P = max p 2` gives it for `p` on windows of measure one.
  set P : ℝ≥0 := max p.toNNReal 2
  have hP : 1 < P := one_lt_two.trans_le (le_max_right _ _)
  have hP0 : (0 : ℝ) < P := by positivity
  have hPne : P ≠ 0 := (zero_lt_one.trans hP).ne'
  have hpP : p ≤ P := (ENNReal.coe_toNNReal hp).symm.le.trans
    (ENNReal.coe_le_coe.2 (le_max_left _ _))
  obtain ⟨Cq, hCq⟩ := exists_eLpNorm_le_mul_exp_atBot hS hμ hμν hdet hper ha hlim hζ hζper hM hC
    hP.le
  have hev := eventually_norm_stationaryJetCoeff_apply_le
    (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S := fun t : ℝ ↦ S t)
    (fun t ↦ by simp) hper (fun z b c ↦ by rw [ha, AlmostComplexStructure.ofComplexModule_apply])
    hlim
  obtain ⟨s₁, hs₁⟩ := eventually_atBot.1 hev
  obtain ⟨A, hA, hAu⟩ := exists_setLIntegral_enorm_jet_rpow_le_mul_exp (F := F) S hP
  set m := min (min s₀ s₁) 0
  set Q := 4 * (|Cq| ^ (P : ℝ) * Real.exp (2 * P * μ))
  -- The `L^P` bounds of `ζ` on the windows of width four.
  have hwide : ∀ c, c + 2 ≤ s₀ → ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ζ z‖ₑ ^ (P : ℝ) ≤
      ENNReal.ofReal (Q * Real.exp (P * (μ * c))) := by
    intro c hc
    refine (setLIntegral_Ioo_prod_Icc_le_four_mul (B := ENNReal.ofReal (|Cq| ^ (P : ℝ) *
      Real.exp (2 * P * μ) * Real.exp (P * (μ * c)))) fun r hr ↦ ?_).trans_eq ?_
    · have hr' : r ≤ c + 1 := by
        simp only [mem_insert_iff, mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> linarith
      have h := hCq (r + 1) (by linarith)
      rw [add_sub_cancel_right] at h
      rw [← eLpNorm_nnreal_pow_eq_lintegral hPne hζ.continuous.aestronglyMeasurable]
      calc eLpNorm ζ P (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ^ (P : ℝ)
          ≤ ENNReal.ofReal (|Cq| * Real.exp (μ * (r + 1))) ^ (P : ℝ) := by
            gcongr
            exact h.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _))
        _ ≤ ENNReal.ofReal (|Cq| ^ (P : ℝ) * Real.exp (2 * P * μ) *
              Real.exp (P * (μ * c))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hP0.le,
              Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
              mul_assoc (|Cq| ^ (P : ℝ)), ← Real.exp_add]
            gcongr
            nlinarith [mul_nonneg (mul_nonneg hP0.le hμ) (sub_nonneg.2 hr')]
    · rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
  set E := A * ENNReal.ofReal ((4 * |C| ^ (P : ℝ) + |Q|) * Real.exp (2 * P * |μ|)) *
    ENNReal.ofReal (Real.exp (P * μ))
  have hfar : ∀ s ∈ Iic (s₀ - 1), s ∉ Icc (m - 4) (s₀ - 1) →
      ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (P : ℝ) ≤
        E * ENNReal.ofReal (Real.exp (P * (μ * s))) := by
    intro s hs hs'
    have hs4 : s < m - 4 := lt_of_not_ge fun h ↦ hs' ⟨h, hs⟩
    have hc : s + 1 / 2 + 2 ≤ s₀ := by linarith [min_le_left s₀ s₁, min_le_left (min s₀ s₁) 0]
    refine (lintegral_mono_set (Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      le_rfl)).trans ((hAu ζ hζ hζper μ |C| Q (s + 1 / 2) (fun z hz ↦ ?_)
        (hwide _ hc)).trans ?_)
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
    · rw [abs_abs]
      simp only [E, mul_assoc]
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hP0.le hμ]))
  obtain ⟨Cp, hCp⟩ := exists_eLpNorm_le_mul_exp_of_setLIntegral_rpow_le (continuous_jet hζ)
    hPne (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    hfar
  refine ⟨Cp * Real.exp (-μ), fun s hs ↦ ?_⟩
  have h := hCp p hpP (s - 1) (by simp only [mem_Iic]; linarith)
  rw [sub_add_cancel] at h
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

end SymplecticGeometry.Floer

end
