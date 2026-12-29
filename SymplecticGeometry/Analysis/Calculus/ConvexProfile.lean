/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Flat convex profiles with a prescribed lower bound on `Λ'' / Λ'`

This file constructs a smooth function `Λ : ℝ → ℝ` that vanishes, with its derivative, on
`(-∞, t₀]`, has positive derivative after `t₀`, satisfies `max (L t) 0 * Λ' t ≤ Λ'' t` on all
of `ℝ` for a given function `L` that is bounded above on bounded intervals, hence `Λ'' ≥ 0`, has
`Λ' ≥ A` and so `Λ t ≥ A * (t - b)` from a given point `b > t₀` on, and is controlled by its
derivative: `Λ t ≤ (t - t₀) * Λ' t` for `t > t₀`.

## Main results

* `SymplecticGeometry.IsConvexProfile`: the properties of the profile, as named fields.
* `SymplecticGeometry.IsConvexProfile.deriv_deriv_nonneg`: such a profile has `Λ'' ≥ 0`.
* `SymplecticGeometry.exists_isConvexProfile`: the profile `Λ` exists.

## Construction

Take a smooth majorant `g > max L 0` (`exists_contMDiffMap_forall_lt`) and its primitive `G` from
`t₀`, smooth by Tau Ceti's `ContDiff.contDiff_add_one_integral`. Then
`Λ' = expNegInvGlue (t - t₀) * exp (c + G t)` is smooth (`expNegInvGlue.contDiff_sub_mul_exp`),
and its derivative (`expNegInvGlue.hasDerivAt_sub_mul_exp`) is
`Λ' t * ((t - t₀)⁻¹ ^ 2 + g t) ≥ max (L t) 0 * Λ' t`; a large constant `c` gives `Λ' ≥ A` from
`b` on. `Λ` is the primitive of `Λ'` from `t₀`. `Λ'` is monotone on `[t₀, ∞)`, which gives the
last estimate (Tau Ceti's `MonotoneOn.mul_sub_le_intervalIntegral`, from `t` to `t₀`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Theorem 7.3.1, the context in which this profile is used.
-/

public section

open Set Filter Real
open scoped Topology Manifold ContDiff

namespace SymplecticGeometry

/-- `Λ : ℝ → ℝ` is a flat convex profile from `t₀`, with lower bound `L` for `Λ'' / Λ'`
after `t₀` and slope `A` from `b` on: it is smooth, vanishes together with its derivative on
`(-∞, t₀]`, is nonnegative with nonnegative derivative, has positive derivative after `t₀`,
satisfies `max (L t) 0 * Λ' t ≤ Λ'' t` for every `t`, has `Λ' ≥ A` and `A * (t - b) ≤ Λ t`
on `[b, ∞)`, and satisfies `Λ t ≤ (t - t₀) * Λ' t` for `t > t₀`. -/
structure IsConvexProfile (t₀ b A : ℝ) (L Λ : ℝ → ℝ) : Prop where
  /-- `Λ` is smooth. -/
  contDiff : ContDiff ℝ ∞ Λ
  /-- `Λ` vanishes on `(-∞, t₀]`. -/
  eqOn_zero : EqOn Λ 0 (Iic t₀)
  /-- `Λ'` vanishes on `(-∞, t₀]`. -/
  eqOn_deriv_zero : EqOn (deriv Λ) 0 (Iic t₀)
  /-- `Λ` is nonnegative. -/
  nonneg (t : ℝ) : 0 ≤ Λ t
  /-- `Λ'` is nonnegative. -/
  deriv_nonneg (t : ℝ) : 0 ≤ deriv Λ t
  /-- `Λ'` is positive after `t₀`. -/
  deriv_pos {t : ℝ} (ht : t₀ < t) : 0 < deriv Λ t
  /-- The bound `max (L t) 0 * Λ' t ≤ Λ'' t`, at every `t`. -/
  max_mul_deriv_le (t : ℝ) : max (L t) 0 * deriv Λ t ≤ deriv (deriv Λ) t
  /-- `A ≤ Λ'` on `[b, ∞)`. -/
  le_deriv {t : ℝ} (ht : b ≤ t) : A ≤ deriv Λ t
  /-- `A * (t - b) ≤ Λ t` on `[b, ∞)`. -/
  mul_sub_le {t : ℝ} (ht : b ≤ t) : A * (t - b) ≤ Λ t
  /-- `Λ t ≤ (t - t₀) * Λ' t` after `t₀`. -/
  le_sub_mul_deriv {t : ℝ} (ht : t₀ < t) : Λ t ≤ (t - t₀) * deriv Λ t

namespace IsConvexProfile

variable {t₀ b A : ℝ} {L Λ : ℝ → ℝ}

/-- A flat convex profile is convex: `0 ≤ Λ''` everywhere. -/
theorem deriv_deriv_nonneg (h : IsConvexProfile t₀ b A L Λ) (t : ℝ) :
    0 ≤ deriv (deriv Λ) t :=
  (mul_nonneg (le_max_right _ _) (h.deriv_nonneg t)).trans (h.max_mul_deriv_le t)

end IsConvexProfile

/-- For `t₀ < b`, any `A`, and any `L : ℝ → ℝ` bounded above on bounded intervals, there is a flat
convex profile from `t₀` with lower bound `L` for `Λ'' / Λ'` after `t₀` and slope `A` from `b`
on. -/
theorem exists_isConvexProfile {t₀ b A : ℝ} (hb : t₀ < b) {L : ℝ → ℝ}
    (hL : ∀ c d, BddAbove (L '' Icc c d)) :
    ∃ Λ : ℝ → ℝ, IsConvexProfile t₀ b A L Λ := by
  -- A smooth majorant `g` of `max L 0`, and its primitive `G` from `t₀`.
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_lt 𝓘(ℝ) (f := fun t ↦ max (L t) 0) fun x ↦ by
    obtain ⟨c, hc⟩ := hL (x - 1) (x + 1)
    refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), max c 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact max_le_max (hc (mem_image_of_mem L hy)) le_rfl
  have hgs : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 g.contMDiff
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ (le_max_right _ _).trans (hg t).le
  set G : ℝ → ℝ := fun u ↦ ∫ s in t₀..u, g s
  have hG : ∀ t, HasDerivAt G (g t) t := fun t ↦
    (hgs.continuous.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hG0 : ∀ t, t₀ ≤ t → 0 ≤ G t := fun t ht ↦
    intervalIntegral.integral_nonneg ht fun u _ ↦ hg0 u
  -- The derivative `D` of the profile.
  set c : ℝ := (b - t₀)⁻¹ + Real.log (max A 1) with hc
  set D : ℝ → ℝ := fun t ↦ expNegInvGlue (t - t₀) * exp (c + G t) with hDdef
  have hDs : ContDiff ℝ ∞ D := expNegInvGlue.contDiff_sub_mul_exp t₀
    (contDiff_const.add ((hgs.contDiff_add_one_integral t₀).of_le le_self_add))
  have hD' : ∀ t, HasDerivAt D (D t * ((t - t₀)⁻¹ ^ 2 + g t)) t := fun t ↦
    expNegInvGlue.hasDerivAt_sub_mul_exp t₀ ((hG t).const_add c)
  have hD0 : ∀ t, t ≤ t₀ → D t = 0 := fun t ht ↦ by
    simp [hDdef, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht)]
  have hDnn : ∀ t, 0 ≤ D t := fun t ↦ mul_nonneg (expNegInvGlue.nonneg _) (exp_pos _).le
  have hDpos : ∀ t, t₀ < t → 0 < D t := fun t ht ↦
    mul_pos (expNegInvGlue.pos_of_pos (sub_pos.2 ht)) (exp_pos _)
  -- `D` is monotone on `[t₀, ∞)`.
  have hDmono : MonotoneOn D (Ici t₀) :=
    TauCeti.monotoneOn_of_hasDerivAt_nonneg (convex_Ici t₀) (fun t _ ↦ hD' t) fun t _ ↦
      mul_nonneg (hDnn t) (add_nonneg (by positivity) (hg0 t))
  -- `D ≥ A` on `[b, ∞)`.
  have hDA : ∀ t, b ≤ t → A ≤ D t := fun t ht ↦ by
    have ht₀ : t₀ < t := hb.trans_le ht
    have hDt : D t = exp (-(t - t₀)⁻¹ + (c + G t)) := by
      simp only [hDdef, expNegInvGlue, not_le.2 (sub_pos.2 ht₀), ite_false, ← exp_add]
    rw [hDt]
    calc A ≤ max A 1 := le_max_left _ _
      _ = exp (-(b - t₀)⁻¹ + c) := by
          rw [hc, neg_add_cancel_left, exp_log (lt_max_of_lt_right one_pos)]
      _ ≤ exp (-(t - t₀)⁻¹ + (c + G t)) := by
          refine exp_le_exp.2 ?_
          have : (t - t₀)⁻¹ ≤ (b - t₀)⁻¹ :=
            inv_anti₀ (sub_pos.2 hb) (sub_le_sub_right ht t₀)
          linarith [hG0 t ht₀.le]
  -- The profile `Λ`, the primitive of `D` from `t₀`.
  set Λ : ℝ → ℝ := fun u ↦ ∫ s in t₀..u, D s with hΛdef
  have hΛs : ContDiff ℝ ∞ Λ := (hDs.contDiff_add_one_integral t₀).of_le le_self_add
  have hderiv : deriv Λ = D := funext (hDs.continuous.deriv_integral D t₀)
  have hΛ0 : ∀ t, t ≤ t₀ → Λ t = 0 := fun t ht ↦ by
    simp only [hΛdef]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ hD0 u ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_ge ht] at hu
    exact hu.2
  have hΛnn : ∀ t, 0 ≤ Λ t := fun t ↦ by
    rcases le_total t₀ t with h | h
    · exact intervalIntegral.integral_nonneg h fun u _ ↦ hDnn u
    · exact (hΛ0 t h).ge
  have hΛ'nn : ∀ t, 0 ≤ deriv Λ t := fun t ↦ (congrFun hderiv t).trans_ge (hDnn t)
  -- `Λ'' = D * ((t - t₀)⁻¹ ^ 2 + g) ≥ max L 0 * Λ'`, also where `D` vanishes.
  have hΛ'' : ∀ t, max (L t) 0 * deriv Λ t ≤ deriv (deriv Λ) t := fun t ↦ by
    rw [hderiv, (hD' t).deriv]
    nlinarith [(hg t).le, sq_nonneg (t - t₀)⁻¹, hDnn t]
  refine ⟨Λ, hΛs, fun t ht ↦ hΛ0 t ht, fun t ht ↦ (congrFun hderiv t).trans (hD0 t ht), hΛnn,
    hΛ'nn, fun ht ↦ hderiv ▸ hDpos _ ht, hΛ'', fun ht ↦ hderiv ▸ hDA _ ht, fun {t} ht ↦ ?_,
    fun {t} ht ↦ ?_⟩
  -- `A * (t - b) ≤ Λ t - Λ b` on `[b, ∞)`, by the mean value inequality.
  · have := (convex_Ici b).mul_sub_le_image_sub_of_le_deriv hΛs.continuous.continuousOn
      (hΛs.differentiable (by simp)).differentiableOn
      (fun s hs ↦ hderiv ▸ hDA s (interior_subset hs)) b self_mem_Ici t ht ht
    linarith [hΛnn b]
  · have := (hDmono.mono (uIcc_of_ge ht.le ▸ Icc_subset_Ici_self :
      uIcc t t₀ ⊆ Ici t₀)).mul_sub_le_intervalIntegral
    rw [intervalIntegral.integral_symm] at this
    rw [hderiv]
    linarith

end SymplecticGeometry

end
