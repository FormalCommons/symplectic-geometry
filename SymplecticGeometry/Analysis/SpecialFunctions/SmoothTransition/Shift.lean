/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.NhdsSet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Increasing smooth functions of one variable that shift a compact set

Given a compact set `C` inside an open interval `(a, b)` whose translate `C + s` also lies in
`(a, b)`, this file builds a smooth `φ : ℝ → ℝ` with `φ' > -1`, vanishing near the complement of
`(a, b)` and equal to `s` near `C`. Equivalently, `x ↦ x + φ x` is a smooth function with positive
derivative, equal to the identity outside a compact subinterval of `(a, b)` and to the translation
by `s` near `C`. Such functions change the critical values of a Morse function inside a band in
Milnor's rearrangement of critical levels.

The function is a sum of two steps, from `0` to `s` below `C` and from `s` back to `0` above it.
A step that descends by `v` over an interval of length greater than `v` is taken from Tau Ceti's
`TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le`, whose derivative has absolute value at most
any prescribed `τ > v / (q - p)`; here `τ < 1`.

## Main results

* `SymplecticGeometry.exists_contDiff_step_neg_one_lt_deriv`: a smooth step from `c₀` on
  `(-∞, p]` to `c₁` on `[q, ∞)` with derivative greater than `-1`, when `c₀ - c₁ < q - p`.
* `SymplecticGeometry.exists_contDiff_eventually_eq_const_neg_one_lt_deriv`: a smooth `φ` with
  `φ' > -1`, equal to `0` near the complement of `(a, b)` and to `s` near `C`.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §4.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

/-- A smooth step from the value `c₀` on `(-∞, p]` to the value `c₁` on `[q, ∞)`, whose derivative
is greater than `-1` everywhere and vanishes outside `(p, q)`, provided that the step descends by
less than the length of the interval: `c₀ - c₁ < q - p`. -/
theorem exists_contDiff_step_neg_one_lt_deriv {p q c₀ c₁ : ℝ} (hpq : p < q)
    (h : c₀ - c₁ < q - p) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ≤ p, φ x = c₀) ∧ (∀ x, q ≤ x → φ x = c₁) ∧
      (∀ x, -1 < deriv φ x) ∧ ∀ x ∉ Ioo p q, deriv φ x = 0 := by
  have hqp : 0 < q - p := sub_pos.2 hpq
  rcases le_or_gt c₀ c₁ with h01 | h01
  · -- An ascending step: `c₁` minus a descending one, so the derivative is nonnegative.
    obtain ⟨μ, hμ, hanti, -, hμq, hμp, -, hμ0⟩ :=
      TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le (v := c₁ - c₀)
        (τ := (c₁ - c₀ + 1) / (q - p)) hpq (sub_nonneg.2 h01)
        (by rw [div_mul_cancel₀ _ hqp.ne']; linarith)
    refine ⟨fun x ↦ c₁ - μ x, contDiff_const.sub hμ, fun x hx ↦ by simp [hμp x hx],
      fun x hx ↦ by simp [hμq x hx], fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rw [deriv_const_sub]
      linarith [hanti.deriv_nonpos (x := x)]
    · rw [deriv_const_sub, hμ0 x hx, neg_zero]
  · -- A descending step, with slope of absolute value at most `τ < 1`.
    have hlt : (c₀ - c₁) / (q - p) < 1 := (div_lt_one hqp).2 h
    obtain ⟨μ, hμ, -, -, hμq, hμp, hμτ, hμ0⟩ :=
      TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le (v := c₀ - c₁)
        (τ := ((c₀ - c₁) / (q - p) + 1) / 2) hpq (sub_nonneg.2 h01.le)
        (by rw [div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hqp.ne']; linarith)
    refine ⟨fun x ↦ c₁ + μ x, contDiff_const.add hμ, fun x hx ↦ by simp [hμp x hx],
      fun x hx ↦ by simp [hμq x hx], fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rw [deriv_const_add]
      linarith [(abs_le.1 (hμτ x)).1]
    · rw [deriv_const_add, hμ0 x hx]

/-- Let `C` be a compact set of reals such that both `C` and its translate `C + s` lie in the open
interval `(a, b)`. Then there is a smooth `φ : ℝ → ℝ` with derivative greater than `-1`
everywhere, equal to `0` on a neighbourhood of the complement of `(a, b)` and to `s` on a
neighbourhood of `C`. So `x ↦ x + φ x` has positive derivative, is the identity near the
complement of `(a, b)`, and is the translation by `s` near `C`. -/
theorem exists_contDiff_eventually_eq_const_neg_one_lt_deriv {a b s : ℝ} {C : Set ℝ}
    (hC : IsCompact C) (hCab : ∀ c ∈ C, c ∈ Ioo a b ∧ c + s ∈ Ioo a b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ᶠ x in 𝓝ˢ (Ioo a b)ᶜ, φ x = 0) ∧
      (∀ᶠ x in 𝓝ˢ C, φ x = s) ∧ ∀ x, -1 < deriv φ x := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, contDiff_const, .of_forall fun _ ↦ rfl, by simp, fun x ↦ by simp⟩
  set c₁ := sInf C
  set c₂ := sSup C
  obtain ⟨⟨ha₁, -⟩, ha₁s, -⟩ := hCab c₁ (hC.sInf_mem hne)
  obtain ⟨⟨-, hb₂⟩, -, hb₂s⟩ := hCab c₂ (hC.sSup_mem hne)
  -- A margin `δ`, a quarter of the room left by `C` and `C + s` at each end of `(a, b)`.
  set δ := min (min c₁ (c₁ + s) - a) (b - max c₂ (c₂ + s)) / 4
  have hδ : 0 < δ := by
    refine div_pos (lt_min ?_ ?_) four_pos
    · exact sub_pos.2 (lt_min ha₁ ha₁s)
    · exact sub_pos.2 (max_lt hb₂ hb₂s)
  have h₁ : 4 * δ ≤ min c₁ (c₁ + s) - a := by
    rw [mul_div_cancel₀ _ four_ne_zero]; exact min_le_left _ _
  have h₂ : 4 * δ ≤ b - max c₂ (c₂ + s) := by
    rw [mul_div_cancel₀ _ four_ne_zero]; exact min_le_right _ _
  have h₁₁ := min_le_left c₁ (c₁ + s)
  have h₁₂ := min_le_right c₁ (c₁ + s)
  have h₂₁ := le_max_left c₂ (c₂ + s)
  have h₂₂ := le_max_right c₂ (c₂ + s)
  have hc : c₁ ≤ c₂ := csInf_le_csSup hne hC.bddBelow hC.bddAbove
  obtain ⟨φ₁, hφ₁, hφ₁p, hφ₁q, hφ₁', hφ₁0⟩ :=
    exists_contDiff_step_neg_one_lt_deriv (p := a + δ) (q := c₁ - δ) (c₀ := 0) (c₁ := s)
      (by linarith) (by linarith)
  obtain ⟨φ₂, hφ₂, hφ₂p, hφ₂q, hφ₂', hφ₂0⟩ :=
    exists_contDiff_step_neg_one_lt_deriv (p := c₂ + δ) (q := b - δ) (c₀ := s) (c₁ := 0)
      (by linarith) (by linarith)
  refine ⟨fun x ↦ φ₁ x + φ₂ x - s, (hφ₁.add hφ₂).sub contDiff_const, ?_, ?_, fun x ↦ ?_⟩
  · refine eventually_of_mem
      (((isOpen_Iio (a := a + δ)).union (isOpen_Ioi (a := b - δ))).mem_nhdsSet.2 fun x hx ↦ ?_)
      fun x hx ↦ ?_
    · simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with hx | hx
      · exact .inl (show x < a + δ by linarith)
      · exact .inr (show b - δ < x by linarith)
    · rcases hx with hx | hx
      · have hx : x < a + δ := hx
        simp [hφ₁p x hx.le, hφ₂p x (by linarith)]
      · have hx : b - δ < x := hx
        simp [hφ₁q x (by linarith), hφ₂q x hx.le]
  · refine eventually_of_mem
      ((isOpen_Ioo (a := c₁ - δ) (b := c₂ + δ)).mem_nhdsSet.2 fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact ⟨by linarith [csInf_le hC.bddBelow hx], by linarith [le_csSup hC.bddAbove hx]⟩
    · simp [hφ₁q x (by linarith [hx.1]), hφ₂p x (by linarith [hx.2])]
  · have hd : deriv (fun x ↦ φ₁ x + φ₂ x - s) x = deriv φ₁ x + deriv φ₂ x := by
      rw [deriv_sub_const, deriv_fun_add (hφ₁.differentiable (by simp) x)
        (hφ₂.differentiable (by simp) x)]
    rcases le_or_gt x (c₂ + δ) with hx | hx
    · rw [hd, hφ₂0 x fun h ↦ absurd h.1 (not_lt.2 hx), add_zero]
      exact hφ₁' x
    · rw [hd, hφ₁0 x fun h ↦ absurd h.2 (by linarith), zero_add]
      exact hφ₂' x

end SymplecticGeometry

end
