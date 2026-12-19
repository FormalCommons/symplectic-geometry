/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.ODE.LyapunovBilinForm

/-!
# A cone condition near a hyperbolic zero of a vector field

Let `V : E → E` vanish at `0` with derivative `A` there, and let `P` be a projection commuting
with `A`. Measure the two components of a point `z` by the quadratic forms
`ν₁ z = B₁ (P z) (P z)` and `ν₂ z = B₂ ((1 - P) z) ((1 - P) z)` of symmetric continuous bilinear
forms, where `B₁` is a strict Lyapunov form of `-A` on the range of `P`, and `B₂` is positive
definite and a strict Lyapunov form of `A` on the kernel of `P`, both with one constant `c > 0`.
This file shows that near `0` every solution of `γ' = V γ` that avoids `0` makes `ν₂ - ν₁`
strictly increase, so that the cone `{ν₂ < ν₁}` is invariant backwards in time, and that on that
cone `ν₁` strictly decreases.

Both statements come from one form, `B₂ ((1 - P) u) ((1 - P) v) - B₁ (P u) (P v)`. It is a
Lyapunov bilinear form of `A` on the whole space, so
`ContinuousLinearMap.exists_forall_half_mul_norm_sq_le_apply` bounds its derivative along `γ`
from below near `0`, once with the identity as projection, and once with `P` on the cone
`‖z‖ ≤ C * ‖P z‖`, which contains `{ν₂ < ν₁}` because `ν₂` is coercive on the kernel of `P`.

## Main results

* `ContinuousLinearMap.exists_pos_strictMonoOn_sub_and_strictAntiOn`: the cone condition.
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ContinuousLinearMap

/-- **A cone condition near a hyperbolic zero.** Let `V` vanish at `0` with derivative `A`, let
`P` be an idempotent operator commuting with `A`, and let `B₁`, `B₂` be symmetric continuous
bilinear forms with `B₁ (P v) (A (P v)) ≤ -c * ‖P v‖ ^ 2`,
`c * ‖(1 - P) v‖ ^ 2 ≤ B₂ ((1 - P) v) ((1 - P) v)` and
`c * ‖(1 - P) v‖ ^ 2 ≤ B₂ ((1 - P) v) (A ((1 - P) v))` for every `v`, where `c > 0`. Then there
is `R > 0` such that for every curve `γ` with `γ' s = V (γ s)`, `‖γ s‖ < R` and `γ s ≠ 0` for
`s ∈ [a, b]`, the function `s ↦ ν₂ (γ s) - ν₁ (γ s)` is strictly increasing on `[a, b]`, where
`ν₁ z = B₁ (P z) (P z)` and `ν₂ z = B₂ ((1 - P) z) ((1 - P) z)`; and if `ν₂ (γ b) < ν₁ (γ b)`,
then `s ↦ ν₁ (γ s)` is strictly decreasing on `[a, b]`. -/
theorem exists_pos_strictMonoOn_sub_and_strictAntiOn {V : E → E} {A P : E →L[ℝ] E}
    {B₁ B₂ : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hV0 : V 0 = 0) (hV : HasFDerivAt V A 0)
    (hP : IsIdempotentElem P) (hAP : Commute A P) (hB₁ : ∀ u v, B₁ u v = B₁ v u)
    (hB₂ : ∀ u v, B₂ u v = B₂ v u) (hc : 0 < c)
    (hB₁A : ∀ v, B₁ (P v) (A (P v)) ≤ -c * ‖P v‖ ^ 2)
    (hB₂c : ∀ v, c * ‖(1 - P) v‖ ^ 2 ≤ B₂ ((1 - P) v) ((1 - P) v))
    (hB₂A : ∀ v, c * ‖(1 - P) v‖ ^ 2 ≤ B₂ ((1 - P) v) (A ((1 - P) v))) :
    ∃ R > 0, ∀ (γ : ℝ → E) (a b : ℝ), (∀ s ∈ Icc a b, HasDerivAt γ (V (γ s)) s) →
      (∀ s ∈ Icc a b, ‖γ s‖ < R) → (∀ s ∈ Icc a b, γ s ≠ 0) →
      StrictMonoOn (fun s ↦ B₂ ((1 - P) (γ s)) ((1 - P) (γ s)) - B₁ (P (γ s)) (P (γ s)))
        (Icc a b) ∧
      (B₂ ((1 - P) (γ b)) ((1 - P) (γ b)) < B₁ (P (γ b)) (P (γ b)) →
        StrictAntiOn (fun s ↦ B₁ (P (γ s)) (P (γ s))) (Icc a b)) := by
  set Q : E →L[ℝ] E := 1 - P with hQ
  have hPP (v : E) : P (P v) = P v := by simpa using DFunLike.congr_fun hP.eq v
  have hQP (v : E) : Q (P v) = 0 := by simp [hQ, hPP]
  have hPA (v : E) : P (A v) = A (P v) := by simpa using DFunLike.congr_fun hAP.eq.symm v
  have hQA (v : E) : Q (A v) = A (Q v) := by simp [hQ, hPA]
  have hnorm (v : E) : ‖v‖ ≤ ‖P v‖ + ‖Q v‖ :=
    calc ‖v‖ = ‖P v + Q v‖ := by simp [hQ]
      _ ≤ ‖P v‖ + ‖Q v‖ := norm_add_le _ _
  -- The form `B₂ (Q u) (Q v) - B₁ (P u) (P v)` is a Lyapunov bilinear form of `A`.
  set B : E →L[ℝ] E →L[ℝ] ℝ := B₂.bilinearComp Q Q - B₁.bilinearComp P P with hBdef
  have hB (u v : E) : B u v = B₂ (Q u) (Q v) - B₁ (P u) (P v) := by simp [hBdef]
  have hBsymm (u v : E) : B u v = B v u := by rw [hB, hB, hB₁, hB₂]
  have hBA (v : E) : c / 2 * ‖v‖ ^ 2 ≤ B v (A v) := by
    rw [hB, hPA, hQA]
    have h₁ := hB₁A v
    have h₂ := hB₂A v
    have h₃ := hnorm v
    nlinarith [mul_le_mul h₃ h₃ (norm_nonneg v) (by positivity), sq_nonneg (‖P v‖ - ‖Q v‖)]
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    exists_forall_half_mul_norm_sq_le_apply (half_pos hc) hBA (Commute.one_right A) hV0 hV 1
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    exists_forall_half_mul_norm_sq_le_apply (half_pos hc) hBA hAP hV0 hV (2 + ‖B₁‖ / c)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun γ a b hγ hR h0 ↦ ?_⟩
  -- Item 1: the derivative of `B (γ s) (γ s)` is `2 * B (γ s) (V (γ s)) > 0`.
  have hd (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun s ↦ B (γ s) (γ s)) (2 * B (γ s) (V (γ s))) s := by
    simpa using (hasDerivAt_neg_apply_self_comp (B := -B) (fun u v ↦ by simp [hBsymm u v]) 1
      (hγ s hs))
  have hmono : StrictMonoOn (fun s ↦ B (γ s) (γ s)) (Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
      (f' := fun s ↦ 2 * B (γ s) (V (γ s)))
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · exact (hd s (interior_subset hs)).hasDerivWithinAt
    · have hs' := interior_subset hs
      have h := h₁ (γ s) ((hR s hs').trans_le (min_le_left _ _)) (by simp)
      simp only [one_apply_eq_self] at h
      have := mul_pos (by positivity : 0 < c / 2 / 2) (pow_pos (norm_pos_iff.2 (h0 s hs')) 2)
      nlinarith
  refine ⟨by simpa only [hB] using hmono, fun hb ↦ ?_⟩
  -- Item 2: on the cone `B (γ s) (γ s) < 0`, the norm of `γ s` is controlled by `‖P (γ s)‖`.
  have hcone (s : ℝ) (hs : s ∈ Icc a b) : ‖γ s‖ ≤ (2 + ‖B₁‖ / c) * ‖P (γ s)‖ := by
    have hbs : b ∈ Icc a b := ⟨hs.1.trans hs.2, le_rfl⟩
    have hlt : B₂ (Q (γ s)) (Q (γ s)) < B₁ (P (γ s)) (P (γ s)) := by
      have h : B (γ s) (γ s) ≤ B (γ b) (γ b) := hmono.monotoneOn hs hbs hs.2
      rw [hB, hB] at h
      linarith
    have hle : B₁ (P (γ s)) (P (γ s)) ≤ ‖B₁‖ * ‖P (γ s)‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact (le_abs_self _).trans (B₁.le_opNorm₂ _ _)
    set K := ‖B₁‖ / c
    have hK : 0 ≤ K := by positivity
    have hcK : c * K = ‖B₁‖ := by simp only [K]; field_simp
    have hq : ‖Q (γ s)‖ ^ 2 ≤ K * ‖P (γ s)‖ ^ 2 := by
      have := hB₂c (γ s)
      refine le_of_mul_le_mul_left ?_ hc
      nlinarith
    have hq' : ‖Q (γ s)‖ ≤ (1 + K) * ‖P (γ s)‖ := by
      by_contra h
      replace h := not_le.1 h
      nlinarith [mul_self_lt_mul_self (by positivity) h, sq_nonneg K,
        mul_nonneg hK (sq_nonneg ‖P (γ s)‖)]
    linarith [hnorm (γ s)]
  -- The derivative of `B₁ (P (γ s)) (P (γ s))` is `2 * B₁ (P (γ s)) (P (V (γ s))) < 0`.
  have hd₁ (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun s ↦ B₁ (P (γ s)) (P (γ s))) (2 * B₁ (P (γ s)) (P (V (γ s)))) s := by
    convert (hasDerivAt_neg_apply_self_comp hB₁ P (hγ s hs)).neg using 1
    · ext; simp
    · ring
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
    (f' := fun s ↦ 2 * B₁ (P (γ s)) (P (V (γ s))))
    (fun s hs ↦ (hd₁ s hs).continuousAt.continuousWithinAt) (fun s hs ↦ ?_) fun s hs ↦ ?_
  · exact (hd₁ s (interior_subset hs)).hasDerivWithinAt
  · have hs' := interior_subset hs
    have h := h₂ (γ s) ((hR s hs').trans_le (min_le_right _ _)) (hcone s hs')
    rw [hB, hQP, hQP, hPP, hPP, map_zero, zero_sub] at h
    have hP0 : 0 < ‖P (γ s)‖ := by
      refine (norm_nonneg _).lt_of_ne fun h' ↦ h0 s hs' (norm_eq_zero.1 ?_)
      simpa [← h'] using hcone s hs'
    nlinarith [mul_pos (by positivity : 0 < c / 2 / 2) (pow_pos hP0 2)]

end ContinuousLinearMap

end
