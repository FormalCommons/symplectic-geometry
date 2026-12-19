/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.ODE.LyapunovBilinForm
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Algebra.Group.Semiconj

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

* `ContinuousLinearMap.half_mul_norm_sq_le_bilinearComp_sub_bilinearComp_apply`: the combined
  form is a Lyapunov bilinear form of `A`.
* `ContinuousLinearMap.norm_le_two_add_div_mul_norm_apply_of_mul_norm_sq_le`: the points `z`
  with `c * ‖(1 - P) z‖ ^ 2 ≤ B₁ (P z) (P z)` lie in a cone around the range of `P`; so does
  `{ν₂ ≤ ν₁}`, since `ν₂` is coercive on the kernel of `P`.
* `ContinuousLinearMap.exists_pos_strictMonoOn_sub_and_strictAntiOn`: the cone condition.
* `ContinuousLinearMap.exists_pos_strictMonoOn_sub_and_strictAntiOn_norm_sq`: the same for
  `ν₁ z = ‖L₁ (P z)‖ ^ 2` and `ν₂ z = ‖L₂ ((1 - P) z)‖ ^ 2`, where `L₁`, `L₂` map into inner
  product spaces and `L₂` vanishes on no nonzero vector of the range of `1 - P`.
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ContinuousLinearMap

/-- Let `P` commute with `A`, and let `c ≥ 0` with `B₁ (P v) (A (P v)) ≤ -c * ‖P v‖ ^ 2` and
`c * ‖(1 - P) v‖ ^ 2 ≤ B₂ ((1 - P) v) (A ((1 - P) v))` for every `v`. Then the form
`B₂ ((1 - P) u) ((1 - P) v) - B₁ (P u) (P v)` satisfies the Lyapunov bound for `A` on the whole
space with constant `c / 2`. -/
theorem half_mul_norm_sq_le_bilinearComp_sub_bilinearComp_apply {A P : E →L[ℝ] E}
    {B₁ B₂ : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hc : 0 ≤ c) (hAP : Commute A P)
    (hB₁A : ∀ v, B₁ (P v) (A (P v)) ≤ -c * ‖P v‖ ^ 2)
    (hB₂A : ∀ v, c * ‖(1 - P) v‖ ^ 2 ≤ B₂ ((1 - P) v) (A ((1 - P) v))) (v : E) :
    c / 2 * ‖v‖ ^ 2 ≤
      (B₂.bilinearComp (1 - P) (1 - P) - B₁.bilinearComp P P : E →L[ℝ] E →L[ℝ] ℝ) v (A v) := by
  have hPA : P (A v) = A (P v) := (hAP.apply_apply v).symm
  have hQA : (1 - P) (A v) = A ((1 - P) v) := by simp [hPA]
  have hnorm : ‖v‖ ≤ ‖P v‖ + ‖(1 - P) v‖ :=
    calc ‖v‖ = ‖P v + (1 - P) v‖ := by simp
      _ ≤ ‖P v‖ + ‖(1 - P) v‖ := norm_add_le _ _
  rw [sub_apply, sub_apply, bilinearComp_apply, bilinearComp_apply, hPA, hQA]
  have h₁ := hB₁A v
  have h₂ := hB₂A v
  nlinarith [mul_le_mul hnorm hnorm (norm_nonneg v) (by positivity),
    sq_nonneg (‖P v‖ - ‖(1 - P) v‖), mul_nonneg hc (sq_nonneg (‖P v‖ - ‖(1 - P) v‖))]

/-- If `c * ‖(1 - P) z‖ ^ 2 ≤ B₁ (P z) (P z)` with `c > 0`, then `‖z‖ ≤ (2 + ‖B₁‖ / c) * ‖P z‖`.
So if a form `B₂` is coercive on the range of `1 - P` with constant `c`, the points with
`B₂ ((1 - P) z) ((1 - P) z) ≤ B₁ (P z) (P z)` lie in this cone around the range of `P`. -/
theorem norm_le_two_add_div_mul_norm_apply_of_mul_norm_sq_le {P : E →L[ℝ] E}
    {B₁ : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c) {z : E}
    (hz : c * ‖(1 - P) z‖ ^ 2 ≤ B₁ (P z) (P z)) :
    ‖z‖ ≤ (2 + ‖B₁‖ / c) * ‖P z‖ := by
  have hle : B₁ (P z) (P z) ≤ ‖B₁‖ * ‖P z‖ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact (le_abs_self _).trans (B₁.le_opNorm₂ _ _)
  set K := ‖B₁‖ / c
  have hK : 0 ≤ K := by positivity
  have hcK : c * K = ‖B₁‖ := by simp only [K]; field_simp
  have hq : ‖(1 - P) z‖ ^ 2 ≤ K * ‖P z‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hc
    nlinarith
  have hq' : ‖(1 - P) z‖ ≤ (1 + K) * ‖P z‖ := by
    by_contra h
    replace h := not_le.1 h
    nlinarith [mul_self_lt_mul_self (by positivity) h, sq_nonneg K,
      mul_nonneg hK (sq_nonneg ‖P z‖)]
  calc ‖z‖ = ‖P z + (1 - P) z‖ := by simp
    _ ≤ ‖P z‖ + ‖(1 - P) z‖ := norm_add_le _ _
    _ ≤ (2 + K) * ‖P z‖ := by linarith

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
  -- The form `B₂ ((1 - P) u) ((1 - P) v) - B₁ (P u) (P v)` is a Lyapunov bilinear form of `A`.
  set B : E →L[ℝ] E →L[ℝ] ℝ := B₂.bilinearComp (1 - P) (1 - P) - B₁.bilinearComp P P with hBdef
  have hB (u v : E) : B u v = B₂ ((1 - P) u) ((1 - P) v) - B₁ (P u) (P v) := by simp [hBdef]
  have hBA := half_mul_norm_sq_le_bilinearComp_sub_bilinearComp_apply hc.le hAP hB₁A hB₂A
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    exists_forall_half_mul_norm_sq_le_apply (half_pos hc) hBA (Commute.one_right A) hV0 hV 1
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    exists_forall_half_mul_norm_sq_le_apply (half_pos hc) hBA hAP hV0 hV (2 + ‖B₁‖ / c)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun γ a b hγ hR h0 ↦ ?_⟩
  -- Item 1: the derivative of `B (γ s) (γ s)` is `2 * B (γ s) (V (γ s)) > 0`.
  have hmono : StrictMonoOn (fun s ↦ B (γ s) (γ s)) (Icc a b) := by
    refine .of_forall_hasDerivAt_pos (convex_Icc a b) fun s hs ↦ ⟨2 * B (γ s) (V (γ s)), ?_,
      by simpa using (hasDerivAt_neg_apply_self_comp (B := -B)
        (fun u v ↦ by rw [neg_apply, neg_apply, neg_apply, neg_apply, hB, hB, hB₁, hB₂]) 1
        (hγ s hs))⟩
    have h := h₁ (γ s) ((hR s hs).trans_le (min_le_left _ _)) (by simp)
    simp only [one_apply_eq_self] at h
    nlinarith [mul_pos (by positivity : 0 < c / 2 / 2) (pow_pos (norm_pos_iff.2 (h0 s hs)) 2)]
  refine ⟨by simpa only [hB] using hmono, fun hb ↦ ?_⟩
  -- Item 2: by item 1, `γ` stays in the cone `ν₂ < ν₁`, where `‖γ s‖` is controlled by
  -- `‖P (γ s)‖`, and there the derivative `2 * B₁ (P (γ s)) (P (V (γ s)))` is negative.
  have hcone (s : ℝ) (hs : s ∈ Icc a b) : ‖γ s‖ ≤ (2 + ‖B₁‖ / c) * ‖P (γ s)‖ := by
    have h : B (γ s) (γ s) ≤ B (γ b) (γ b) :=
      hmono.monotoneOn hs ⟨hs.1.trans hs.2, le_rfl⟩ hs.2
    rw [hB, hB] at h
    exact norm_le_two_add_div_mul_norm_apply_of_mul_norm_sq_le hc ((hB₂c _).trans (by linarith))
  refine .of_forall_hasDerivAt_neg (convex_Icc a b) fun s hs ↦
    ⟨2 * B₁ (P (γ s)) (P (V (γ s))), ?_, by
    convert (hasDerivAt_neg_apply_self_comp hB₁ P (hγ s hs)).neg using 1
    · ext; simp
    · ring⟩
  have h := h₂ (γ s) ((hR s hs).trans_le (min_le_right _ _)) (hcone s hs)
  rw [hB] at h
  simp only [sub_apply, one_apply_eq_self, IsIdempotentElem.apply_apply hP, sub_self, map_zero,
    zero_sub] at h
  have hP0 : 0 < ‖P (γ s)‖ := by
    refine (norm_nonneg _).lt_of_ne fun h' ↦ h0 s hs (norm_eq_zero.1 ?_)
    simpa [← h'] using hcone s hs
  nlinarith [mul_pos (by positivity : 0 < c / 2 / 2) (pow_pos hP0 2)]

/-- **A cone condition near a hyperbolic zero, for norms of inner product spaces.** Let `E` be
finite-dimensional, `V` vanish at `0` with derivative `A`, and `P` be an idempotent operator
commuting with `A`. Let `L₁`, `L₂` be continuous linear maps into inner product spaces, `L₂`
vanishing on no nonzero vector of the range of `1 - P`, and `c > 0` with
`⟪L₁ (P v), L₁ (A (P v))⟫ ≤ -c * ‖P v‖ ^ 2` and
`c * ‖(1 - P) v‖ ^ 2 ≤ ⟪L₂ ((1 - P) v), L₂ (A ((1 - P) v))⟫` for every `v`. Then there is `R > 0`
such that for every curve `γ` with `γ' s = V (γ s)`, `‖γ s‖ < R` and `γ s ≠ 0` for `s ∈ [a, b]`,
the function `s ↦ ν₂ (γ s) - ν₁ (γ s)` is strictly increasing on `[a, b]`, where
`ν₁ z = ‖L₁ (P z)‖ ^ 2` and `ν₂ z = ‖L₂ ((1 - P) z)‖ ^ 2`; and if `ν₂ (γ b) < ν₁ (γ b)`, then
`s ↦ ν₁ (γ s)` is strictly decreasing on `[a, b]`. -/
theorem exists_pos_strictMonoOn_sub_and_strictAntiOn_norm_sq [FiniteDimensional ℝ E]
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [NormedAddCommGroup F₂]
    [InnerProductSpace ℝ F₂] {V : E → E} {A P : E →L[ℝ] E} (hV0 : V 0 = 0)
    (hV : HasFDerivAt V A 0) (hP : IsIdempotentElem P) (hAP : Commute A P) (L₁ : E →L[ℝ] F₁)
    (L₂ : E →L[ℝ] F₂) (hL₂ : ∀ v, L₂ ((1 - P) v) = 0 → (1 - P) v = 0) {c : ℝ} (hc : 0 < c)
    (hL₁A : ∀ v, inner ℝ (L₁ (P v)) (L₁ (A (P v))) ≤ -c * ‖P v‖ ^ 2)
    (hL₂A : ∀ v, c * ‖(1 - P) v‖ ^ 2 ≤ inner ℝ (L₂ ((1 - P) v)) (L₂ (A ((1 - P) v)))) :
    ∃ R > 0, ∀ (γ : ℝ → E) (a b : ℝ), (∀ s ∈ Icc a b, HasDerivAt γ (V (γ s)) s) →
      (∀ s ∈ Icc a b, ‖γ s‖ < R) → (∀ s ∈ Icc a b, γ s ≠ 0) →
      StrictMonoOn (fun s ↦ ‖L₂ ((1 - P) (γ s))‖ ^ 2 - ‖L₁ (P (γ s))‖ ^ 2) (Icc a b) ∧
      (‖L₂ ((1 - P) (γ b))‖ ^ 2 < ‖L₁ (P (γ b))‖ ^ 2 →
        StrictAntiOn (fun s ↦ ‖L₁ (P (γ s))‖ ^ 2) (Icc a b)) := by
  -- `L₂` is bounded below on the range of `1 - P`, so `‖L₂ ((1 - P) ·)‖ ^ 2` is coercive there.
  obtain ⟨C, hC, hCL⟩ := (L₂ : E →ₗ[ℝ] F₂).exists_forall_mem_norm_le_mul_norm_apply
    (V := LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) fun _ ⟨v, hv⟩ h0 ↦ by
      subst hv
      simpa using hL₂ v (by simpa using h0)
  have hCP (v : E) : ‖(1 - P) v‖ ≤ C * ‖L₂ ((1 - P) v)‖ := by
    simpa using hCL _ (LinearMap.mem_range_self _ v)
  set B₁ : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).bilinearComp L₁ L₁
  set B₂ : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).bilinearComp L₂ L₂
  have hB₁ (u v : E) : B₁ u v = inner ℝ (L₁ u) (L₁ v) := by simp [B₁]
  have hB₂ (u v : E) : B₂ u v = inner ℝ (L₂ u) (L₂ v) := by simp [B₂]
  set c' := min c (C ^ 2)⁻¹
  have hc' : 0 < c' := lt_min hc (by positivity)
  have hcc' : c' ≤ c := min_le_left _ _
  obtain ⟨R, hR, h⟩ := exists_pos_strictMonoOn_sub_and_strictAntiOn (B₁ := B₁) (B₂ := B₂) hV0
    hV hP hAP (fun u v ↦ by rw [hB₁, hB₁, real_inner_comm])
    (fun u v ↦ by rw [hB₂, hB₂, real_inner_comm]) hc'
    (fun v ↦ by rw [hB₁]; nlinarith [hL₁A v, sq_nonneg ‖P v‖])
    (fun v ↦ by
      rw [hB₂, real_inner_self_eq_norm_sq]
      calc c' * ‖(1 - P) v‖ ^ 2 ≤ (C ^ 2)⁻¹ * (C * ‖L₂ ((1 - P) v)‖) ^ 2 := by
            gcongr
            exacts [min_le_right _ _, hCP v]
        _ = ‖L₂ ((1 - P) v)‖ ^ 2 := by field_simp)
    (fun v ↦ by rw [hB₂]; nlinarith [hL₂A v, sq_nonneg ‖(1 - P) v‖])
  refine ⟨R, hR, fun γ a b hγ hγR hγ0 ↦ ?_⟩
  simpa only [hB₁, hB₂, real_inner_self_eq_norm_sq] using h γ a b hγ hγR hγ0

end ContinuousLinearMap

end
