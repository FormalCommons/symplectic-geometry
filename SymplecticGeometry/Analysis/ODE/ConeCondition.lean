/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.Calculus.Deriv.ContinuousLinearMap
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.ODE.LyapunovBilinForm
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Analysis.Normed.Module.Dual.Basic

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

* `ContinuousLinearMap.norm_le_mul_norm_apply_of_mul_norm_sq_le_inner`: by Cauchy–Schwarz, a
  bound `c * ‖x‖ ^ 2 ≤ ⟪L x, L (A x)⟫` with `0 < c` gives `‖x‖ ≤ ‖L‖ * ‖A‖ / c * ‖L x‖`; it turns
  the definiteness bounds below into lower bounds for `L₁` and `L₂`.
* `ContinuousLinearMap.norm_le_mul_norm_apply_of_inner_le_neg_mul_norm_sq`: the same bound from
  `⟪L x, L (A x)⟫ ≤ -c * ‖x‖ ^ 2`.
* `ContinuousLinearMap.half_mul_norm_sq_le_bilinearComp_sub_bilinearComp_apply`: the combined
  form is a Lyapunov bilinear form of `A`.
* `ContinuousLinearMap.norm_le_two_add_div_mul_norm_apply_of_mul_norm_sq_le`: the points `z`
  with `c * ‖(1 - P) z‖ ^ 2 ≤ B₁ (P z) (P z)` lie in a cone around the range of `P`; so does
  `{ν₂ ≤ ν₁}`, since `ν₂` is coercive on the kernel of `P`.
* `ContinuousLinearMap.exists_pos_strictMonoOn_sub_and_strictAntiOn`: the cone condition.
* `ContinuousLinearMap.exists_pos_strictMonoOn_sub_and_strictAntiOn_norm_sq`: the same for
  `ν₁ z = ‖L₁ (P z)‖ ^ 2` and `ν₂ z = ‖L₂ ((1 - P) z)‖ ^ 2`, where `L₁`, `L₂` map into inner
  product spaces.
* `ContinuousLinearMap.exists_pos_forall_norm_le_max_norm`: near `0`, a solution of `γ' = V γ`
  that avoids `0` stays in the box `{‖L₁ (P ·)‖ ≤ m, ‖L₂ ((1 - P) ·)‖ ≤ m}`, where `m` is the
  larger of `‖L₁ (P ·)‖` at its start and `‖L₂ ((1 - P) ·)‖` at its end. This uses the cone
  condition forwards, and backwards for `-V` with the roles of `P` and `1 - P` exchanged.
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ContinuousLinearMap

/-- **A definiteness bound gives a lower bound.** If `c > 0` and
`c * ‖x‖ ^ 2 ≤ ⟪L x, L (A x)⟫`, then `‖x‖ ≤ ‖L‖ * ‖A‖ / c * ‖L x‖`, by Cauchy–Schwarz. So a
bound such as `c * ‖(1 - P) v‖ ^ 2 ≤ ⟪L₂ ((1 - P) v), L₂ (A ((1 - P) v))⟫` for every `v` bounds
`L₂` below on the range of `1 - P`, with no assumption on the dimension. -/
theorem norm_le_mul_norm_apply_of_mul_norm_sq_le_inner {X F : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : X →L[ℝ] F)
    (A : X →L[ℝ] X) {c : ℝ} (hc : 0 < c) {x : X} (h : c * ‖x‖ ^ 2 ≤ inner ℝ (L x) (L (A x))) :
    ‖x‖ ≤ ‖L‖ * ‖A‖ / c * ‖L x‖ := by
  -- Apply Tau Ceti's bound to the functional `y ↦ ⟪L x, L (A y)⟫`, whose norm is at most
  -- `‖L x‖ * (‖L‖ * ‖A‖)`.
  have h₁ := mul_norm_le_norm_of_mul_sq_le (f := (innerSL ℝ (L x)).comp (L.comp A))
    (by simpa using h)
  have h₂ := (opNorm_comp_le _ _).trans (mul_le_mul (innerSL_apply_norm ℝ (L x)).le
    (opNorm_comp_le L A) (norm_nonneg _) (norm_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- **A negative definiteness bound gives a lower bound.** If `c > 0` and
`⟪L x, L (A x)⟫ ≤ -c * ‖x‖ ^ 2`, then `‖x‖ ≤ ‖L‖ * ‖A‖ / c * ‖L x‖`: this is
`ContinuousLinearMap.norm_le_mul_norm_apply_of_mul_norm_sq_le_inner` for `-A`. -/
theorem norm_le_mul_norm_apply_of_inner_le_neg_mul_norm_sq {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : X →L[ℝ] F) (A : X →L[ℝ] X) {c : ℝ} (hc : 0 < c) {x : X}
    (h : inner ℝ (L x) (L (A x)) ≤ -c * ‖x‖ ^ 2) :
    ‖x‖ ≤ ‖L‖ * ‖A‖ / c * ‖L x‖ := by
  simpa using L.norm_le_mul_norm_apply_of_mul_norm_sq_le_inner (-A) hc
    (by rw [neg_apply, map_neg, inner_neg_right]; linarith)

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
    have hBs (u v : E) : B u v = B v u := by rw [hB, hB, hB₁, hB₂]
    refine .of_forall_hasDerivAt_pos (convex_Icc a b) fun s hs ↦ ⟨2 * B (γ s) (V (γ s)), ?_,
      hasDerivAt_apply_self (hγ s hs) (hBs _ _)⟩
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
    ⟨2 * B₁ (P (γ s)) (P (V (γ s))), ?_, hasDerivAt_apply_self
      (P.hasFDerivAt.comp_hasDerivAt s (hγ s hs)) (hB₁ _ _)⟩
  have h := h₂ (γ s) ((hR s hs).trans_le (min_le_right _ _)) (hcone s hs)
  rw [hB] at h
  simp only [sub_apply, one_apply_eq_self, IsIdempotentElem.apply_apply hP, sub_self, map_zero,
    zero_sub] at h
  have hP0 : 0 < ‖P (γ s)‖ := by
    refine (norm_nonneg _).lt_of_ne fun h' ↦ h0 s hs (norm_eq_zero.1 ?_)
    simpa [← h'] using hcone s hs
  nlinarith [mul_pos (by positivity : 0 < c / 2 / 2) (pow_pos hP0 2)]

/-- **A cone condition near a hyperbolic zero, for norms of inner product spaces.** Let `V`
vanish at `0` with derivative `A`, and `P` be an idempotent operator commuting with `A`. Let
`L₁`, `L₂` be continuous linear maps into inner product spaces and `c > 0` with
`⟪L₁ (P v), L₁ (A (P v))⟫ ≤ -c * ‖P v‖ ^ 2` and
`c * ‖(1 - P) v‖ ^ 2 ≤ ⟪L₂ ((1 - P) v), L₂ (A ((1 - P) v))⟫` for every `v`. Then there is `R > 0`
such that for every curve `γ` with `γ' s = V (γ s)`, `‖γ s‖ < R` and `γ s ≠ 0` for `s ∈ [a, b]`,
the function `s ↦ ν₂ (γ s) - ν₁ (γ s)` is strictly increasing on `[a, b]`, where
`ν₁ z = ‖L₁ (P z)‖ ^ 2` and `ν₂ z = ‖L₂ ((1 - P) z)‖ ^ 2`; and if `ν₂ (γ b) < ν₁ (γ b)`, then
`s ↦ ν₁ (γ s)` is strictly decreasing on `[a, b]`. -/
theorem exists_pos_strictMonoOn_sub_and_strictAntiOn_norm_sq {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [NormedAddCommGroup F₂]
    [InnerProductSpace ℝ F₂] {V : E → E} {A P : E →L[ℝ] E} (hV0 : V 0 = 0)
    (hV : HasFDerivAt V A 0) (hP : IsIdempotentElem P) (hAP : Commute A P) (L₁ : E →L[ℝ] F₁)
    (L₂ : E →L[ℝ] F₂) {c : ℝ} (hc : 0 < c)
    (hL₁A : ∀ v, inner ℝ (L₁ (P v)) (L₁ (A (P v))) ≤ -c * ‖P v‖ ^ 2)
    (hL₂A : ∀ v, c * ‖(1 - P) v‖ ^ 2 ≤ inner ℝ (L₂ ((1 - P) v)) (L₂ (A ((1 - P) v)))) :
    ∃ R > 0, ∀ (γ : ℝ → E) (a b : ℝ), (∀ s ∈ Icc a b, HasDerivAt γ (V (γ s)) s) →
      (∀ s ∈ Icc a b, ‖γ s‖ < R) → (∀ s ∈ Icc a b, γ s ≠ 0) →
      StrictMonoOn (fun s ↦ ‖L₂ ((1 - P) (γ s))‖ ^ 2 - ‖L₁ (P (γ s))‖ ^ 2) (Icc a b) ∧
      (‖L₂ ((1 - P) (γ b))‖ ^ 2 < ‖L₁ (P (γ b))‖ ^ 2 →
        StrictAntiOn (fun s ↦ ‖L₁ (P (γ s))‖ ^ 2) (Icc a b)) := by
  -- By `hL₂A`, `L₂` is bounded below on the range of `1 - P`, so `‖L₂ ((1 - P) ·)‖ ^ 2` is
  -- coercive there.
  set C := ‖L₂‖ * ‖A‖ / c + 1
  have hC : 0 < C := by positivity
  have hCP (v : E) : ‖(1 - P) v‖ ≤ C * ‖L₂ ((1 - P) v)‖ :=
    (L₂.norm_le_mul_norm_apply_of_mul_norm_sq_le_inner A hc (hL₂A v)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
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

/-- **Near a hyperbolic zero, a solution of `γ' = V γ` stays in the box of its ends.** With the
hypotheses of `ContinuousLinearMap.exists_pos_strictMonoOn_sub_and_strictAntiOn_norm_sq`, there
is `R > 0` such that for every curve `γ` with `γ' s = V (γ s)`, `‖γ s‖ < R` and `γ s ≠ 0`
for `s ∈ [a, b]`, both `‖L₁ (P (γ s))‖` and `‖L₂ ((1 - P) (γ s))‖` are at most
`max ‖L₁ (P (γ a))‖ ‖L₂ ((1 - P) (γ b))‖` at every `s ∈ [a, b]`. -/
theorem exists_pos_forall_norm_le_max_norm {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [NormedAddCommGroup F₂]
    [InnerProductSpace ℝ F₂] {V : E → E} {A P : E →L[ℝ] E} (hV0 : V 0 = 0)
    (hV : HasFDerivAt V A 0) (hP : IsIdempotentElem P) (hAP : Commute A P) (L₁ : E →L[ℝ] F₁)
    (L₂ : E →L[ℝ] F₂) {c : ℝ} (hc : 0 < c)
    (hL₁A : ∀ v, inner ℝ (L₁ (P v)) (L₁ (A (P v))) ≤ -c * ‖P v‖ ^ 2)
    (hL₂A : ∀ v, c * ‖(1 - P) v‖ ^ 2 ≤ inner ℝ (L₂ ((1 - P) v)) (L₂ (A ((1 - P) v)))) :
    ∃ R > 0, ∀ (γ : ℝ → E) (a b : ℝ), (∀ s ∈ Icc a b, HasDerivAt γ (V (γ s)) s) →
      (∀ s ∈ Icc a b, ‖γ s‖ < R) → (∀ s ∈ Icc a b, γ s ≠ 0) → ∀ s ∈ Icc a b,
        ‖L₁ (P (γ s))‖ ≤ max ‖L₁ (P (γ a))‖ ‖L₂ ((1 - P) (γ b))‖ ∧
        ‖L₂ ((1 - P) (γ s))‖ ≤ max ‖L₁ (P (γ a))‖ ‖L₂ ((1 - P) (γ b))‖ := by
  -- The cone condition for `V`, and for `-V` with the roles of `P` and `1 - P` exchanged.
  obtain ⟨R₁, hR₁, hcone⟩ :=
    exists_pos_strictMonoOn_sub_and_strictAntiOn_norm_sq hV0 hV hP hAP L₁ L₂ hc hL₁A hL₂A
  obtain ⟨R₂, hR₂, hcone'⟩ :=
    exists_pos_strictMonoOn_sub_and_strictAntiOn_norm_sq (V := -V)
      (by simp [hV0]) hV.neg hP.one_sub ((Commute.one_right A).sub_right hAP).neg_left L₂ L₁ hc
      (fun v ↦ by
        simp only [neg_apply, map_neg, inner_neg_right]
        linarith [hL₂A v])
      (fun v ↦ by
        simp only [sub_sub_cancel, neg_apply, map_neg, inner_neg_right]
        linarith [hL₁A v])
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun γ a b hγ hγR hγ0 ↦ ?_⟩
  set m := max ‖L₁ (P (γ a))‖ ‖L₂ ((1 - P) (γ b))‖
  have hm : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
  set ν₁ : ℝ → ℝ := fun s ↦ ‖L₁ (P (γ s))‖ ^ 2
  set ν₂ : ℝ → ℝ := fun s ↦ ‖L₂ ((1 - P) (γ s))‖ ^ 2
  have hν₁a : ν₁ a ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have hν₂b : ν₂ b ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have hsub : ∀ s ∈ Icc a b, Icc a s ⊆ Icc a b := fun s hs ↦ Icc_subset_Icc_right hs.2
  -- `ν₂ - ν₁` increases along `γ`.
  have hmono : StrictMonoOn (fun s ↦ ν₂ s - ν₁ s) (Icc a b) :=
    (hcone γ a b hγ (fun s hs ↦ (hγR s hs).trans_le (min_le_left _ _)) hγ0).1
  -- Before a time in the cone `ν₂ < ν₁`, the stable component decreases.
  have hstable (s : ℝ) (hs : s ∈ Icc a b) (hlt : ν₂ s < ν₁ s) : ν₁ s ≤ ν₁ a :=
    ((hcone γ a s (fun u hu ↦ hγ u (hsub s hs hu))
      (fun u hu ↦ (hγR u (hsub s hs hu)).trans_le (min_le_left _ _))
      (fun u hu ↦ hγ0 u (hsub s hs hu))).2 hlt).antitoneOn (left_mem_Icc.2 hs.1)
      (right_mem_Icc.2 hs.1) hs.1
  -- After a time in the cone `ν₁ < ν₂`, the unstable component increases: the cone condition
  -- for `-V`, along the reversed curve.
  have hunstable (s : ℝ) (hs : s ∈ Icc a b) (hlt : ν₁ s < ν₂ s) : ν₂ s ≤ ν₂ b := by
    have hmem (u : ℝ) (hu : u ∈ Icc (-b) (-s)) : -u ∈ Icc a b :=
      ⟨hs.1.trans (le_neg.2 hu.2), neg_le.2 hu.1⟩
    have h := (hcone' (fun u ↦ γ (-u)) (-b) (-s)
      (fun u hu ↦ by
        simpa [Function.comp_def] using (hγ (-u) (hmem u hu)).scomp u (hasDerivAt_neg u))
      (fun u hu ↦ (hγR (-u) (hmem u hu)).trans_le (min_le_right _ _))
      (fun u hu ↦ hγ0 (-u) (hmem u hu))).2 (by simpa only [neg_neg, sub_sub_cancel] using hlt)
    simpa only [neg_neg] using h.antitoneOn (left_mem_Icc.2 (neg_le_neg hs.2))
      (right_mem_Icc.2 (neg_le_neg hs.2)) (neg_le_neg hs.2)
  -- Both components are at most `m ^ 2` along `γ`.
  have hbound (s : ℝ) (hs : s ∈ Icc a b) : ν₁ s ≤ m ^ 2 ∧ ν₂ s ≤ m ^ 2 := by
    rcases lt_trichotomy (ν₂ s) (ν₁ s) with hlt | heq | hlt
    · have := hstable s hs hlt
      exact ⟨this.trans hν₁a, hlt.le.trans (this.trans hν₁a)⟩
    · suffices h : ν₁ s ≤ ν₁ a from ⟨h.trans hν₁a, heq.le.trans (h.trans hν₁a)⟩
      rcases hs.1.eq_or_lt with hsa | hsa
      · rw [← hsa]
      -- `s` is a limit of earlier times in the cone `ν₂ < ν₁`.
      have hcont : ContinuousAt ν₁ s := by
        have := (hγ s hs).continuousAt
        simp only [ν₁]
        fun_prop
      refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s))) ?_
      filter_upwards [Ioo_mem_nhdsLT hsa] with u hu
      have hu' : u ∈ Icc a b := ⟨hu.1.le, hu.2.le.trans hs.2⟩
      refine hstable u hu' ?_
      have := hmono hu' hs hu.2
      simp only at this
      linarith
    · have := hunstable s hs hlt
      exact ⟨hlt.le.trans (this.trans hν₂b), this.trans hν₂b⟩
  intro s hs
  obtain ⟨hb₁, hb₂⟩ := hbound s hs
  exact ⟨le_of_pow_le_pow_left₀ two_ne_zero hm hb₁, le_of_pow_le_pow_left₀ two_ne_zero hm hb₂⟩

end ContinuousLinearMap

end
