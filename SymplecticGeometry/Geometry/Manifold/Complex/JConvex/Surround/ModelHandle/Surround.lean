/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.GlueShape

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Collar
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Glue
import SymplecticGeometry.Analysis.Calculus.Deriv.OrderIso
import SymplecticGeometry.Analysis.SpecialFunctions.ConstAddMulExp
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.OrderIso

/-!
# The model surrounding of a handle

This file builds the model surrounding of Cieliebak and Eliashberg's Corollary 4.4 on
`ℂᵏ × ℂᵐ`, starting from the collar function `Hc = H ∘ shape` of
`SymplecticGeometry.exists_modelHandle_collar_level`.

The first step glues the model handle function `Ψst = a t - s` with `g₀ ∘ Hc`, for a steep
exponential `g₀`, by a smoothed maximum. The glued function is a function of the shape
coordinates `(s, t)`: it is `SymplecticGeometry.glueShape a d c₀ H g₀ Ω₀ ∘ shape`. It is smooth
and strictly plurisubharmonic on all of `ℂᵏ × ℂᵐ` by
`SymplecticGeometry.exists_modelHandle_glue`. Its function of `(s, t)` is smooth at every point
`shape p`, with `∂/∂t > 0` and `∂/∂s ≤ 0` there, by `SymplecticGeometry.contDiffAt_glueShape`,
once `g₀ c₀ + d < Ψst` on the level `c₀` of `Hc`. This last condition follows from the
normalization `g₀ (c₀ + η) = -μ - d` and the bound `-μ ≤ Ψst` at the points of `Ω` on the level
`c₀` of `Hc`, which is `SymplecticGeometry.neg_le_modelHandle`.

The second step undoes the reparametrization. The function `h` equal to `smoothedMax d x (g₀ x)`
for `x > c₀` and to `x` otherwise is a smooth order isomorphism of `ℝ` with smooth inverse
(`SymplecticGeometry.exists_orderIso_ite_smoothedMax`), equal to `g₀` from `-1 - η` on. The
surrounding is `Ψ = h⁻¹ ∘ F`, with `g = h`. It is the collar function on `Ωext` and less than
`-1` off it, so its level `-1` is `Σ''`; it is `Ψst` from the height `γe ²` on and where
`(1 + γ) ² ≤ s`, for a `γe < γ` small enough that the collar stays below `s = (1 + γ) ²`; and it
is `h⁻¹ ∘ Ψst` below the bottom of the collar.

## Main results

* `SymplecticGeometry.exists_modelHandle_glueShape`: the reparametrization `g₀` with its bounds,
  and the smoothness, strict plurisubharmonicity and slopes of
  `glueShape a d c₀ H g₀ Ω₀ ∘ shape`.
* `SymplecticGeometry.exists_modelSurround`: the model surrounding of the handle, the end of the
  homotopy of Cieliebak–Eliashberg's Corollary 4.4.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Corollary 4.4.
-/

public section

open Real Set TauCeti
open scoped ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}

/-- **The glue of the model handle and the collar, as a function of the shape coordinates.** Let
`1 < a`, let `Ω₀` be a set of the `(s, t)`-plane with `Ω = shape ⁻¹' Ω₀` open in `ℂᵏ × ℂᵐ`, and
`H : ℝ × ℝ → ℝ` smooth at `shape p` for `p ∈ Ω`, with `∂H/∂t > 0` and `∂H/∂s ≤ 0` there, the
Levi form of `H ∘ shape` positive on the complex tangencies of its level at `p`, and
`H (shape p) = a t - s` if `γ ² ≤ t`. Suppose that `s < μ` at the points of `Ω` with `t ≤ γ ²`,
and that `H` is continuous at the points of the closure of `Ω₀` in the closed quadrant, with the
value `-u₃` at those of its frontier, where `u₃ ≤ μ`.

Then for `c₀ > -u₃` and `η, ε, d > 0` with `c₀ + η < -1 - ε`, there are `C ≥ 0`, `κ` and
`λ > 0` such that `g₀ x = κ + λ exp ((C + 1) x)` has `g₀ (c₀ + η) = -μ - d`,
`a γ ² + μ + 2 d ≤ g₀ (-1 - ε) - g₀ (c₀ + η)` and `d / 2 < g₀ (-1) - g₀ (-1 - ε)`, and:
* `g₀ ∘ H ∘ shape` is strictly plurisubharmonic at every point of `Ω` where `c₀ < H ∘ shape`;
* `F = glueShape a d c₀ H g₀ Ω₀ ∘ shape` is smooth and strictly plurisubharmonic at every point
  of `ℂᵏ × ℂᵐ`;
* `glueShape a d c₀ H g₀ Ω₀` is smooth at every point `shape p`, with positive derivative in
  the direction of `t` and nonpositive derivative in the direction of `s` there. -/
theorem exists_modelHandle_glueShape {a γ μ u₃ c₀ η ε d : ℝ} {H : ℝ × ℝ → ℝ}
    {Ω₀ : Set (ℝ × ℝ)} (ha : 1 < a) (hu₃μ : u₃ ≤ μ)
    (hΩ : IsOpen (shape ⁻¹' Ω₀ : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))))
    (hH : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      ContDiffAt ℝ ∞ H (shape p) ∧ 0 < fderiv ℝ H (shape p) (0, 1) ∧
        fderiv ℝ H (shape p) (1, 0) ≤ 0 ∧ IsLeviPosLevelAt (H ∘ shape) p ∧
        (γ ^ 2 ≤ (shape p).2 → H (shape p) = modelHandle k m 1 a p))
    (hs : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      (shape p).2 ≤ γ ^ 2 → (shape p).1 < μ)
    (hcl : ∀ q ∈ closure Ω₀, 0 ≤ q.1 → 0 ≤ q.2 →
      ContinuousAt H q ∧ (q ∈ frontier Ω₀ → H q = -u₃))
    (hc₀u : -u₃ < c₀) (hη : 0 < η) (hε : 0 < ε) (hd : 0 < d)
    (hcη : c₀ + η < -1 - ε) :
    ∃ g₀ : ℝ → ℝ, ∃ C κ l : ℝ, 0 ≤ C ∧ 0 < l ∧ (∀ x, g₀ x = κ + l * exp ((C + 1) * x)) ∧
      g₀ (c₀ + η) = -μ - d ∧ a * γ ^ 2 + μ + 2 * d ≤ g₀ (-1 - ε) - g₀ (c₀ + η) ∧
      d / 2 < g₀ (-1) - g₀ (-1 - ε) ∧
      (∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
        c₀ < H (shape p) → IsStrictlyPlurisubharmonicAt (g₀ ∘ H ∘ shape) p) ∧
      (∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        ContDiffAt ℝ ∞ (glueShape a d c₀ H g₀ Ω₀ ∘ shape) p ∧
          IsStrictlyPlurisubharmonicAt (glueShape a d c₀ H g₀ Ω₀ ∘ shape) p) ∧
      ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        ContDiffAt ℝ ∞ (glueShape a d c₀ H g₀ Ω₀) (shape p) ∧
          0 < fderiv ℝ (glueShape a d c₀ H g₀ Ω₀) (shape p) (0, 1) ∧
          fderiv ℝ (glueShape a d c₀ H g₀ Ω₀) (shape p) (1, 0) ≤ 0 := by
  obtain ⟨g₀, C, κ, l, hC, hl, hg₀def, hg₀, hg₁, hg₂, hpsh, F, hF, hFΨ, hFV'⟩ :=
    exists_modelHandle_glue ha hu₃μ hΩ
      (fun p hp ↦ ⟨(hH p hp).1, (hH p hp).2.2.2.1, (hH p hp).2.2.2.2⟩) hs hcl hc₀u hη hε hd hcη
  -- The glued function `F` is `glueShape a d c₀ H g₀ Ω₀ ∘ shape`.
  have hFeq : glueShape a d c₀ H g₀ Ω₀ ∘ shape = F := funext fun p ↦ by
    by_cases h : shape p ∈ Ω₀ ∧ c₀ < H (shape p)
    · rw [Function.comp_apply, glueShape_of_mem h.1 h.2, hFV' p h.1 h.2, modelHandle_def,
        one_mul]
    · rw [Function.comp_apply, glueShape_def, ite_eq_right h, hFΨ p h, modelHandle_def, one_mul]
  refine ⟨g₀, C, κ, l, hC, hl, hg₀def, hg₀, hg₁, hg₂, hpsh, hFeq ▸ hF, ?_⟩
  have hA : 0 < C + 1 := by linarith
  obtain rfl : g₀ = fun x ↦ κ + l * exp ((C + 1) * x) := funext hg₀def
  -- On the level `c₀` of `H ∘ shape`, `g₀ c₀ + d < -μ ≤ Ψst`.
  have hc₀ : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      H (shape p) = c₀ → κ + l * exp ((C + 1) * c₀) + d < modelHandle k m 1 a p := by
    intro p hp hpc
    have hlt : κ + l * exp ((C + 1) * c₀) < -μ - d := by
      rw [← hg₀]
      exact strictMono_const_add_mul_exp hl hA (by linarith)
    have hΨ : -μ ≤ modelHandle k m 1 a p :=
      neg_le_modelHandle (by linarith) (hs p hp) (hH p hp).2.2.2.2 (by linarith)
    linarith
  refine contDiffAt_glueShape (by linarith) hd hc₀u (by fun_prop) (fun x ↦ ?_)
    (fun p hp ↦ ⟨(hH p hp).1, (hH p hp).2.1, (hH p hp).2.2.1⟩) hcl hc₀
  rw [deriv_const_add_mul_exp]
  positivity

/-! ### Steps of the proof of `exists_modelSurround` -/

/-- The width of the collar: for `1 ≤ M` and `0 < γ` there are `0 < γe < γ` and `σ > 0` with
`M γe ² + 1 + σ < (1 + γ) ²`. -/
private lemma exists_collarWidth {M γ : ℝ} (hM : 1 ≤ M) (hγ : 0 < γ) :
    ∃ γe σ : ℝ, 0 < γe ∧ γe < γ ∧ 0 < σ ∧ M * γe ^ 2 + 1 + σ < (1 + γ) ^ 2 := by
  refine ⟨γ / (2 * M), γ / 2, div_pos hγ (by linarith), ?_, by linarith, ?_⟩
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · have h : M * (γ / (2 * M)) ^ 2 = γ ^ 2 / (4 * M) := by
      field_simp
      ring
    have h' : γ ^ 2 / (4 * M) ≤ γ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg γ]
    nlinarith

/-- The reparametrization of the real line: for `g₀ x = κ + l exp (A x)` with `l > 0` and `A > 0`,
and `c₀ < x₁` with `g₀ c₀ + 1 < c₀` and `x₁ + 1 ≤ g₀ x₁`, there is an order isomorphism `e` of
`ℝ` equal to the identity up to `c₀`, to `smoothedMax 1 x (g₀ x)` beyond, and to `g₀` from `x₁`
on, smooth with `e' > 0` and `e'' ≥ 0`, with smooth inverse of positive derivative. -/
private lemma exists_orderIso_reparam {g₀ : ℝ → ℝ} {κ l A c₀ x₁ : ℝ} (hl : 0 < l) (hA : 0 < A)
    (hg₀ : ∀ x, g₀ x = κ + l * exp (A * x)) (hc₀ : g₀ c₀ + 1 < c₀) (hx₁ : c₀ < x₁)
    (hgx₁ : x₁ + 1 ≤ g₀ x₁) :
    ∃ e : ℝ ≃o ℝ, (∀ x, x ≤ c₀ → e x = x) ∧ (∀ x, c₀ < x → e x = smoothedMax 1 x (g₀ x)) ∧
      (∀ x, x₁ ≤ x → e x = g₀ x) ∧ ContDiff ℝ ∞ e ∧ (∀ x, 0 < deriv e x) ∧
      (∀ x, 0 ≤ iteratedDeriv 2 e x) ∧ ContDiff ℝ ∞ e.symm ∧ ∀ y, 0 < deriv e.symm y := by
  obtain rfl : g₀ = fun x ↦ κ + l * exp (A * x) := funext hg₀
  have hg₀s : ContDiff ℝ ∞ fun x ↦ κ + l * exp (A * x) := by fun_prop
  have hg₀c : ConvexOn ℝ (Ici c₀) fun x ↦ κ + l * exp (A * x) :=
    (convexOn_const_add_mul_exp hl.le hA.le).subset (subset_univ _) (convex_Ici _)
  obtain ⟨e, he, hes⟩ :=
    exists_orderIso_ite_smoothedMax (n := ⊤) one_pos hg₀c hg₀s ENat.top_ne_zero hc₀
  have hed : ContDiff ℝ ∞ e := by rw [he]; exact contDiff_ite_smoothedMax one_pos hg₀s hc₀
  have hed' : ∀ x, 0 < deriv e x := fun x ↦ by
    rw [he]
    exact zero_lt_one.trans_le
      (one_le_deriv_ite_smoothedMax one_pos hg₀c (hg₀s.differentiable (by simp)) hc₀ x)
  refine ⟨e, fun x hx ↦ by rw [he]; simp [not_lt.2 hx], fun x hx ↦ by rw [he]; simp [hx],
    fun x hx ↦ ?_, hed, hed', fun x ↦ ?_, hes,
    fun y ↦ OrderIso.deriv_symm_pos e ((hed.differentiable (by simp)) _) (hed' _)⟩
  · rw [he]
    exact ite_smoothedMax_eq_right one_pos hg₀c hc₀.le hx₁ hgx₁ hx
  · rw [he]
    exact iteratedDeriv_two_ite_smoothedMax_nonneg one_pos hg₀c (hg₀s.of_le (by simp)) hc₀ x

/-- Where `t ≤ γe ²`, the model handle function is at most `a γe ²`. -/
private lemma modelHandle_le_of_snd_le {a γe : ℝ} (ha : 0 ≤ a)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (ht : (shape p).2 ≤ γe ^ 2) :
    modelHandle k m 1 a p ≤ a * γe ^ 2 := by
  rw [modelHandle_def, one_mul]
  linarith [mul_le_mul_of_nonneg_left ht ha, shape_fst_nonneg p]

/-- On the collar where `Hc ≥ x₁`, the glued function is `e ∘ Hc`. -/
private lemma glueShape_shape_eq_of_le {a γe c₀ x₁ : ℝ} {Hc : ℝ × ℝ → ℝ} {g₀ : ℝ → ℝ}
    {Ω₀ : Set (ℝ × ℝ)} {e : ℝ ≃o ℝ} (ha : 0 ≤ a) (hg₀ : Monotone g₀)
    (hgx₁ : a * γe ^ 2 + 1 ≤ g₀ x₁) (hc₀x₁ : c₀ < x₁)
    (he_gt : ∀ x, c₀ < x → e x = smoothedMax 1 x (g₀ x)) (he_right : ∀ x, x₁ ≤ x → e x = g₀ x)
    (hHΨ : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      γe ^ 2 ≤ (shape p).2 → Hc (shape p) = modelHandle k m 1 a p)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hp : shape p ∈ Ω₀)
    (hH : x₁ ≤ Hc (shape p)) :
    glueShape a 1 c₀ Hc g₀ Ω₀ (shape p) = e (Hc (shape p)) := by
  have hc : c₀ < Hc (shape p) := hc₀x₁.trans_le hH
  rw [glueShape_of_mem hp hc, he_right _ hH]
  by_cases ht : (shape p).2 ≤ γe ^ 2
  · refine smoothedMax_eq_right one_pos ?_
    have h := modelHandle_le_of_snd_le (k := k) (m := m) ha ht
    rw [modelHandle_def, one_mul] at h
    linarith [hg₀ hH]
  · have h := hHΨ p hp (not_le.1 ht).le
    rw [modelHandle_def, one_mul] at h
    rw [← h, ← he_gt _ hc, he_right _ hH]

/-- On the exterior `Ωext` of the collar, `e⁻¹` of the glued function is the collar function. -/
private lemma symm_glueShape_shape_of_mem {a γe c₀ x₁ : ℝ} {Hc : ℝ × ℝ → ℝ} {g₀ : ℝ → ℝ}
    {Ω₀ : Set (ℝ × ℝ)} {e : ℝ ≃o ℝ} {Ωext : Set (EuclideanSpace ℂ (Fin k) ×
      EuclideanSpace ℂ (Fin m))} (ha : 0 ≤ a) (hg₀ : Monotone g₀)
    (hgx₁ : a * γe ^ 2 + 1 ≤ g₀ x₁) (hc₀x₁ : c₀ < x₁) (hx₁ : x₁ ≤ -1)
    (he_gt : ∀ x, c₀ < x → e x = smoothedMax 1 x (g₀ x)) (he_right : ∀ x, x₁ ≤ x → e x = g₀ x)
    (hHΨ : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      γe ^ 2 ≤ (shape p).2 → Hc (shape p) = modelHandle k m 1 a p)
    (hHlt : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      (Hc (shape p) < -1 ↔ p ∉ Ωext))
    (hΩext : ∀ p ∈ Ωext, shape p ∈ Ω₀)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hp : p ∈ Ωext) :
    e.symm (glueShape a 1 c₀ Hc g₀ Ω₀ (shape p)) = Hc (shape p) := by
  have hpΩ := hΩext p hp
  have hH : -1 ≤ Hc (shape p) := not_lt.1 fun h ↦ (hHlt p hpΩ).1 h hp
  rw [OrderIso.symm_apply_eq]
  exact glueShape_shape_eq_of_le ha hg₀ hgx₁ hc₀x₁ he_gt he_right hHΨ hpΩ (hx₁.trans hH)

/-- From the height `γe ²` on, `e⁻¹` of the glued function is the model handle function. -/
private lemma symm_glueShape_shape_of_le_snd {a γe u₃ c₀ : ℝ} {Hc : ℝ × ℝ → ℝ} {g₀ : ℝ → ℝ}
    {Ω₀ : Set (ℝ × ℝ)} {e : ℝ ≃o ℝ} (hu₃ : -u₃ ≤ c₀) (he_le : ∀ x, x ≤ c₀ → e x = x)
    (he_gt : ∀ x, c₀ < x → e x = smoothedMax 1 x (g₀ x))
    (hHΨ : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      γe ^ 2 ≤ (shape p).2 → Hc (shape p) = modelHandle k m 1 a p)
    (hΩc : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), γe ^ 2 ≤ (shape p).2 →
      (shape p).1 < a * (shape p).2 + u₃ → shape p ∈ Ω₀)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (ht : γe ^ 2 ≤ (shape p).2) :
    e.symm (glueShape a 1 c₀ Hc g₀ Ω₀ (shape p)) = modelHandle k m 1 a p := by
  rw [OrderIso.symm_apply_eq]
  by_cases hp : shape p ∈ Ω₀
  · have hH := hHΨ p hp ht
    rcases lt_or_ge c₀ (Hc (shape p)) with hc | hc
    · rw [glueShape_of_mem hp hc, ← hH, he_gt _ hc, hH, modelHandle_def, one_mul]
    · rw [glueShape_of_le hc, he_le _ (hH ▸ hc), modelHandle_def, one_mul]
  · have hs : a * (shape p).2 + u₃ ≤ (shape p).1 := not_lt.1 fun h ↦ hp (hΩc p ht h)
    have hle : modelHandle k m 1 a p ≤ c₀ := by rw [modelHandle_def, one_mul]; linarith
    rw [glueShape_of_notMem hp, he_le _ hle, modelHandle_def, one_mul]

/-- Below the height `γe ²` and from `s = μ` on, `e⁻¹` of the glued function is the model handle
function. -/
private lemma symm_glueShape_shape_of_snd_le {a γe μ c₀ : ℝ} {Hc : ℝ × ℝ → ℝ} {g₀ : ℝ → ℝ}
    {Ω₀ : Set (ℝ × ℝ)} {e : ℝ ≃o ℝ} (ha : 0 ≤ a) (haμ : a * γe ^ 2 - μ ≤ c₀)
    (he_le : ∀ x, x ≤ c₀ → e x = x)
    (hsΩ : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      (shape p).2 ≤ γe ^ 2 → (shape p).1 < μ)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (ht : (shape p).2 ≤ γe ^ 2)
    (hs : μ ≤ (shape p).1) :
    e.symm (glueShape a 1 c₀ Hc g₀ Ω₀ (shape p)) = modelHandle k m 1 a p := by
  have hnot : shape p ∉ Ω₀ := fun h ↦ by linarith [hsΩ p h ht]
  have hle : modelHandle k m 1 a p ≤ c₀ := by
    rw [modelHandle_def, one_mul]
    linarith [mul_le_mul_of_nonneg_left ht ha]
  rw [OrderIso.symm_apply_eq, glueShape_of_notMem hnot, he_le _ hle, modelHandle_def, one_mul]

/-- Off the exterior `Ωext` of the collar, `e⁻¹` of the glued function is less than `-1`. -/
private lemma symm_glueShape_shape_lt {a γe u₃ c₀ x₁ : ℝ} {Hc : ℝ × ℝ → ℝ} {g₀ : ℝ → ℝ}
    {Ω₀ : Set (ℝ × ℝ)} {e : ℝ ≃o ℝ} {Ωext : Set (EuclideanSpace ℂ (Fin k) ×
      EuclideanSpace ℂ (Fin m))} (ha : 0 ≤ a) (hu₃ : -u₃ ≤ c₀)
    (hg₀ : StrictMono g₀) (hc₀x₁ : c₀ < x₁) (hx₁ : x₁ < -1)
    (hgx₁ : a * γe ^ 2 + 1 ≤ g₀ x₁) (hg1 : g₀ x₁ + 1 / 2 < g₀ (-1))
    (he_le : ∀ x, x ≤ c₀ → e x = x) (he_gt : ∀ x, c₀ < x → e x = smoothedMax 1 x (g₀ x))
    (he_right : ∀ x, x₁ ≤ x → e x = g₀ x)
    (hHΨ : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      γe ^ 2 ≤ (shape p).2 → Hc (shape p) = modelHandle k m 1 a p)
    (hHlt : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      (Hc (shape p) < -1 ↔ p ∉ Ωext))
    (hΩc : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), γe ^ 2 ≤ (shape p).2 →
      (shape p).1 < a * (shape p).2 + u₃ → shape p ∈ Ω₀)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hp : p ∉ Ωext) :
    e.symm (glueShape a 1 c₀ Hc g₀ Ω₀ (shape p)) < -1 := by
  by_cases ht : γe ^ 2 ≤ (shape p).2
  · rw [symm_glueShape_shape_of_le_snd hu₃ he_le he_gt hHΨ hΩc ht]
    by_cases hpΩ : shape p ∈ Ω₀
    · rw [← hHΨ p hpΩ ht]
      exact (hHlt p hpΩ).2 hp
    · have hs : a * (shape p).2 + u₃ ≤ (shape p).1 := not_lt.1 fun h ↦ hpΩ (hΩc p ht h)
      rw [modelHandle_def, one_mul]
      linarith
  rw [OrderIso.symm_apply_lt, he_right _ hx₁.le]
  have hst := modelHandle_le_of_snd_le (k := k) (m := m) ha (not_le.1 ht).le
  rw [modelHandle_def, one_mul] at hst
  by_cases hin : shape p ∈ Ω₀ ∧ c₀ < Hc (shape p)
  · have hlt1 : Hc (shape p) < -1 := (hHlt p hin.1).2 hp
    by_cases hH : x₁ ≤ Hc (shape p)
    · rw [glueShape_shape_eq_of_le ha hg₀.monotone hgx₁ hc₀x₁ he_gt he_right hHΨ hin.1 hH,
        ← he_right (-1) hx₁.le]
      exact e.strictMono hlt1
    · rw [glueShape_of_mem hin.1 hin.2]
      have h₁ := hg₀ (not_le.1 hH)
      have h₂ := smoothedMax_le_max_add one_pos (a * (shape p).2 - (shape p).1)
        (g₀ (Hc (shape p)))
      have h₃ : max (a * (shape p).2 - (shape p).1) (g₀ (Hc (shape p))) < g₀ (-1) - 1 / 2 :=
        max_lt (by linarith) (by linarith)
      linarith
  · rw [glueShape_def, ite_eq_right hin]
    linarith

/-- The function `e⁻¹ ∘ F` of the shape coordinates is smooth at every point `shape p`, with
positive slope in `t` and nonpositive slope in `s`, if `F` is and `e⁻¹` is smooth with positive
derivative. -/
private lemma contDiffAt_symm_comp_shape {F : ℝ × ℝ → ℝ} {e : ℝ ≃o ℝ}
    (hes : ContDiff ℝ ∞ e.symm) (hes' : ∀ y, 0 < deriv e.symm y)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hF : ContDiffAt ℝ ∞ F (shape p) ∧ 0 < fderiv ℝ F (shape p) (0, 1) ∧
      fderiv ℝ F (shape p) (1, 0) ≤ 0) :
    ContDiffAt ℝ ∞ (⇑e.symm ∘ F) (shape p) ∧ 0 < fderiv ℝ (⇑e.symm ∘ F) (shape p) (0, 1) ∧
      fderiv ℝ (⇑e.symm ∘ F) (shape p) (1, 0) ≤ 0 := by
  obtain ⟨hc, h1, h2⟩ := hF
  have hd : HasFDerivAt (⇑e.symm ∘ F)
      (deriv e.symm (F (shape p)) • fderiv ℝ F (shape p)) (shape p) :=
    ((hes.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt _
      (hc.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hes.contDiffAt.comp _ hc, ?_, ?_⟩ <;>
    rw [hd.fderiv, smul_apply, smul_eq_mul]
  · exact mul_pos (hes' _) h1
  · exact mul_nonpos_of_nonneg_of_nonpos (hes' _).le h2

/-- **The model surrounding of the handle** (Cieliebak–Eliashberg, Corollary 4.4, the end
`t = 1` of the homotopy). For `1 < a` and `0 < γ < 1` there are `δ ∈ (0, γ)`, a function `H` of
the shape coordinates `(s, t)` and a function `g : ℝ → ℝ` such that, with `Ψ = H ∘ shape`:
* `H` is smooth at every point `shape p`, with `∂H/∂t > 0` and `∂H/∂s ≤ 0` there (so `Ψ` is
  smooth);
* `g` is smooth with `g' > 0` and `g'' ≥ 0`, and `g ∘ Ψ` is strictly plurisubharmonic at every
  point of `ℂᵏ × ℂᵐ`;
* `Ψ` is the model handle function `Ψst = a t - s` where `γ ² ≤ t` or `(1 + γ) ² ≤ s`;
* `Ψ = -1` where `t = δ ²` and `s ≤ 1`, and `Ψ < -1` where `t < δ ²` and `s ≤ 1`;
* `-1` is a regular value of `Ψ`;
* there are a smooth `e : ℝ → ℝ` with `e' > 0` everywhere and a height `t₀ > 0` such that
  `Ψ = e ∘ Ψst` where `t < t₀`. -/
theorem exists_modelSurround {a γ : ℝ} (ha : 1 < a) (hγ : γ ∈ Ioo 0 1) :
    ∃ δ ∈ Ioo 0 γ, ∃ (H : ℝ × ℝ → ℝ) (g : ℝ → ℝ),
      (∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        ContDiffAt ℝ ∞ H (shape p) ∧ 0 < fderiv ℝ H (shape p) (0, 1) ∧
          fderiv ℝ H (shape p) (1, 0) ≤ 0) ∧
      ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧ (∀ x, 0 ≤ iteratedDeriv 2 g x) ∧
      (∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        IsStrictlyPlurisubharmonicAt (g ∘ H ∘ shape) p) ∧
      (∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        γ ^ 2 ≤ (shape p).2 ∨ (1 + γ) ^ 2 ≤ (shape p).1 →
          H (shape p) = modelHandle k m 1 a p) ∧
      (∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        (shape p).2 = δ ^ 2 → (shape p).1 ≤ 1 → H (shape p) = -1) ∧
      (∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        (shape p).2 < δ ^ 2 → (shape p).1 ≤ 1 → H (shape p) < -1) ∧
      (∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        H (shape p) = -1 → fderiv ℝ (H ∘ shape) p ≠ 0) ∧
      ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ x, 0 < deriv e x) ∧ ∃ t₀ > 0,
        ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
          (shape p).2 < t₀ → H (shape p) = e (modelHandle k m 1 a p) := by
  obtain ⟨hγ₀, hγ₁⟩ := hγ
  have ha₀ : 0 ≤ a := by linarith
  -- Step 1: the collar at a smaller width `γe`, below `s = (1 + γ) ²`.
  obtain ⟨γe, σ, hγe, hγeγ, hσ, hμ⟩ :=
    exists_collarWidth (M := max 64 a) (by simp) hγ₀
  set μ := max 64 a * γe ^ 2 + 1 + σ
  have haγe : a * γe ^ 2 ≤ max 64 a * γe ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have haγe₀ : 0 ≤ a * γe ^ 2 := mul_nonneg ha₀ (sq_nonneg _)
  have hγe2 : γe ^ 2 < γ ^ 2 := pow_lt_pow_left₀ hγeγ hγe.le two_ne_zero
  obtain ⟨δ₀, hδ₀⟩ :=
    (exists_modelHandle_collar_level (k := k) (m := m) ha hγe hσ).exists
  obtain ⟨γ', t₁, -, hδγ', hγ't₁, ht₁γ, u₂, hu₂, -, ε₀, -, σ₀, -, ρ, T, -, hρc, -, -, -, -, -,
    ⟨u₁, hu₁, hconst⟩, hρ10, hρ1δ, δ₁, hδ₁, hδ₁t₁, G, -, -, -, -, Hc, Ω, hΩo, hΩext, hHΩ, -,
    hsΩ, u₃, ⟨hu₃₁, hu₃₂⟩, Ω₀, rfl, hcl, hρu₃, hΩc⟩ := hδ₀
  have hu₃σ : u₃ < 1 + σ := hu₃₂.trans_le (min_le_right _ _)
  have hu₃u₂ : u₃ < u₂ := hu₃₂.trans_le (min_le_left _ _)
  -- Leaves `1` and `u₃` are positive on `[0, ∞)`.
  have hpos : ∀ u ∈ Icc (-64 * δ₀ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R :=
    fun u hu R hR ↦ (hρc u hu R hR).1.pos_value
  have hρ1pos : ∀ R, 0 ≤ R → 0 < ρ 1 R := fun R hR ↦
    cylinderLeaf_pos_of_nonneg hpos hconst (by nlinarith) ⟨hu₁.le, hu₂.le⟩ hR
  have hρu₃pos : 0 < ρ u₃ 0 :=
    cylinderLeaf_pos_of_nonneg hpos hconst (by nlinarith) ⟨by linarith, hu₃u₂.le⟩ le_rfl
  -- The clauses of the collar that are used.
  have hHΨ : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
      shape p ∈ Ω₀ → γe ^ 2 ≤ (shape p).2 → Hc (shape p) = modelHandle k m 1 a p :=
    fun p hp ↦ (hHΩ p hp).2.2.2.2.2.1
  have hH1 : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      (Hc (shape p) = -1 ↔ shape p ∈ modelHandleShapeHypersurface (ρ 1) t₁ G) :=
    fun p hp ↦ (hHΩ p hp).2.2.2.2.2.2.2.1
  have hHlt : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      (Hc (shape p) < -1 ↔ p ∉ modelHandleExterior k m (ρ 1) t₁ G) :=
    fun p hp ↦ (hHΩ p hp).2.2.2.2.2.2.2.2.1
  -- Step 6: the glue `F` of `Ψst` and `g₀ ∘ Hc`, and the reparametrization `e`, the identity
  -- up to `c₀` and `g₀` from `-1 - η` on.
  set c₀ := (-u₃ - 1) / 2 with hc₀def
  set η := (u₃ - 1) / 8 with hηdef
  obtain ⟨g₀, C, κ, l, hC, hl, hg₀def, hg₀η, hg₀ε, hg₀1, -, hpsh, hFs⟩ :=
    exists_modelHandle_glueShape (k := k) (m := m) (γ := γe) (μ := μ) (c₀ := c₀) (η := η)
      (ε := η) (d := 1) ha (by linarith) hΩo
      (fun p hp ↦ by
        obtain ⟨-, h₁, h₂, h₃, h₄, h₅, -⟩ := hHΩ p hp
        exact ⟨h₁, h₂, h₃, h₄, h₅⟩) hsΩ hcl (by linarith) (by linarith) (by linarith) one_pos
      (by linarith)
  set F := glueShape a 1 c₀ Hc g₀ Ω₀ with hFdef
  have hA : 0 < C + 1 := by linarith
  have hg₀m : StrictMono g₀ := by
    rw [funext hg₀def]
    exact strictMono_const_add_mul_exp hl hA
  have hg₀c₀ : g₀ c₀ + 1 < c₀ := by
    have := hg₀m (show c₀ < c₀ + η by linarith)
    linarith
  obtain ⟨e, he_le, he_gt, he_right, hed, hed', he2, hes, hesd'⟩ :=
    exists_orderIso_reparam hl hA hg₀def hg₀c₀ (x₁ := -1 - η) (by linarith) (by linarith)
  have hgx₁ : a * γe ^ 2 + 1 ≤ g₀ (-1 - η) := by linarith
  have hlt : ∀ p ∉ modelHandleExterior k m (ρ 1) t₁ G, e.symm (F (shape p)) < -1 :=
    fun p ↦ symm_glueShape_shape_lt ha₀ (by linarith) hg₀m (by linarith) (by linarith) hgx₁
      (by linarith) he_le he_gt he_right hHΨ hHlt hΩc
  -- `Ψ = e⁻¹ ∘ F` is the collar function on `Ωext`.
  have hext : ∀ p ∈ modelHandleExterior k m (ρ 1) t₁ G,
      e.symm (F (shape p)) = Hc (shape p) :=
    fun p ↦ symm_glueShape_shape_of_mem ha₀ hg₀m.monotone hgx₁ (by linarith) (by linarith) he_gt
      he_right hHΨ hHlt fun _ hp ↦ hΩext hp
  have hHout := fun p ↦ contDiffAt_symm_comp_shape (k := k) (m := m) hes hesd' (hFs p)
  -- Step 5: the clauses on the core, with `δ = ρ 1 0`.
  have hγ'γ : γ' < γ := lt_of_pow_lt_pow_left₀ 2 hγ₀.le (by linarith)
  have hconst1 : ∀ R ∈ Icc (0 : ℝ) 1, ρ 1 R = ρ 1 0 := hconst 1 ⟨hu₁.le, hu₂.le⟩
  have hδ₁' : ρ 1 0 ^ 2 < t₁ := (pow_lt_pow_left₀ hδ₁ hρ10.le two_ne_zero).trans hδ₁t₁
  have hcomp : (⇑e ∘ (⇑e.symm ∘ F) ∘ shape :
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ) = F ∘ shape :=
    funext fun p ↦ e.apply_symm_apply _
  refine ⟨ρ 1 0, ⟨hρ10, hρ1δ.trans (hδγ'.trans hγ'γ)⟩, ⇑e.symm ∘ F, e, hHout, hed, hed',
    he2, fun p ↦ by rw [hcomp]; exact (hpsh p).2, fun p hp ↦ ?_, fun p ht hs ↦ ?_,
    fun p ht hs ↦ ?_, fun p hp ↦ ?_, ⇑e.symm, hes, hesd', ρ u₃ 0 ^ 2, by positivity,
    fun p ht ↦ ?_⟩
  · by_cases ht : γe ^ 2 ≤ (shape p).2
    · exact symm_glueShape_shape_of_le_snd (by linarith) he_le he_gt hHΨ hΩc ht
    · have hs : (1 + γ) ^ 2 ≤ (shape p).1 := hp.resolve_left fun h ↦
        ht (hγe2.le.trans h)
      exact symm_glueShape_shape_of_snd_le ha₀ (by linarith) he_le hsΩ (not_le.1 ht).le
        (by linarith)
  · have hmem : shape p ∈ modelHandleShapeHypersurface (ρ 1) t₁ G :=
      mem_modelHandleShapeHypersurface_of_snd_eq hρ10.le hconst1 hδ₁'.le hs ht
    have hpe : p ∈ modelHandleExterior k m (ρ 1) t₁ G :=
      mem_modelHandleExterior.2 (modelHandleShapeHypersurface_subset_modelHandleShapeExterior hmem)
    rw [Function.comp_apply, hext p hpe]
    exact (hH1 p (hΩext hpe)).2 hmem
  · refine hlt p (mt mem_modelHandleExterior.1 ?_)
    exact notMem_modelHandleShapeExterior_of_snd_lt hρ10.le hconst1 hδ₁'.le hs
      (shape_snd_nonneg p) ht
  · have hpe : p ∈ modelHandleExterior k m (ρ 1) t₁ G := by
      by_contra h
      have := hlt p h
      rw [Function.comp_apply] at hp
      linarith
    have hmem := (hH1 p (hΩext hpe)).1 (by rw [← hext p hpe]; exact hp)
    exact fderiv_comp_shape_ne_zero ((hHout p).1.differentiableAt (by simp))
      (snd_pos_of_mem_modelHandleShapeHypersurface hρ1pos ((sq_nonneg γ').trans_lt hγ't₁) hmem)
      (hHout p).2.1.ne'
  · have hnot : shape p ∉ Ω₀ := fun h ↦ by linarith [hρu₃ p h]
    simp only [Function.comp_apply]
    rw [hFdef, glueShape_of_notMem hnot, modelHandle_def, one_mul]

end SymplecticGeometry

end
