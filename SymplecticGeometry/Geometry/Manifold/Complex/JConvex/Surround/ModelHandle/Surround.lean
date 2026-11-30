/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.GlueShape

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Glue
import SymplecticGeometry.Analysis.SpecialFunctions.ConstAddMulExp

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
`shape p`, increasing in `t` and nonincreasing in `s` there, by
`SymplecticGeometry.contDiffAt_glueShape`, once `g₀ c₀ + d < Ψst` on the level `c₀` of `Hc`. This
last condition follows from the normalization `g₀ (c₀ + η) = -μ - d` and the bound `-μ < Ψst`
on the collar.

## Main results

* `SymplecticGeometry.exists_modelHandle_glueShape`: the reparametrization `g₀` with its bounds,
  and the smoothness, strict plurisubharmonicity and slopes of
  `glueShape a d c₀ H g₀ Ω₀ ∘ shape`.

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
    have hΨ : -μ ≤ modelHandle k m 1 a p := by
      rcases le_or_gt (shape p).2 (γ ^ 2) with ht | ht
      · rw [modelHandle_def]
        nlinarith [hs p hp ht, shape_snd_nonneg p]
      · rw [← (hH p hp).2.2.2.2 ht.le]
        linarith
    linarith
  refine contDiffAt_glueShape (by linarith) hd hc₀u (by fun_prop) (fun x ↦ ?_)
    (fun p hp ↦ ⟨(hH p hp).1, (hH p hp).2.1, (hH p hp).2.2.1⟩) hcl hc₀
  rw [deriv_const_add_mul_exp]
  positivity

end SymplecticGeometry

end
