/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Norms of derivatives on products

For `f : E → F` and `g : E → G`, `norm_fderiv_prodMk_le` bounds the operator norm of the
derivative of `y ↦ (f y, g y)` by the larger of the norms of the derivatives of `f` and `g`.
Where both are differentiable this is an equality, by Mathlib's `DifferentiableAt.fderiv_prodMk`
and `ContinuousLinearMap.opNorm_prod`; otherwise the derivative of the pair is zero.

For a real map `G` on a product `Eₛ × Eᵤ`,
`HasFDerivAt.norm_apply_le_mul_norm_fst_add_mul_norm_snd` turns an estimate
`‖G a - G b‖ ≤ c₁ ‖a.1 - b.1‖ + c₂ ‖a.2 - b.2‖` near a point into the bound
`‖G' v‖ ≤ c₁ ‖v.1‖ + c₂ ‖v.2‖` on its derivative there. It restricts `G` to the line
`t ↦ p + t v`, by Mathlib's `HasFDerivAt.hasLineDerivAt` and `HasDerivAt.le_of_lipschitzOn`.
-/

public section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E → F} {g : E → G} {x : E}

/-- The derivative of a pair `y ↦ (f y, g y)` has norm at most the larger of the norms of the
derivatives of `f` and `g`. -/
theorem norm_fderiv_prodMk_le :
    ‖fderiv 𝕜 (fun y ↦ (f y, g y)) x‖ ≤ max ‖fderiv 𝕜 f x‖ ‖fderiv 𝕜 g x‖ := by
  by_cases h : DifferentiableAt 𝕜 f x ∧ DifferentiableAt 𝕜 g x
  · rw [h.1.fderiv_prodMk h.2, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  · rw [fderiv_zero_of_not_differentiableAt fun hp ↦ h ⟨hp.fst, hp.snd⟩, norm_zero]
    positivity

section Lipschitz

open Topology
open scoped NNReal

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ]
  [NormedSpace ℝ Eᵤ] {p : Eₛ × Eᵤ}

/-- A map `G` of `Eₛ × Eᵤ` with derivative `G'` at `p` and an estimate
`‖G a - G b‖ ≤ c₁ ‖a.1 - b.1‖ + c₂ ‖a.2 - b.2‖` on a neighbourhood `s` of `p` satisfies
`‖G' v‖ ≤ c₁ ‖v.1‖ + c₂ ‖v.2‖` for every vector `v`. -/
theorem HasFDerivAt.norm_apply_le_mul_norm_fst_add_mul_norm_snd {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : Eₛ × Eᵤ → Y} {G' : Eₛ × Eᵤ →L[ℝ] Y}
    (hG : HasFDerivAt G G' p) {s : Set (Eₛ × Eᵤ)} (hs : s ∈ 𝓝 p) {c₁ c₂ : ℝ≥0}
    (h : ∀ a ∈ s, ∀ b ∈ s, ‖G a - G b‖ ≤ c₁ * ‖a.1 - b.1‖ + c₂ * ‖a.2 - b.2‖) (v : Eₛ × Eᵤ) :
    ‖G' v‖ ≤ c₁ * ‖v.1‖ + c₂ * ‖v.2‖ := by
  -- The times at which the line `t ↦ p + t v` lies in `s` form a neighbourhood of `0`.
  have hs' : {t : ℝ | p + t • v ∈ s} ∈ 𝓝 0 :=
    (Continuous.tendsto' (by fun_prop) 0 p (by simp)).eventually hs
  have hlip : LipschitzOnWith (c₁ * ‖v.1‖₊ + c₂ * ‖v.2‖₊) (fun t : ℝ ↦ G (p + t • v))
      {t : ℝ | p + t • v ∈ s} := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    have h := h _ ha _ hb
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs] at h
    simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
    linarith
  -- `HasLineDerivAt` is by definition the derivative of `t ↦ G (p + t v)` at `0`.
  have hd : HasDerivAt (fun t : ℝ ↦ G (p + t • v)) (G' v) 0 := hG.hasLineDerivAt v
  simpa using hd.le_of_lipschitzOn hs' hlip

end Lipschitz

end
