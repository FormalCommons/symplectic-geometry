/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.GlueShape

import Mathlib.Analysis.Convex.Deriv
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Collar
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Glue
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
    have hΨ : -μ ≤ modelHandle k m 1 a p :=
      neg_le_modelHandle (by linarith) (hs p hp) (hH p hp).2.2.2.2 (by linarith)
    linarith
  refine contDiffAt_glueShape (by linarith) hd hc₀u (by fun_prop) (fun x ↦ ?_)
    (fun p hp ↦ ⟨(hH p hp).1, (hH p hp).2.1, (hH p hp).2.2.1⟩) hcl hc₀
  rw [deriv_const_add_mul_exp]
  positivity


/-- The inverse of an order isomorphism `e` of `ℝ` with positive slope, both differentiable,
has positive slope. -/
private theorem deriv_orderIso_symm_pos {e : ℝ ≃o ℝ} (he : Differentiable ℝ e)
    (he' : ∀ x, 0 < deriv e x) (hs : Differentiable ℝ e.symm) (y : ℝ) :
    0 < deriv e.symm y := by
  have h : HasDerivAt (⇑e ∘ ⇑e.symm) (deriv e (e.symm y) * deriv e.symm y) y :=
    (he _).hasDerivAt.comp y (hs y).hasDerivAt
  have hid : ⇑e ∘ ⇑e.symm = id := funext e.apply_symm_apply
  rw [hid] at h
  have h1 := h.unique (hasDerivAt_id y)
  exact (mul_pos_iff_of_pos_left (he' _)).1 (h1 ▸ one_pos)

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
  `Ψ = e ∘ Ψst` where `t < t₀`.

Milestone: *Corollary 4.4*. -/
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
  -- Step 1: the collar at a smaller `γe`, with `σ = γ / 2`, so that
  -- `μ = max 64 a * γe ^ 2 + 1 + σ < (1 + γ) ^ 2`.
  set M := max 64 a
  have hM : 64 ≤ M := le_max_left _ _
  have haM : a ≤ M := le_max_right _ _
  set γe := γ / (2 * M) with hγedef
  have hγe : 0 < γe := by positivity
  have hγeγ : γe < γ := by
    rw [hγedef, div_lt_iff₀ (by positivity)]
    nlinarith
  have hγe2 : γe ^ 2 < γ ^ 2 := pow_lt_pow_left₀ hγeγ hγe.le two_ne_zero
  have hMγe : M * γe ^ 2 ≤ γ / 4 := by
    have h : M * γe ^ 2 = γ ^ 2 / (4 * M) := by
      rw [hγedef]
      field_simp
      ring
    rw [h, div_le_iff₀ (by positivity)]
    nlinarith
  set σ := γ / 2 with hσdef
  have hσ : 0 < σ := by positivity
  set μ := M * γe ^ 2 + 1 + σ
  have hμ : μ < (1 + γ) ^ 2 := by nlinarith
  have haγe : a * γe ^ 2 ≤ M * γe ^ 2 := mul_le_mul_of_nonneg_right haM (by positivity)
  obtain ⟨δ₀, hδ₀⟩ :=
    (exists_modelHandle_collar_level (k := k) (m := m) ha hγe hσ).exists
  obtain ⟨γ', t₁, -, hδγ', hγ't₁, ht₁γ, u₂, hu₂, -, ε₀, -, σ₀, -, ρ, T, -, hρc, -, -, -, -, -,
    ⟨u₁, hu₁, hconst⟩, hρ10, hρ1δ, δ₁, hδ₁, hδ₁t₁, G, -, -, -, -, Hc, Ω, hΩo, hΩext, hHΩ, -,
    hsΩ, u₃, ⟨hu₃₁, hu₃₂⟩, Ω₀, rfl, hcl, hρu₃, hΩc⟩ := hδ₀
  have hu₃σ : u₃ < 1 + σ := hu₃₂.trans_le (min_le_right _ _)
  have hu₃u₂ : u₃ < u₂ := hu₃₂.trans_le (min_le_left _ _)
  have hsΩ' : ∀ p ∈ (shape ⁻¹' Ω₀ : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))),
      (shape p).2 ≤ γe ^ 2 → (shape p).1 < μ := hsΩ
  have hMγe₀ : 0 ≤ M * γe ^ 2 := by positivity
  -- Leaves `1` and `u₃` are positive on `[0, ∞)`.
  have hpos : ∀ u ∈ Icc (-64 * δ₀ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R :=
    fun u hu R hR ↦ (hρc u hu R hR).1.pos_value
  have hρ1pos : ∀ R, 0 ≤ R → 0 < ρ 1 R := fun R hR ↦
    cylinderLeaf_pos_of_nonneg hpos hconst (by nlinarith) ⟨hu₁.le, hu₂.le⟩ hR
  have hρu₃pos : 0 < ρ u₃ 0 :=
    cylinderLeaf_pos_of_nonneg hpos hconst (by nlinarith) ⟨by linarith, hu₃u₂.le⟩ le_rfl
  -- Step 6: the glue of `Ψst` and `g₀ ∘ Hc`.
  set c₀ := (-u₃ - 1) / 2 with hc₀def
  set η := (u₃ - 1) / 8 with hηdef
  obtain ⟨g₀, C, κ, l, hC, hl, hg₀def, hg₀η, hg₀ε, hg₀1, -, hpsh, hFs⟩ :=
    exists_modelHandle_glueShape (k := k) (m := m) (γ := γe) (μ := μ) (c₀ := c₀) (η := η)
      (ε := η) (d := 1) ha (by linarith) hΩo
      (fun p hp ↦ by
        obtain ⟨-, h₁, h₂, h₃, h₄, h₅, -⟩ := hHΩ p hp
        exact ⟨h₁, h₂, h₃, h₄, h₅⟩) hsΩ' hcl (by linarith) (by linarith) (by linarith) one_pos
      (by linarith)
  set F := glueShape a 1 c₀ Hc g₀ Ω₀ with hFdef
  have hA : 0 < C + 1 := by linarith
  have ha₀ : 0 ≤ a := by linarith
  have haγe₀ : 0 ≤ a * γe ^ 2 := mul_nonneg ha₀ (sq_nonneg _)
  have hg₀eq : g₀ = fun x ↦ κ + l * exp ((C + 1) * x) := funext hg₀def
  have hg₀s : ContDiff ℝ ∞ g₀ := by rw [hg₀eq]; fun_prop
  have hg₀m : StrictMono g₀ := by rw [hg₀eq]; exact strictMono_const_add_mul_exp hl hA
  have hg₀c : ConvexOn ℝ (Ici c₀) g₀ := by
    refine (Monotone.convexOn_univ_of_deriv (hg₀s.differentiable (by simp)) ?_).subset
      (subset_univ _) (convex_Ici _)
    intro x y hxy
    simp only [hg₀eq, deriv_const_add_mul_exp]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (mul_pos hl hA).le
  have hg₀c₀ : g₀ c₀ + 1 < c₀ := by
    have := hg₀m (show c₀ < c₀ + η by linarith)
    linarith
  -- The reparametrization `e = h` of the real line, the identity up to `c₀` and `g₀` from
  -- `-1 - η` on.
  obtain ⟨e, he, hes⟩ :=
    exists_orderIso_ite_smoothedMax (n := ⊤) one_pos hg₀c hg₀s ENat.top_ne_zero hg₀c₀
  have he_le : ∀ x, x ≤ c₀ → e x = x := fun x hx ↦ by rw [he]; simp [not_lt.2 hx]
  have he_gt : ∀ x, c₀ < x → e x = smoothedMax 1 x (g₀ x) := fun x hx ↦ by rw [he]; simp [hx]
  have he_right : ∀ x, -1 - η ≤ x → e x = g₀ x := fun x hx ↦ by
    rw [he]
    exact ite_smoothedMax_eq_right one_pos hg₀c hg₀c₀.le (by linarith) (by linarith) hx
  have hed : ContDiff ℝ ∞ e := by rw [he]; exact contDiff_ite_smoothedMax one_pos hg₀s hg₀c₀
  have hed' : ∀ x, 0 < deriv e x := fun x ↦ by
    rw [he]
    exact zero_lt_one.trans_le
      (one_le_deriv_ite_smoothedMax one_pos hg₀c (hg₀s.differentiable (by simp)) hg₀c₀ x)
  have hesd : Differentiable ℝ e.symm := hes.differentiable (by simp)
  have hesd' := deriv_orderIso_symm_pos (hed.differentiable (by simp)) hed' hesd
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
  -- The values of the glued function.
  have hFst : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
      ¬ (shape p ∈ Ω₀ ∧ c₀ < Hc (shape p)) →
      F (shape p) = modelHandle k m 1 a p := fun p h ↦ by
    rw [hFdef, glueShape_def, ite_eq_right h, modelHandle_def, one_mul]
  have hFin : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
      shape p ∈ Ω₀ → c₀ < Hc (shape p) →
      F (shape p) = smoothedMax 1 (modelHandle k m 1 a p) (g₀ (Hc (shape p))) :=
    fun p hp hc ↦ by rw [hFdef, glueShape_of_mem hp hc, modelHandle_def, one_mul]
  have hΨst_le : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
      (shape p).2 ≤ γe ^ 2 → modelHandle k m 1 a p ≤ a * γe ^ 2 :=
    fun p ht ↦ by
      rw [modelHandle_def, one_mul]
      linarith [mul_le_mul_of_nonneg_left ht ha₀, shape_fst_nonneg p]
  have hFe : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
      shape p ∈ Ω₀ → -1 - η ≤ Hc (shape p) → F (shape p) = e (Hc (shape p)) := by
    intro p hp hH
    have hc : c₀ < Hc (shape p) := by linarith
    rw [hFin p hp hc, he_right _ hH]
    by_cases ht : (shape p).2 ≤ γe ^ 2
    · refine smoothedMax_eq_right one_pos ?_
      linarith [hg₀m.monotone hH, hΨst_le p ht]
    · rw [← hHΨ p hp (not_le.1 ht).le, ← he_gt _ hc, he_right _ hH]
  have hsymm : ∀ (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) x,
      F (shape p) = e x → e.symm (F (shape p)) = x := by
    intro p x h
    rw [h, e.symm_apply_apply]
  -- `Ψ = Ψst` from the height `γe ^ 2` on.
  have hA' : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
      γe ^ 2 ≤ (shape p).2 → e.symm (F (shape p)) = modelHandle k m 1 a p := by
    intro p ht
    refine hsymm p _ ?_
    by_cases hp : shape p ∈ Ω₀
    · have hH := hHΨ p hp ht
      rcases lt_or_ge c₀ (Hc (shape p)) with hc | hc
      · rw [hFin p hp hc, ← hH, he_gt _ hc]
      · rw [hFst p (fun h ↦ (not_lt.2 hc) h.2), ← hH, he_le _ hc]
    · have hs : a * (shape p).2 + u₃ ≤ (shape p).1 := not_lt.1 fun h ↦ hp (hΩc p ht h)
      have hle : modelHandle k m 1 a p ≤ c₀ := by rw [modelHandle_def, one_mul]; linarith
      rw [hFst p (fun h ↦ hp h.1), he_le _ hle]
  have hΨst : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
      γ ^ 2 ≤ (shape p).2 ∨ (1 + γ) ^ 2 ≤ (shape p).1 →
      e.symm (F (shape p)) = modelHandle k m 1 a p := by
    intro p hp
    by_cases ht : γe ^ 2 ≤ (shape p).2
    · exact hA' p ht
    have ht' := (not_le.1 ht).le
    have hs : (1 + γ) ^ 2 ≤ (shape p).1 := hp.resolve_left fun h ↦ ht (hγe2.le.trans h)
    have hnot : shape p ∉ Ω₀ := fun h ↦ by linarith [hsΩ' p h ht']
    have hle : modelHandle k m 1 a p ≤ c₀ := by
      rw [modelHandle_def, one_mul]
      linarith [mul_le_mul_of_nonneg_left ht' ha₀]
    exact hsymm p _ (by rw [hFst p (fun h ↦ hnot h.1), he_le _ hle])
  -- `Ψ` is the collar function on `Ωext` and less than `-1` off it.
  have hext : ∀ p ∈ modelHandleExterior k m (ρ 1) t₁ G,
      e.symm (F (shape p)) = Hc (shape p) := by
    intro p hp
    have hpΩ := hΩext hp
    have hH : ¬ Hc (shape p) < -1 := fun h ↦ (hHlt p hpΩ).1 h hp
    exact hsymm p _ (hFe p hpΩ (by linarith [not_lt.1 hH]))
  have hlt : ∀ p ∉ modelHandleExterior k m (ρ 1) t₁ G, e.symm (F (shape p)) < -1 := by
    intro p hp
    by_cases ht : γe ^ 2 ≤ (shape p).2
    · rw [hA' p ht]
      by_cases hpΩ : shape p ∈ Ω₀
      · rw [← hHΨ p hpΩ ht]
        exact (hHlt p hpΩ).2 hp
      · have hs : a * (shape p).2 + u₃ ≤ (shape p).1 := not_lt.1 fun h ↦ hpΩ (hΩc p ht h)
        rw [modelHandle_def, one_mul]
        linarith
    rw [OrderIso.symm_apply_lt, he_right _ (by linarith)]
    have hst := hΨst_le p (not_le.1 ht).le
    by_cases hin : shape p ∈ Ω₀ ∧ c₀ < Hc (shape p)
    · have hlt1 : Hc (shape p) < -1 := (hHlt p hin.1).2 hp
      by_cases hH : -1 - η ≤ Hc (shape p)
      · rw [hFe p hin.1 hH, ← he_right (-1) (by linarith)]
        exact e.strictMono hlt1
      · rw [hFin p hin.1 hin.2]
        have h₁ := hg₀m (not_le.1 hH)
        have h₂ := smoothedMax_le_max_add one_pos (modelHandle k m 1 a p) (g₀ (Hc (shape p)))
        have h₃ : max (modelHandle k m 1 a p) (g₀ (Hc (shape p))) < g₀ (-1) - 1 / 2 :=
          max_lt (by linarith) (by linarith)
        linarith
    · rw [hFst p hin]
      linarith
  -- The function of the shape coordinates is smooth, with the signs of its slopes.
  have hHout : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
      ContDiffAt ℝ ∞ (⇑e.symm ∘ F) (shape p) ∧ 0 < fderiv ℝ (⇑e.symm ∘ F) (shape p) (0, 1) ∧
        fderiv ℝ (⇑e.symm ∘ F) (shape p) (1, 0) ≤ 0 := by
    intro p
    obtain ⟨hc, h1, h2⟩ := hFs p
    have hd : HasFDerivAt (⇑e.symm ∘ F)
        (deriv e.symm (F (shape p)) • fderiv ℝ F (shape p)) (shape p) :=
      (hesd _).hasDerivAt.comp_hasFDerivAt _ (hc.differentiableAt (by simp)).hasFDerivAt
    refine ⟨hes.contDiffAt.comp _ hc, ?_, ?_⟩ <;>
      rw [hd.fderiv, smul_apply, smul_eq_mul]
    · exact mul_pos (hesd' _) h1
    · exact mul_nonpos_of_nonneg_of_nonpos (hesd' _).le h2
  -- Step 5: the clauses on the core, with `δ = ρ 1 0`.
  have hγ'γ : γ' < γ := lt_of_pow_lt_pow_left₀ 2 hγ₀.le (by linarith)
  have hρs : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
      (shape p).1 ≤ 1 → ρ 1 √(shape p).1 = ρ 1 0 := fun p hs ↦
    hconst 1 ⟨hu₁.le, hu₂.le⟩ _ ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one⟩
  have hδ₁' : ρ 1 0 ^ 2 < t₁ := (pow_lt_pow_left₀ hδ₁ hρ10.le two_ne_zero).trans hδ₁t₁
  have hcomp : (⇑e ∘ (⇑e.symm ∘ F) ∘ shape :
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ) = F ∘ shape :=
    funext fun p ↦ e.apply_symm_apply _
  refine ⟨ρ 1 0, ⟨hρ10, hρ1δ.trans (hδγ'.trans hγ'γ)⟩, ⇑e.symm ∘ F, e, hHout, hed, hed',
    fun x ↦ ?_, fun p ↦ by rw [hcomp]; exact (hpsh p).2, hΨst, fun p ht hs ↦ ?_,
    fun p ht hs ↦ ?_, fun p hp ↦ ?_, ⇑e.symm, hes, hesd', ρ u₃ 0 ^ 2, by positivity,
    fun p ht ↦ ?_⟩
  · rw [he]
    exact iteratedDeriv_two_ite_smoothedMax_nonneg one_pos hg₀c
      (hg₀s.of_le (by simp)) hg₀c₀ x
  · have hmem : shape p ∈ modelHandleShapeHypersurface (ρ 1) t₁ G :=
      mem_modelHandleShapeHypersurface.2
        (Or.inl ⟨by rw [ht]; exact hδ₁'.le, by rw [hρs p hs, ht, Real.sqrt_sq hρ10.le]⟩)
    have hpe : p ∈ modelHandleExterior k m (ρ 1) t₁ G :=
      mem_modelHandleExterior.2 (modelHandleShapeHypersurface_subset_modelHandleShapeExterior hmem)
    rw [Function.comp_apply, hext p hpe]
    exact (hH1 p (hΩext hpe)).2 hmem
  · refine hlt p fun hpe ↦ ?_
    rw [mem_modelHandleExterior, mem_modelHandleShapeExterior] at hpe
    rcases hpe with ⟨-, h⟩ | ⟨h, -⟩
    · rw [hρs p hs] at h
      have : √(shape p).2 < ρ 1 0 := by
        rw [← Real.sqrt_sq hρ10.le]
        exact Real.sqrt_lt_sqrt (shape_snd_nonneg p) ht
      linarith
    · linarith
  · have hpe : p ∈ modelHandleExterior k m (ρ 1) t₁ G := by
      by_contra h
      have := hlt p h
      rw [Function.comp_apply] at hp
      linarith
    have hmem := (hH1 p (hΩext hpe)).1 (by rw [← hext p hpe]; exact hp)
    have ht : 0 < (shape p).2 := by
      rw [mem_modelHandleShapeHypersurface] at hmem
      rcases hmem with ⟨-, h⟩ | ⟨h, -⟩
      · exact Real.sqrt_pos.1 (h ▸ hρ1pos _ (Real.sqrt_nonneg _))
      · nlinarith
    exact fderiv_comp_shape_ne_zero ((hHout p).1.differentiableAt (by simp)) ht
      (hHout p).2.1.ne'
  · have hnot : shape p ∉ Ω₀ := fun h ↦ by linarith [hρu₃ p h]
    simp only [Function.comp_apply]
    rw [hFst p (fun h ↦ hnot h.1)]

end SymplecticGeometry

end
