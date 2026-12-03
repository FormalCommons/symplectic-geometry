/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
import SymplecticGeometry.Analysis.Calculus.Deriv.OrderIso
import SymplecticGeometry.Analysis.Convex.Deriv

/-!
# The smoothed maximum of the identity and a function convex on a half-line

For `g c + δ < c`, the function equal to `smoothedMax δ x (g x)` for `x > c` and to `x` for
`x ≤ c` glues the identity to the smoothed maximum of the identity and `g`.

## Main declarations

* It is the identity near each `x ≤ c` and the smoothed maximum near each `x > c`
  (`ite_smoothedMax_eventuallyEq_id`, `ite_smoothedMax_eventuallyEq`), so it is `Cⁿ` when `g` is
  (`contDiff_ite_smoothedMax`).
* If `g` is also convex on `[c, ∞)`, then `g - id` is too, and the
  function has slope at least `1` (`one_le_deriv_ite_smoothedMax`), a nonnegative second
  derivative (`iteratedDeriv_two_ite_smoothedMax_nonneg`), and is an order isomorphism of `ℝ`
  that is `Cⁿ` with `Cⁿ` inverse of positive derivative (`exists_orderIso_ite_smoothedMax`,
  which collects these facts).
* It is the identity up to any `x₀` with `g x₀ + δ ≤ x₀` (`ite_smoothedMax_eq_left`), and `g`
  from any `x₁ > c` with `x₁ + δ ≤ g x₁` on (`ite_smoothedMax_eq_right`).
* For `h` convex on `[α, ∞)` with `h α < h β` and `α < β`, some function `A * h + c₀` with
  `A > 0` is joined to the identity by a `Cⁿ` function of slope at least `1` and nonnegative
  second derivative: the identity up to `α`, and `A * h + c₀` from `β` on
  (`ConvexOn.exists_contDiff_eq_id_eq_mul_add`).

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 3, smoothing of maxima; the smoothed maximum of the identity and a
  convex function serves the reparametrization in §4 that Corollary 4.4 uses.
-/

public section

noncomputable section

open Set Filter Topology

namespace SymplecticGeometry

variable {δ : ℝ}

section ite

variable {c : ℝ} {g : ℝ → ℝ}

/-- If `g c + δ < c` and `g` is continuous at `c`, then the function equal to
`smoothedMax δ x (g x)` for `x > c` and to `x` for `x ≤ c` is the identity near every `x ≤ c`. -/
theorem ite_smoothedMax_eventuallyEq_id (hδ : 0 < δ) (hg : ContinuousAt g c)
    (hc : g c + δ < c) {x : ℝ} (hx : x ≤ c) :
    (fun y ↦ if c < y then smoothedMax δ y (g y) else y) =ᶠ[𝓝 x] id := by
  rcases hx.lt_or_eq with hx | rfl
  · filter_upwards [Iio_mem_nhds hx] with y hy
    simp [not_lt.2 (le_of_lt hy)]
  · filter_upwards [smoothedMax_eventuallyEq_left_of_continuousAt (f := fun y ↦ y) hδ
      continuousAt_id hg hc] with y hy
    split_ifs
    exacts [hy, rfl]

/-- The function equal to `smoothedMax δ x (g x)` for `x > c` and to `x` for `x ≤ c` is
`smoothedMax δ y (g y)` near every `x > c`. -/
theorem ite_smoothedMax_eventuallyEq {x : ℝ} (hx : c < x) :
    (fun y ↦ if c < y then smoothedMax δ y (g y) else y) =ᶠ[𝓝 x]
      fun y ↦ smoothedMax δ y (g y) := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp only [mem_Ioi.1 hy, ↓reduceIte]

/-- If `g` is convex on `[c, ∞)` with `g c + δ ≤ c` and `g x₀ + δ ≤ x₀`, then the function equal
to `smoothedMax δ x (g x)` for `x > c` and to `x` for `x ≤ c` is the identity on `(-∞, x₀]`. -/
theorem ite_smoothedMax_eq_left (hδ : 0 < δ) (hg : ConvexOn ℝ (Ici c) g) (hc : g c + δ ≤ c)
    {x₀ x : ℝ} (hx₀ : g x₀ + δ ≤ x₀) (hx : x ≤ x₀) :
    (if c < x then smoothedMax δ x (g x) else x) = x := by
  split_ifs with hcx
  · refine smoothedMax_eq_left hδ ?_
    have h := (hg.sub (concaveOn_id (convex_Ici c))).le_max_of_mem_Icc self_mem_Ici
      (mem_Ici.2 (hcx.le.trans hx)) ⟨hcx.le, hx⟩
    simp only [Pi.sub_apply, id, le_max_iff] at h
    rcases h with h | h <;> linarith
  · rfl

/-- If `g` is convex on `[c, ∞)` with `g c + δ ≤ c` and `x₁ + δ ≤ g x₁` for some `x₁ > c`, then
the function equal to `smoothedMax δ x (g x)` for `x > c` and to `x` for `x ≤ c` is `g` on
`[x₁, ∞)`. -/
theorem ite_smoothedMax_eq_right (hδ : 0 < δ) (hg : ConvexOn ℝ (Ici c) g) (hc : g c + δ ≤ c)
    {x₁ x : ℝ} (hcx₁ : c < x₁) (hx₁ : x₁ + δ ≤ g x₁) (hx : x₁ ≤ x) :
    (if c < x then smoothedMax δ x (g x) else x) = g x := by
  simp only [hcx₁.trans_le hx, ↓reduceIte]
  refine smoothedMax_eq_right hδ ?_
  have h := (hg.sub (concaveOn_id (convex_Ici c))).le_right_of_left_le'' self_mem_Ici
    (mem_Ici.2 (hcx₁.le.trans hx)) hcx₁ hx (by simp only [Pi.sub_apply, id]; linarith)
  simp only [Pi.sub_apply, id] at h
  linarith

/-- If `g` is `Cⁿ` and `g c + δ < c`, then the function equal to `smoothedMax δ x (g x)` for
`x > c` and to `x` for `x ≤ c` is `Cⁿ`. -/
theorem contDiff_ite_smoothedMax {n : ℕ∞} (hδ : 0 < δ) (hg : ContDiff ℝ n g) (hc : g c + δ < c) :
    ContDiff ℝ n fun x ↦ if c < x then smoothedMax δ x (g x) else x := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases le_or_gt x c with hx | hx
  · exact contDiffAt_id.congr_of_eventuallyEq
      (ite_smoothedMax_eventuallyEq_id hδ hg.continuous.continuousAt hc hx)
  · exact (contDiff_id.smoothedMax hg δ).contDiffAt.congr_of_eventuallyEq
      (ite_smoothedMax_eventuallyEq hx)

/-- If `g` is differentiable and convex on `[c, ∞)` with `g c + δ < c`, then the function equal to
`smoothedMax δ x (g x)` for `x > c` and to `x` for `x ≤ c` has slope at least `1` everywhere. -/
theorem one_le_deriv_ite_smoothedMax (hδ : 0 < δ) (hgc : ConvexOn ℝ (Ici c) g)
    (hg : Differentiable ℝ g) (hc : g c + δ < c) (x : ℝ) :
    1 ≤ deriv (fun x ↦ if c < x then smoothedMax δ x (g x) else x) x := by
  rcases le_or_gt x c with hx | hx
  · rw [(ite_smoothedMax_eventuallyEq_id hδ (hg c).continuousAt hc hx).deriv_eq, deriv_id]
  rw [(ite_smoothedMax_eventuallyEq hx).deriv_eq]
  rcases lt_or_ge x (g x + δ) with hxg | hxg
  · refine le_trans ?_ (min_deriv_le_deriv_smoothedMax (f := fun y ↦ y) differentiableAt_id (hg x))
    -- `g - id` is convex on `[c, ∞)` and has grown between `c` and `x`, so its slope at `x` is
    -- positive.
    have h := (hgc.sub (concaveOn_id (convex_Ici c))).slope_le_deriv self_mem_Ici hx.le hx
      ((hg x).sub differentiableAt_id)
    rw [slope_def_field, deriv_sub (hg x) differentiableAt_id, deriv_id] at h
    have : 0 < ((g - id : ℝ → ℝ) x - (g - id : ℝ → ℝ) c) / (x - c) :=
      div_pos (by simp only [Pi.sub_apply, id]; linarith) (by linarith)
    rw [deriv_id'', le_min_iff]
    exact ⟨le_rfl, by linarith⟩
  · rw [deriv_smoothedMax_weighted (f := fun y ↦ y) differentiableAt_id (hg x), deriv_id'',
      smoothedSign_of_le hδ (by linarith)]
    norm_num

/-- If `g` is `C²` and convex on `[c, ∞)` with `g c + δ < c`, then the function equal to
`smoothedMax δ x (g x)` for `x > c` and to `x` for `x ≤ c` has nonnegative second derivative
everywhere. -/
theorem iteratedDeriv_two_ite_smoothedMax_nonneg (hδ : 0 < δ) (hgc : ConvexOn ℝ (Ici c) g)
    (hg : ContDiff ℝ 2 g) (hc : g c + δ < c) (x : ℝ) :
    0 ≤ iteratedDeriv 2 (fun x ↦ if c < x then smoothedMax δ x (g x) else x) x := by
  rcases le_or_gt x c with hx | hx
  · rw [(ite_smoothedMax_eventuallyEq_id hδ hg.continuous.continuousAt hc hx).iteratedDeriv_eq,
      iteratedDeriv_id]
    norm_num
  rw [(ite_smoothedMax_eventuallyEq hx).iteratedDeriv_eq]
  refine iteratedDeriv_two_smoothedMax_nonneg (f := fun y ↦ y) contDiffAt_id hg.contDiffAt hδ.le
    (by rw [iteratedDeriv_fun_id]; norm_num) (hgc.iteratedDeriv_two_nonneg
      (fun y _ ↦ hg.differentiable two_ne_zero y) (by rwa [interior_Ici]))

/-- If `g` is `Cⁿ`, `n ≠ 0`, and convex on `[c, ∞)` with `g c + δ < c`, then the function equal
to `smoothedMax δ x (g x)` for `x > c` and to `x` for `x ≤ c` is an order isomorphism `e` of `ℝ`,
`Cⁿ` with `Cⁿ` inverse, with `1 ≤ e'` and `0 < (e⁻¹)'` everywhere and, if `2 ≤ n`, `0 ≤ e''`
everywhere. -/
theorem exists_orderIso_ite_smoothedMax {n : ℕ∞} (hδ : 0 < δ) (hgc : ConvexOn ℝ (Ici c) g)
    (hg : ContDiff ℝ n g) (hn : n ≠ 0) (hc : g c + δ < c) :
    ∃ e : ℝ ≃o ℝ, ⇑e = (fun x ↦ if c < x then smoothedMax δ x (g x) else x) ∧
      ContDiff ℝ n e ∧ ContDiff ℝ n e.symm ∧ (∀ x, 1 ≤ deriv e x) ∧
      (∀ y, 0 < deriv e.symm y) ∧ (2 ≤ n → ∀ x, 0 ≤ iteratedDeriv 2 e x) := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have h1 := one_le_deriv_ite_smoothedMax hδ hgc (hg.differentiable hn') hc
  obtain ⟨e, he, hes⟩ := (contDiff_ite_smoothedMax hδ hg hc).exists_orderIso_eq_contDiff_symm hn'
    (fun x ↦ zero_lt_one.trans_le (h1 x)) (by
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot c] with y hy
      simp [not_lt.2 hy]) (by
      refine tendsto_atTop_mono (fun x ↦ ?_) tendsto_id
      split_ifs
      exacts [le_smoothedMax_left hδ _ _, le_rfl])
  have h1e : ∀ x, 1 ≤ deriv e x := by rw [he]; exact h1
  refine ⟨e, he, he ▸ contDiff_ite_smoothedMax hδ hg hc, hes, h1e,
    fun y ↦ e.deriv_symm_pos (zero_lt_one.trans_le (h1e _)), fun h2 x ↦ ?_⟩
  rw [he]
  exact iteratedDeriv_two_ite_smoothedMax_nonneg hδ hgc (hg.of_le (WithTop.coe_le_coe.2 h2)) hc x

end ite

end SymplecticGeometry

open SymplecticGeometry in
/-- If `h` is `Cⁿ`, `n ≠ 0`, and convex on `[α, ∞)`, and `h α < h β` for some `β > α`, then there
are `A > 0`, a real `c₀` and a `Cⁿ` function `κ` with `1 ≤ κ'` everywhere and, if `2 ≤ n`,
`0 ≤ κ''` everywhere, such that `κ y = y` for `y ≤ α` and `κ y = A * h y + c₀` for `y ≥ β`. -/
theorem ConvexOn.exists_contDiff_eq_id_eq_mul_add {n : ℕ∞} {h : ℝ → ℝ} {α β : ℝ}
    (hhc : ConvexOn ℝ (Ici α) h) (hh : ContDiff ℝ n h) (hn : n ≠ 0) (hαβ : α < β)
    (hhαβ : h α < h β) :
    ∃ A > 0, ∃ c₀ : ℝ, ∃ κ : ℝ → ℝ, ContDiff ℝ n κ ∧ (∀ y, 1 ≤ deriv κ y) ∧
      (2 ≤ n → ∀ y, 0 ≤ iteratedDeriv 2 κ y) ∧ (∀ y ≤ α, κ y = y) ∧
      ∀ y, β ≤ y → κ y = A * h y + c₀ := by
  -- Join the identity to `g = A * h + c₀` by `smoothedMax 1`, where `g α = α - 2` and
  -- `g β = β + 1`.
  set A := (β - α + 3) / (h β - h α)
  have hA : 0 < A := div_pos (by linarith) (by linarith)
  set c₀ := α - 2 - A * h α
  set g : ℝ → ℝ := fun y ↦ A * h y + c₀
  have hgc : ConvexOn ℝ (Ici α) g := (hhc.smul hA.le).add_const c₀
  have hgn : ContDiff ℝ n g := (contDiff_const.mul hh).add contDiff_const
  have hgα : g α + 1 < α := by simp only [g, c₀]; linarith
  have hgβ : β + 1 ≤ g β := by
    have : A * (h β - h α) = β - α + 3 := div_mul_cancel₀ _ (by linarith)
    simp only [g, c₀]
    linarith
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  refine ⟨A, hA, c₀, fun x ↦ if α < x then smoothedMax 1 x (g x) else x,
    contDiff_ite_smoothedMax one_pos hgn hgα,
    one_le_deriv_ite_smoothedMax one_pos hgc (hgn.differentiable hn') hgα,
    fun h2 ↦ iteratedDeriv_two_ite_smoothedMax_nonneg one_pos hgc
      (hgn.of_le (WithTop.coe_le_coe.2 h2)) hgα, fun y hy ↦ by simp [not_lt.2 hy],
    fun y hy ↦ ite_smoothedMax_eq_right one_pos hgc hgα.le hαβ hgβ hy⟩

end
