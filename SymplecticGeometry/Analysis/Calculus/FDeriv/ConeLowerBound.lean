/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# A strict derivative bounded below on a cone separates nearby points

Let `f : E → F` have the strict derivative `f'` at `x₀`, and let `C ⊆ E` be a nonempty set on
which `f'` is bounded below: `c * ‖u‖ ≤ ‖f' u‖` for `u ∈ C`. Then for every `c' < c` there are
`δ > 0` and a neighbourhood `U` of `x₀` such that `c' * ‖x - y‖ ≤ ‖f x - f y‖` for all
`x, y ∈ U` whose difference lies within `δ * ‖x - y‖` of `C`
(`HasStrictFDerivAt.exists_mul_norm_sub_le_norm_sub_of_infDist_le`). In particular, if `c > 0`,
two such points with the same image are equal
(`HasStrictFDerivAt.exists_eq_of_infDist_le_of_apply_eq`).

The set `C` is typically a cone, such as the tangent cone of a subset at `x₀`; nothing of a cone
is used. It must be nonempty, since the distance to the empty set is `0`, so that otherwise the
hypothesis on `x - y` holds for every pair, and the conclusion fails for `f = 0`.

The proof writes `x - y` as `u + (x - y - u)` with `u ∈ C` close to `x - y`, bounds
`‖f' (x - y)‖` below by `c * ‖x - y‖ - (c + ‖f'‖) * ‖x - y - u‖`, and compares `f x - f y` with
`f' (x - y)` by Mathlib's `HasStrictFDerivAt.approximates_deriv_on_nhds`.

## Main results

* `HasStrictFDerivAt.exists_mul_norm_sub_le_norm_sub_of_infDist_le`: the lower bound
  `c' * ‖x - y‖ ≤ ‖f x - f y‖` for nearby `x, y` whose difference is close to `C`.
* `HasStrictFDerivAt.exists_eq_of_infDist_le_of_apply_eq`: such points with `f x = f y` are equal.
-/

public section

open Filter Set Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace HasStrictFDerivAt

variable {f : E → F} {f' : E →L[𝕜] F} {x₀ : E} {C : Set E} {c : ℝ}

/-- Let `f` have the strict derivative `f'` at `x₀`, and let `C` be a nonempty set with
`c * ‖u‖ ≤ ‖f' u‖` for every `u ∈ C`. Then for every `c' < c` there are `δ > 0` and a
neighbourhood `U` of `x₀` such that `c' * ‖x - y‖ ≤ ‖f x - f y‖` for all `x, y ∈ U` with
`Metric.infDist (x - y) C ≤ δ * ‖x - y‖`. -/
theorem exists_mul_norm_sub_le_norm_sub_of_infDist_le (hf : HasStrictFDerivAt f f' x₀)
    (hC : C.Nonempty) (hcC : ∀ u ∈ C, c * ‖u‖ ≤ ‖f' u‖) {c' : ℝ} (hc' : c' < c) :
    ∃ δ > 0, ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ y ∈ U,
      Metric.infDist (x - y) C ≤ δ * ‖x - y‖ → c' * ‖x - y‖ ≤ ‖f x - f y‖ := by
  -- For `c' ≤ 0` the bound is trivial.
  rcases le_or_gt c' 0 with hc'0 | hc'0
  · refine ⟨1, one_pos, univ, univ_mem, fun x _ y _ _ ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hc'0 (norm_nonneg _)).trans (norm_nonneg _)
  have hc : 0 < c := hc'0.trans hc'
  set K := ‖f'‖
  set η := c - c'
  have hη : 0 < η := sub_pos.2 hc'
  have hcK : 0 < c + K := add_pos_of_pos_of_nonneg hc (norm_nonneg _)
  -- `2 * δ * (c + K) = η / 2`, and the remainder of `f` is at most `(η / 2) * ‖x - y‖` on `U`.
  refine ⟨η / (4 * (c + K)), by positivity, ?_⟩
  obtain ⟨U, hU, hfU⟩ := hf.approximates_deriv_on_nhds (c := ⟨η / 2, by positivity⟩)
    (Or.inr (show (0 : ℝ) < η / 2 by positivity))
  refine ⟨U, hU, fun x hx y hy hxy ↦ ?_⟩
  set d := x - y
  rcases eq_or_ne d 0 with hd | hd
  · simp [hd]
  -- A point `u ∈ C` with `‖d - u‖ < 2 * δ * ‖d‖`.
  obtain ⟨u, huC, hdu⟩ := (Metric.infDist_lt_iff hC).1
    (hxy.trans_lt (lt_mul_of_one_lt_left (by positivity) (by norm_num) :
      η / (4 * (c + K)) * ‖d‖ < 2 * (η / (4 * (c + K)) * ‖d‖)))
  rw [dist_eq_norm] at hdu
  have hlin : c * ‖d‖ - η / 2 * ‖d‖ ≤ ‖f' d‖ := by
    have h1 : ‖f' u‖ ≤ ‖f' d‖ + K * ‖d - u‖ := by
      calc ‖f' u‖ = ‖f' d - f' (d - u)‖ := by rw [← map_sub, sub_sub_cancel]
        _ ≤ ‖f' d‖ + ‖f' (d - u)‖ := norm_sub_le _ _
        _ ≤ ‖f' d‖ + K * ‖d - u‖ := by gcongr; exact f'.le_opNorm _
    have h2 : ‖d‖ - ‖d - u‖ ≤ ‖u‖ := by
      have := norm_sub_norm_le d (d - u)
      rwa [sub_sub_cancel] at this
    have h3 : (c + K) * ‖d - u‖ ≤ η / 2 * ‖d‖ := by
      calc (c + K) * ‖d - u‖ ≤ (c + K) * (2 * (η / (4 * (c + K)) * ‖d‖)) := by gcongr
        _ = η / 2 * ‖d‖ := by field_simp; ring
    nlinarith [hcC u huC]
  have hrem : ‖f x - f y - f' d‖ ≤ η / 2 * ‖d‖ := by
    exact hfU x hx y hy
  have : ‖f' d‖ ≤ ‖f x - f y‖ + ‖f x - f y - f' d‖ := by
    simpa using norm_sub_le (f x - f y) (f x - f y - f' d)
  have hcη : c' = c - η := by ring
  rw [hcη]
  linarith

/-- Let `f` have the strict derivative `f'` at `x₀`, and let `C` be a nonempty set with
`c * ‖u‖ ≤ ‖f' u‖` for every `u ∈ C`, where `c > 0`. Then there are `δ > 0` and a neighbourhood
`U` of `x₀` such that `x = y` for all `x, y ∈ U` with `Metric.infDist (x - y) C ≤ δ * ‖x - y‖`
and `f x = f y`. -/
theorem exists_eq_of_infDist_le_of_apply_eq (hf : HasStrictFDerivAt f f' x₀) (hC : C.Nonempty)
    (hcC : ∀ u ∈ C, c * ‖u‖ ≤ ‖f' u‖) (hc : 0 < c) :
    ∃ δ > 0, ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ y ∈ U,
      Metric.infDist (x - y) C ≤ δ * ‖x - y‖ → f x = f y → x = y := by
  obtain ⟨δ, hδ, U, hU, h⟩ :=
    hf.exists_mul_norm_sub_le_norm_sub_of_infDist_le hC hcC (half_lt_self hc)
  refine ⟨δ, hδ, U, hU, fun x hx y hy hxy hfxy ↦ ?_⟩
  have := h x hx y hy hxy
  rw [hfxy, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (nonpos_of_mul_nonpos_right this (half_pos hc)) (norm_nonneg _)))

end HasStrictFDerivAt

end
