/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The rise of a leaf with at least the Struwe slope

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`): the height that the
leaves of `exists_convexShapeFamily_surround` (`Surround/SurroundFamily.lean`) gain between `δ`
and `5 δ / 4`, from their slope clause.

* `SymplecticGeometry.add_lt_of_one_div_sqrt_log_le_deriv`: for `0 < δ`, a function `f`
  continuous on `[δ, 5 δ / 4]` whose slope is at least `1 / √(log (r / δ))` on
  `(δ, 5 δ / 4)` satisfies `f δ + δ < f (5 δ / 4)`.

Since `log x < x - 1` for `x ≠ 1`, the slope of `f` is more than `√(δ / (r - δ))`, the
derivative of `r ↦ 2 √(δ (r - δ))`, which rises by `δ` from `δ` to `5 δ / 4`. The difference of
the two functions is then strictly increasing. No differentiability hypothesis is needed: the
slope bound makes `deriv f r` nonzero, so `f` is differentiable at `r`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.6.
-/

public section

namespace SymplecticGeometry

open Real Set

/-- A function that is continuous on `[δ, 5 δ / 4]` and whose slope is at least the Struwe slope
`1 / √(log (r / δ))` on `(δ, 5 δ / 4)` rises by more than `δ` between `δ` and `5 δ / 4`. -/
theorem add_lt_of_one_div_sqrt_log_le_deriv {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc δ (5 * δ / 4)))
    (hf' : ∀ r ∈ Ioo δ (5 * δ / 4), 1 / √(log (r / δ)) ≤ deriv f r) :
    f δ + δ < f (5 * δ / 4) := by
  set g : ℝ → ℝ := fun r ↦ f r - 2 * √(δ * (r - δ)) with hg
  have hmono : StrictMonoOn g (Icc δ (5 * δ / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact hf.sub (by fun_prop)
    intro r hr
    rw [interior_Icc] at hr
    have hr₀ : 0 < r - δ := sub_pos.2 hr.1
    have hpos : 0 < δ * (r - δ) := mul_pos hδ hr₀
    -- `log (r / δ) < r / δ - 1 = (r - δ) / δ`, so the Struwe slope exceeds `√(δ / (r - δ))`.
    have hlog : log (r / δ) < (r - δ) / δ := by
      have h := log_lt_sub_one_of_pos (div_pos (hδ.trans hr.1) hδ)
        ((one_lt_div hδ).2 hr.1).ne'
      rwa [div_sub_one hδ.ne'] at h
    have hlog₀ : 0 < log (r / δ) := log_pos ((one_lt_div hδ).2 hr.1)
    have hlt : δ / √(δ * (r - δ)) < 1 / √(log (r / δ)) := by
      rw [div_lt_div_iff₀ (sqrt_pos.2 hpos) (sqrt_pos.2 hlog₀), one_mul]
      have hδl : δ * √(log (r / δ)) = √(δ ^ 2 * log (r / δ)) := by
        rw [sqrt_mul (sq_nonneg δ), sqrt_sq hδ.le]
      rw [hδl]
      refine sqrt_lt_sqrt (by positivity) ?_
      have := (lt_div_iff₀ hδ).1 hlog
      nlinarith
    have hderiv := hf' r hr
    have hfd : DifferentiableAt ℝ f r :=
      differentiableAt_of_deriv_ne_zero ((one_div_pos.2 (sqrt_pos.2 hlog₀)).trans_le hderiv).ne'
    have hs : HasDerivAt (fun r ↦ 2 * √(δ * (r - δ))) (2 * (δ / (2 * √(δ * (r - δ))))) r := by
      have h := ((hasDerivAt_id r).sub_const δ).const_mul δ
      simp only [id, mul_one] at h
      exact (h.sqrt hpos.ne').const_mul 2
    have hgd : HasDerivAt g (deriv f r - 2 * (δ / (2 * √(δ * (r - δ))))) r :=
      hfd.hasDerivAt.sub hs
    rw [hgd.deriv]
    have : 2 * (δ / (2 * √(δ * (r - δ)))) = δ / √(δ * (r - δ)) := by
      field_simp
    linarith
  have h := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hq : √(δ * (5 * δ / 4 - δ)) = δ / 2 := by
    rw [show δ * (5 * δ / 4 - δ) = (δ / 2) * (δ / 2) by ring, sqrt_mul_self (by positivity)]
  simp only [hg, sub_self, mul_zero, sqrt_zero, sub_zero, hq] at h
  linarith

end SymplecticGeometry

end
