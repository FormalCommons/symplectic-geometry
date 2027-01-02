/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Derivatives read through the translated real chart of `ℂ`

Tau Ceti's chart `TauCeti.translateChart c : ℂ → ℝ × ℝ` sends `w` to `(w.re + c, w.im)`. Its
linear part is the real coordinates `Complex.equivRealProdCLM`, of norm one, so the iterated
derivatives of `S ∘ translateChart c` at `w` are bounded by those of `S` at
`translateChart c w`.

## Main results

* `TauCeti.norm_iteratedFDeriv_comp_translateChart_le`: that bound.
* `TauCeti.hasFDerivAt_translateChart`, `TauCeti.fderiv_translateChart`: the derivative of
  `translateChart c` is `Complex.equivRealProdCLM` at every point.

The proof reads `S ∘ translateChart c` as a translate of `S` composed with
`Complex.equivRealProdCLM`, and applies Tau Ceti's
`ContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le` with
`Complex.equivRealProdCLM_norm`.
-/

public section

open Complex

namespace TauCeti

/-- The iterated derivatives of `S ∘ translateChart c` at `w` are bounded by those of `S` at
`translateChart c w`, since the linear part of `translateChart c` has norm one. -/
theorem norm_iteratedFDeriv_comp_translateChart_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : ℝ × ℝ → E) (c : ℝ) (i : ℕ) (w : ℂ) :
    ‖iteratedFDeriv ℝ i (S ∘ translateChart c) w‖ ≤
      ‖iteratedFDeriv ℝ i S (translateChart c w)‖ := by
  have he : S ∘ translateChart c = (fun z ↦ S (z + ((c, 0) : ℝ × ℝ))) ∘ equivRealProdCLM :=
    funext fun w ↦ by simp
  rw [he]
  refine (ContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le _ _ w i).trans ?_
  rw [iteratedFDeriv_comp_add_right]
  have hx : equivRealProdCLM w + ((c, 0) : ℝ × ℝ) = translateChart c w := by simp
  rw [hx]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) equivRealProdCLM_norm.le)

/-- The derivative of the translated chart `w ↦ (w.re + c, w.im)` is, at every point, its linear
part `w ↦ (w.re, w.im)`. -/
theorem hasFDerivAt_translateChart (c : ℝ) (w : ℂ) :
    HasFDerivAt (translateChart c) (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) w := by
  have he : (translateChart c : ℂ → ℝ × ℝ) = fun w ↦ equivRealProdCLM w + ((c, 0) : ℝ × ℝ) :=
    funext fun w ↦ by simp
  rw [he]
  exact equivRealProdCLM.hasFDerivAt.add_const _

/-- The derivative of the translated chart `w ↦ (w.re + c, w.im)` is, at every point, its linear
part `w ↦ (w.re, w.im)`. -/
@[simp]
theorem fderiv_translateChart (c : ℝ) (w : ℂ) :
    fderiv ℝ (translateChart c) w = (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) :=
  (hasFDerivAt_translateChart c w).fderiv

end TauCeti

end
