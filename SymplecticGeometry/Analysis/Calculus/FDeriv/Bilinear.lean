/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Polynomial

/-!
# Derivatives of quadratic maps

For a symmetric continuous bilinear form `B` on a real normed space and a point `p`, the function
`x ↦ B (x - p) (x - p) / 2` has derivative `B (y - p)` at every `y`. It is the quadratic model of
a function with critical point `p` and second derivative `B` there. The statement follows from
Tau Ceti's `ContinuousLinearMap.hasFDerivAt_apply_self`, the derivative of `z ↦ B z z`, by the
chain rule and the symmetry of `B`.

A function whose second derivative is constant has vanishing iterated derivatives of every order
above two. The proof goes through the norm identity `norm_iteratedFDeriv_fderiv`, as the private
`iteratedFDeriv_three_halfSq` of Tau Ceti's
`TauCeti/Analysis/PDE/Regularity/Hessian/Schauder/FlatBoundary/Corrector.lean` does, here for
every order above two rather than order three only.

For a continuous bilinear map `B` over any nontrivially normed field, the iterated derivatives of
`z ↦ B z z` of order three and more vanish. This is the bilinear case of Tau Ceti's
`ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal_eq_zero`, through the currying
equivalence `TauCeti.continuousMultilinearCurryFin2`.

## Main results

* `ContinuousLinearMap.hasFDerivAt_apply_sub_apply_sub_div_two`, and its `fderiv` form
  `ContinuousLinearMap.fderiv_apply_sub_apply_sub_div_two`.
* `iteratedFDeriv_eq_zero_of_fderiv_fderiv_eq_const`: if `fderiv 𝕜 (fderiv 𝕜 f)` is constant,
  then `iteratedFDeriv 𝕜 n f = 0` for `2 < n`.
* `ContinuousLinearMap.iteratedFDeriv_apply_self_of_two_lt`: for `2 < n`, the `n`-th iterated
  derivative of `z ↦ B z z` vanishes; the bilinear case of
  `ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal_eq_zero`.
-/

public section

section IteratedFDeriv

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- If the second derivative of `f` is everywhere equal to `L`, then every iterated derivative
of `f` of order `n > 2` vanishes. -/
theorem iteratedFDeriv_eq_zero_of_fderiv_fderiv_eq_const {f : E → G} {L : E →L[𝕜] E →L[𝕜] G}
    (h : ∀ x, fderiv 𝕜 (fderiv 𝕜 f) x = L) {n : ℕ} (hn : 2 < n) :
    iteratedFDeriv 𝕜 n f = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  funext x
  rw [Pi.zero_apply, ← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
    funext h, iteratedFDeriv_const_of_ne m.succ_ne_zero, Pi.zero_apply, norm_zero]

/-- For a continuous bilinear map `B`, every iterated derivative of `z ↦ B z z` of order `n > 2`
vanishes. This is the bilinear case of
`ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal_eq_zero`. -/
theorem ContinuousLinearMap.iteratedFDeriv_apply_self_of_two_lt (B : E →L[𝕜] E →L[𝕜] G)
    {n : ℕ} (hn : 2 < n) : iteratedFDeriv 𝕜 n (fun z ↦ B z z) = 0 := by
  simpa using
    ((TauCeti.continuousMultilinearCurryFin2 𝕜 E G).symm B).iteratedFDeriv_comp_diagonal_eq_zero hn

end IteratedFDeriv

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : F →L[ℝ] F →L[ℝ] ℝ}

/-- For a symmetric continuous bilinear form `B`, the function `x ↦ B (x - p) (x - p) / 2` has
derivative `B (y - p)` at every `y`. -/
theorem hasFDerivAt_apply_sub_apply_sub_div_two (hB : ∀ u v, B u v = B v u) (p y : F) :
    HasFDerivAt (fun x ↦ B (x - p) (x - p) / 2) (B (y - p)) y := by
  have h := ((B.hasFDerivAt_apply_self (y - p)).comp y
    (hasFDerivAt_sub_const (𝕜 := ℝ) p)).const_smul (2⁻¹ : ℝ)
  convert h using 1
  · ext x
    simp [div_eq_inv_mul]
  · ext v
    simp only [smul_apply, comp_apply, add_apply, flip_apply, hB v, id_apply, smul_eq_mul,
      ← two_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel_left₀]

/-- For a symmetric continuous bilinear form `B`, the differential of
`x ↦ B (x - p) (x - p) / 2` at `y` is `B (y - p)`. -/
theorem fderiv_apply_sub_apply_sub_div_two (hB : ∀ u v, B u v = B v u) (p y : F) :
    fderiv ℝ (fun x ↦ B (x - p) (x - p) / 2) y = B (y - p) :=
  (hasFDerivAt_apply_sub_apply_sub_div_two hB p y).fderiv

end ContinuousLinearMap

end
