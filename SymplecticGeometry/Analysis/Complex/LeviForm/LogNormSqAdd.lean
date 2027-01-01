/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.Complex.LogOneAddNormSq
import SymplecticGeometry.Analysis.Complex.QuadraticLeviForm
import SymplecticGeometry.Analysis.Complex.Euclidean.Space
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2

/-!
# The Levi form of `log (|z|² + δ²)`

For a finite type `ι`, write `s(z) = |z|² = ‖complexToRealEuclidean ι z‖ ^ 2` on `ι → ℂ`, and for
`δ ≠ 0` let `g_δ(z) = log (s(z) + δ²)`. As `δ → 0` these smooth functions increase to `log |z|²`,
a plurisubharmonic weight with a logarithmic pole at `0` of the kind used in [Hormander1990],
§5.2. They replace it where only smooth weights are allowed. This file gives the facts about
`g_δ` that hold uniformly in `δ`:

* `TauCeti.contDiff_log_norm_sq_complexToRealEuclidean_add_sq`: `g_δ` is `C^n` for every `n`.
* `TauCeti.leviForm_log_norm_sq_complexToRealEuclidean_add_sq`: the Levi form of `g_δ` at `z` is
  `(star v ⬝ᵥ w) / (s + δ²) - conj (star z ⬝ᵥ v) (star z ⬝ᵥ w) / (s + δ²)²`, by the Levi form of
  a radial function, `TauCeti.leviForm_comp_norm_sq_complexToRealEuclidean`, applied to
  `t ↦ log (t + δ²)`.
* `TauCeti.re_leviForm_log_norm_sq_complexToRealEuclidean_add_sq_apply_self_nonneg`: `g_δ` is
  plurisubharmonic, by Cauchy–Schwarz (`Matrix.norm_star_dotProduct_sq_le`) and `s ≤ s + δ²`.
* `TauCeti.norm_fderiv_log_norm_sq_complexToRealEuclidean_add_sq_le`: the differential of `g_δ`
  at `z` has norm at most `2 ‖E‖ |z| / (|z|² + δ²)`, with `E = complexToRealEuclidean ι`, hence
  at most `2 ‖E‖ / |z|` for `z ≠ 0`.
* `TauCeti.exists_abs_log_norm_sq_complexToRealEuclidean_add_sq_le`: on a shell
  `r ≤ |z| ≤ R` with `0 < r`, the values of `g_δ` and the norms of its differential are bounded
  uniformly in `δ ∈ (0, 1]`.
* `TauCeti.strictMonoOn_log_norm_sq_complexToRealEuclidean_add_sq`: `g_δ(z)` is strictly
  increasing in `δ > 0`.

The last section gives two facts on a complex inner product space `E` about
`x ↦ log (‖x‖² + c)`, at the points where `‖x‖² + c` is nonzero, respectively positive, so that
they also cover `log ‖x‖²` away from `0`. They build on `TauCeti.leviForm_log_norm_sq_add_apply`,
the Levi form of this function, copied from Tau Ceti in
`SymplecticGeometry.Analysis.Complex.LogOneAddNormSq` together with its nonnegativity
`TauCeti.re_leviForm_log_norm_sq_add_nonneg`. There the norm comes from the inner product, so the
bound on the differential needs no factor like `‖complexToRealEuclidean ι‖` above.

* `TauCeti.re_leviForm_log_norm_sq_add_apply_self`: the real part of the Levi form on the
  diagonal is `‖v‖² / S - ‖⟪x, v⟫‖² / S²`, with `S = ‖x‖² + c`.
* `TauCeti.norm_fderiv_log_norm_sq_add_le`: the differential at `x` has norm at most
  `2 ‖x‖ / (‖x‖² + c)`.

## References

* [L. Hörmander, *An introduction to complex analysis in several variables*][Hormander1990],
  §5.2.
-/

public section

open Set
open scoped ComplexConjugate

namespace TauCeti

variable {ι : Type*} [Fintype ι] {δ : ℝ}

/-- For `δ ≠ 0`, the function `log (|z|² + δ²)` on `ι → ℂ` is `C^n` for every `n`. -/
theorem contDiff_log_norm_sq_complexToRealEuclidean_add_sq {n : WithTop ℕ∞} (hδ : δ ≠ 0) :
    ContDiff ℝ n fun z : ι → ℂ ↦ Real.log (‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2) :=
  (contDiff_norm_sq_complexToRealEuclidean.add contDiff_const).log fun z ↦
    (by positivity)

/-- **The Levi form of `log (|z|² + δ²)`.** For `δ ≠ 0` and `S = |z|² + δ²`, the Levi form of
`y ↦ log (|y|² + δ²)` on `ι → ℂ` at `z` is
`(star v ⬝ᵥ w) / S - conj (star z ⬝ᵥ v) (star z ⬝ᵥ w) / S²`. -/
theorem leviForm_log_norm_sq_complexToRealEuclidean_add_sq (hδ : δ ≠ 0) (z v w : ι → ℂ) :
    leviForm (fun y ↦ Real.log (‖complexToRealEuclidean ι y‖ ^ 2 + δ ^ 2)) z v w =
      (star v ⬝ᵥ w) / ((‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2 : ℝ) : ℂ) -
        conj (star z ⬝ᵥ v) * (star z ⬝ᵥ w) /
          ((‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2 : ℝ) : ℂ) ^ 2 := by
  have hpos : 0 < ‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2 := by positivity
  have hlog : ContDiffAt ℝ 2 (fun t ↦ Real.log (t + δ ^ 2)) (‖complexToRealEuclidean ι z‖ ^ 2) :=
    (Real.contDiffAt_log.2 hpos.ne').comp (f := fun t ↦ t + δ ^ 2) _
      (contDiffAt_id.add contDiffAt_const)
  have h1 : deriv (fun t ↦ Real.log (t + δ ^ 2)) = fun t ↦ (t + δ ^ 2)⁻¹ :=
    funext fun t ↦ by rw [deriv_comp_add_const, Real.deriv_log]
  rw [leviForm_comp_norm_sq_complexToRealEuclidean z hlog, h1, deriv_comp_add_const, deriv_inv]
  simp only [Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow]
  ring

/-- For `δ ≠ 0` and `S = |z|² + δ²`, writing `L` for the Levi form of `y ↦ log (|y|² + δ²)` at
`z`, one has `Re L(v, v) = |v|² / S - ‖star z ⬝ᵥ v‖² / S²`. -/
theorem re_leviForm_log_norm_sq_complexToRealEuclidean_add_sq_apply_self (hδ : δ ≠ 0)
    (z v : ι → ℂ) :
    (leviForm (fun y ↦ Real.log (‖complexToRealEuclidean ι y‖ ^ 2 + δ ^ 2)) z v v).re =
      ‖complexToRealEuclidean ι v‖ ^ 2 / (‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2) -
        ‖star z ⬝ᵥ v‖ ^ 2 / (‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2) ^ 2 := by
  rw [leviForm_log_norm_sq_complexToRealEuclidean_add_sq hδ, Complex.sub_re,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_pow, Complex.div_ofReal_re,
    Complex.div_ofReal_re, Matrix.re_star_dotProduct_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  simp only [norm_sq_complexToRealEuclidean]

/-- **`log (|z|² + δ²)` is plurisubharmonic.** For `δ ≠ 0`, at every point `z` of `ι → ℂ`
the Levi form `L` of `y ↦ log (|y|² + δ²)` satisfies `0 ≤ Re L(v, v)` for every `v`. -/
theorem re_leviForm_log_norm_sq_complexToRealEuclidean_add_sq_apply_self_nonneg (hδ : δ ≠ 0)
    (z v : ι → ℂ) :
    0 ≤ (leviForm (fun y ↦ Real.log (‖complexToRealEuclidean ι y‖ ^ 2 + δ ^ 2)) z v v).re := by
  rw [re_leviForm_log_norm_sq_complexToRealEuclidean_add_sq_apply_self hδ]
  have hS : 0 < ‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2 := by positivity
  have hCS : ‖star z ⬝ᵥ v‖ ^ 2 ≤
      ‖complexToRealEuclidean ι z‖ ^ 2 * ‖complexToRealEuclidean ι v‖ ^ 2 := by
    simpa only [norm_sq_complexToRealEuclidean] using Matrix.norm_star_dotProduct_sq_le z v
  have h1 : ‖star z ⬝ᵥ v‖ ^ 2 ≤
      (‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2) * ‖complexToRealEuclidean ι v‖ ^ 2 :=
    hCS.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg δ]) (sq_nonneg _))
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hS]
  nlinarith [mul_le_mul_of_nonneg_right h1 hS.le]

/-- The differential of `log (|z|² + δ²)` at `z`: for `δ ≠ 0` it is `2 ⟪E z, E v⟫ / (|z|² + δ²)`
on `v`, where `E = complexToRealEuclidean ι`. -/
theorem hasFDerivAt_log_norm_sq_complexToRealEuclidean_add_sq (hδ : δ ≠ 0) (z : ι → ℂ) :
    HasFDerivAt (fun y ↦ Real.log (‖complexToRealEuclidean ι y‖ ^ 2 + δ ^ 2))
      ((‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2)⁻¹ •
        (2 • (innerSL ℝ (complexToRealEuclidean ι z)).comp
          (complexToRealEuclidean ι : (ι → ℂ) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι)))) z :=
  (((complexToRealEuclidean ι).hasFDerivAt (x := z)).norm_sq.add_const (δ ^ 2)).log
    (by positivity)

/-- **A bound on the differential of `log (|z|² + δ²)`.** For `δ ≠ 0`, with
`E = complexToRealEuclidean ι`, the differential of `y ↦ log (|y|² + δ²)` at `z` has norm at most
`2 ‖E‖ |z| / (|z|² + δ²)`. The norm on `ι → ℂ` is the sup norm, whence the factor `‖E‖`. -/
theorem norm_fderiv_log_norm_sq_complexToRealEuclidean_add_sq_le (hδ : δ ≠ 0) (z : ι → ℂ) :
    ‖fderiv ℝ (fun y ↦ Real.log (‖complexToRealEuclidean ι y‖ ^ 2 + δ ^ 2)) z‖ ≤
      2 * ‖(complexToRealEuclidean ι : (ι → ℂ) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι))‖ *
        ‖complexToRealEuclidean ι z‖ / (‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2) := by
  have hS : 0 < ‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2 := by positivity
  rw [(hasFDerivAt_log_norm_sq_complexToRealEuclidean_add_sq hδ z).fderiv, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hS.le), inv_mul_le_iff₀ hS, mul_div_cancel₀ _ hS.ne']
  refine norm_nsmul_le.trans ?_
  rw [Nat.cast_ofNat, mul_assoc]
  gcongr
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm, mul_comm]

/-- **Bounds on a shell, uniform in `δ`.** For `0 < r` and `R`, there is `C` such that for every
`δ ∈ (0, 1]` and every `z : ι → ℂ` with `r ≤ |z| ≤ R`, both `|log (|z|² + δ²)|` and the norm of
the differential of `y ↦ log (|y|² + δ²)` at `z` are at most `C`. -/
theorem exists_abs_log_norm_sq_complexToRealEuclidean_add_sq_le {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ C, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z : ι → ℂ,
      r ≤ ‖complexToRealEuclidean ι z‖ → ‖complexToRealEuclidean ι z‖ ≤ R →
        |Real.log (‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2)| ≤ C ∧
          ‖fderiv ℝ (fun y ↦ Real.log (‖complexToRealEuclidean ι y‖ ^ 2 + δ ^ 2)) z‖ ≤ C := by
  set N := ‖(complexToRealEuclidean ι : (ι → ℂ) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι))‖
  refine ⟨max (max |Real.log (r ^ 2)| |Real.log (R ^ 2 + 1)|) (2 * N / r),
    fun δ ⟨hδ₀, hδ₁⟩ z hrz hzR ↦ ⟨?_, ?_⟩⟩
  · have hr2 : r ^ 2 ≤ ‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2 := by
      nlinarith [sq_nonneg δ]
    have hR2 : ‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2 ≤ R ^ 2 + 1 := by
      nlinarith [norm_nonneg (complexToRealEuclidean ι z)]
    refine le_max_of_le_left (abs_le_max_abs_abs ?_ ?_)
    · exact Real.log_le_log (by positivity) hr2
    · exact Real.log_le_log (by positivity) hR2
  · refine le_max_of_le_right ((norm_fderiv_log_norm_sq_complexToRealEuclidean_add_sq_le
      hδ₀.ne' z).trans ?_)
    have hz : 0 < ‖complexToRealEuclidean ι z‖ := hr.trans_le hrz
    rw [div_le_div_iff₀ (by positivity) hr]
    have : 0 ≤ 2 * N := by positivity
    calc 2 * N * ‖complexToRealEuclidean ι z‖ * r
        ≤ 2 * N * ‖complexToRealEuclidean ι z‖ * ‖complexToRealEuclidean ι z‖ := by gcongr
      _ ≤ 2 * N * (‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2) := by
        rw [mul_assoc, ← pow_two]; gcongr; linarith [sq_nonneg δ]

/-- **Monotonicity in `δ`.** For every `z : ι → ℂ`, the value `log (|z|² + δ²)` is strictly
increasing in `δ > 0`. -/
theorem strictMonoOn_log_norm_sq_complexToRealEuclidean_add_sq (z : ι → ℂ) :
    StrictMonoOn (fun δ : ℝ ↦ Real.log (‖complexToRealEuclidean ι z‖ ^ 2 + δ ^ 2)) (Ioi 0) :=
  fun a ha b _ hab ↦ by
    have ha : 0 < a := ha
    exact Real.log_lt_log (by positivity) (by gcongr)

section InnerProductSpace

/-! ### `log (‖x‖² + c)` on a complex inner product space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {c : ℝ}

/-- For `S = ‖x‖² + c ≠ 0`, writing `L` for the Levi form of `z ↦ log (‖z‖² + c)` at `x` on a
complex inner product space, one has `Re L(v, v) = ‖v‖² / S - ‖⟪x, v⟫‖² / S²`. -/
theorem re_leviForm_log_norm_sq_add_apply_self {x : E} (hx : ‖x‖ ^ 2 + c ≠ 0) (v : E) :
    (leviForm (fun z ↦ Real.log (‖z‖ ^ 2 + c)) x v v).re =
      ‖v‖ ^ 2 / (‖x‖ ^ 2 + c) - ‖inner ℂ x v‖ ^ 2 / (‖x‖ ^ 2 + c) ^ 2 := by
  rw [leviForm_log_norm_sq_add_apply hx, Complex.sub_re, ← inner_conj_symm x v,
    Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_pow,
    Complex.div_ofReal_re, Complex.div_ofReal_re,
    inner_self_eq_norm_sq_to_K, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.norm_conj]
  norm_cast

/-- **A bound on the differential of `log (‖x‖² + c)`.** At a point `x` with `0 < ‖x‖² + c`, the
differential of `z ↦ log (‖z‖² + c)`, on a complex inner product space, has norm at most
`2 ‖x‖ / (‖x‖² + c)`. -/
theorem norm_fderiv_log_norm_sq_add_le {x : E} (hx : 0 < ‖x‖ ^ 2 + c) :
    ‖fderiv ℝ (fun z ↦ Real.log (‖z‖ ^ 2 + c)) x‖ ≤ 2 * ‖x‖ / (‖x‖ ^ 2 + c) := by
  -- The derivative of `‖·‖²` is stated for the underlying real inner product space.
  let := InnerProductSpace.complexToReal (G := E)
  rw [(((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const c).log hx.ne').fderiv, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hx.le), inv_mul_le_iff₀ hx, mul_div_cancel₀ _ hx.ne']
  refine norm_nsmul_le.trans ?_
  rw [innerSL_apply_norm, Nat.cast_ofNat]

end InnerProductSpace

end TauCeti

end
