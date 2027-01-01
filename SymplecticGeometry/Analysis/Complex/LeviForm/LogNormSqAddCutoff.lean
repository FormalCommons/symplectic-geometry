/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.Complex.LeviForm.Interpolation
import SymplecticGeometry.Analysis.Complex.LeviForm.LogNormSqAdd

/-!
# A cut-off of `log (|z|² + δ²)` in one chart

Let `E` be a complex normed space and `T : E ≃L[ℂ] (ι → ℂ)` a complex linear equivalence, for a
finite type `ι`. Write `|z|² = ‖complexToRealEuclidean ι (T z)‖ ^ 2`, a Hermitian square norm on
`E`. For a smooth function `χ : E → ℝ` with compact support, `0 ≤ χ`, equal to `1` near `0`, a
constant `c ≥ 0` and `δ > 0`, this file studies

`h_δ(z) = χ(z) · c · log (|z|² + δ²)`.

As `δ → 0` these smooth functions decrease to `c χ log |z|²`, a weight with a logarithmic pole at
`0` of the kind used in [Hormander1990], §5.2, and they replace it where only smooth weights are
allowed. The facts proved here are uniform in `δ ∈ (0, 1]`:

* `TauCeti.contDiff_mul_log_norm_sq_complexToRealEuclidean_add_sq`: `h_δ` is `C^n` when `χ` is,
  and `TauCeti.support_mul_log_norm_sq_complexToRealEuclidean_add_sq_subset`: its support lies
  in `tsupport χ`.
* `TauCeti.mul_log_norm_sq_complexToRealEuclidean_add_sq_eventuallyEq`: where `χ = 1`, `h_δ` is
  `c log (|z|² + δ²)`.
* `TauCeti.re_leviForm_const_mul_log_norm_sq_complexToRealEuclidean_add_sq_apply_self_nonneg`:
  for `c ≥ 0`, `c log (|z|² + δ²)` is plurisubharmonic on `E`, by the same fact on `ι → ℂ`
  and the invariance of the Levi form under the complex linear map `T`.
* `TauCeti.exists_neg_mul_sq_norm_le_re_leviForm_mul_log_norm_sq_complexToRealEuclidean_add_sq`:
  one `B ≥ 0` bounds the Levi form of every `h_δ`, `δ ∈ (0, 1]`, from below by `-B ‖v‖²`.
* `TauCeti.monotoneOn_mul_log_norm_sq_complexToRealEuclidean_add_sq`: `h_δ(z)` is monotone in
  `δ > 0`.
* `TauCeti.exists_abs_mul_log_norm_sq_complexToRealEuclidean_add_sq_le`: outside a
  neighbourhood of `0`, `h_δ` is bounded uniformly in `δ ∈ (0, 1]`.

The lower bound on the Levi form comes from the estimate for an interpolation,
`TauCeti.le_re_leviForm_add_mul_sub_apply_self`, with the functions `0` and `c log (|z|² + δ²)`
and the cut-off `χ`: the term `χ L(c log (|z|² + δ²))` is nonnegative, since
`log (|z|² + δ²)` is plurisubharmonic, and the error terms vanish where `χ` is locally constant,
so only the shell where `χ` varies counts, on which the values and differentials of
`log (|z|² + δ²)` are bounded uniformly in `δ`
(`TauCeti.exists_abs_log_norm_sq_complexToRealEuclidean_add_sq_le`).

## References

* [L. Hörmander, *An introduction to complex analysis in several variables*][Hormander1990],
  §5.2.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι]
  (T : E ≃L[ℂ] (ι → ℂ)) {χ : E → ℝ} {c δ : ℝ}

/-- For a complex linear equivalence `T : E ≃L[ℂ] (ι → ℂ)`, every neighbourhood of `0` in `E`
contains a set `{z | |T z| < r}` with `r > 0`, where `|·|` is the norm of
`complexToRealEuclidean ι`. -/
theorem exists_pos_forall_norm_complexToRealEuclidean_lt_mem {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ r > 0, ∀ z, ‖complexToRealEuclidean ι (T z)‖ < r → z ∈ U := by
  set ψ : EuclideanSpace ℝ (ι ⊕ ι) → E := fun x ↦ T.symm ((complexToRealEuclidean ι).symm x)
  have hψ : Continuous ψ := T.symm.continuous.comp (complexToRealEuclidean ι).symm.continuous
  have h0 : ψ 0 = 0 := by simp [ψ]
  have hU' : ψ ⁻¹' U ∈ 𝓝 0 := hψ.continuousAt.preimage_mem_nhds (by rwa [h0])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU'
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  simpa [ψ] using hball (mem_ball_zero_iff.2 hz)

/-- For `δ ≠ 0`, the function `χ(z) · c · log (|T z|² + δ²)` is `C^n` when `χ` is. -/
theorem contDiff_mul_log_norm_sq_complexToRealEuclidean_add_sq {n : WithTop ℕ∞}
    (hχ : ContDiff ℝ n χ) (c : ℝ) (hδ : δ ≠ 0) :
    ContDiff ℝ n fun z ↦
      χ z * c * Real.log (‖complexToRealEuclidean ι (T z)‖ ^ 2 + δ ^ 2) :=
  (hχ.mul contDiff_const).mul
    ((contDiff_log_norm_sq_complexToRealEuclidean_add_sq hδ).comp
      (T.contDiff.restrict_scalars ℝ))

/-- The support of `χ(z) · c · log (|T z|² + δ²)` lies in `tsupport χ`. -/
theorem support_mul_log_norm_sq_complexToRealEuclidean_add_sq_subset (χ : E → ℝ) (c δ : ℝ) :
    Function.support (fun z ↦
      χ z * c * Real.log (‖complexToRealEuclidean ι (T z)‖ ^ 2 + δ ^ 2)) ⊆ tsupport χ :=
  fun _ hz ↦ subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hz))

/-- Where `χ = 1`, the function `χ(z) · c · log (|T z|² + δ²)` is `c log (|T z|² + δ²)`. -/
theorem mul_log_norm_sq_complexToRealEuclidean_add_sq_eventuallyEq {l : Filter E}
    (hχ : χ =ᶠ[l] 1) (c δ : ℝ) :
    (fun z ↦ χ z * c * Real.log (‖complexToRealEuclidean ι (T z)‖ ^ 2 + δ ^ 2)) =ᶠ[l]
      fun z ↦ c * Real.log (‖complexToRealEuclidean ι (T z)‖ ^ 2 + δ ^ 2) :=
  hχ.mono fun z hz ↦ by simp [show χ z = 1 from hz]

/-- **Monotonicity in `δ`.** For `0 ≤ χ z` and `0 ≤ c`, the value
`χ(z) · c · log (|T z|² + δ²)` is monotone in `δ > 0`. -/
theorem monotoneOn_mul_log_norm_sq_complexToRealEuclidean_add_sq {z : E} (hχ : 0 ≤ χ z)
    (hc : 0 ≤ c) :
    MonotoneOn (fun δ : ℝ ↦
      χ z * c * Real.log (‖complexToRealEuclidean ι (T z)‖ ^ 2 + δ ^ 2)) (Ioi 0) :=
  fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left
    ((strictMonoOn_log_norm_sq_complexToRealEuclidean_add_sq (T z)).monotoneOn ha hb hab)
    (mul_nonneg hχ hc)

/-- **Bounds away from `0`, uniform in `δ`.** If `χ` has compact support and `|χ| ≤ 1`, then for
every neighbourhood `U` of `0` there is `C` with `|χ(z) · c · log (|T z|² + δ²)| ≤ C` for every
`δ ∈ (0, 1]` and every `z ∉ U`. -/
theorem exists_abs_mul_log_norm_sq_complexToRealEuclidean_add_sq_le (hχc : HasCompactSupport χ)
    (hχ1 : ∀ z, |χ z| ≤ 1) (c : ℝ) {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ C, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z ∉ U,
      |χ z * c * Real.log (‖complexToRealEuclidean ι (T z)‖ ^ 2 + δ ^ 2)| ≤ C := by
  obtain ⟨r, hr, hrU⟩ := exists_pos_forall_norm_complexToRealEuclidean_lt_mem T hU
  obtain ⟨R, hR⟩ := hχc.isCompact.exists_bound_of_continuousOn
    ((complexToRealEuclidean ι).continuous.comp T.continuous).continuousOn
  obtain ⟨C, hC⟩ := exists_abs_log_norm_sq_complexToRealEuclidean_add_sq_le (ι := ι) hr R
  refine ⟨|c| * |C|, fun δ hδ z hz ↦ ?_⟩
  by_cases hzχ : z ∈ tsupport χ
  · have hlog := (hC δ hδ (T z) (not_lt.1 fun h ↦ hz (hrU z h)) (hR z hzχ)).1
    rw [abs_mul, abs_mul, mul_comm |χ z|, mul_assoc]
    gcongr
    calc |χ z| * |Real.log (‖complexToRealEuclidean ι (T z)‖ ^ 2 + δ ^ 2)|
        ≤ 1 * |C| := mul_le_mul (hχ1 z) (hlog.trans (le_abs_self C)) (abs_nonneg _) zero_le_one
      _ = |C| := one_mul _
  · rw [image_eq_zero_of_notMem_tsupport hzχ]
    simp only [zero_mul, abs_zero]
    positivity

/-- **`c log (|T z|² + δ²)` is plurisubharmonic.** For `0 ≤ c` and `δ ≠ 0`, the Levi form `L`
of `y ↦ c log (|T y|² + δ²)` at any `z` satisfies `0 ≤ Re L(v, v)` for every `v`. -/
theorem re_leviForm_const_mul_log_norm_sq_complexToRealEuclidean_add_sq_apply_self_nonneg
    (hc : 0 ≤ c) (hδ : δ ≠ 0) (z v : E) :
    0 ≤ (leviForm (fun y ↦
      c * Real.log (‖complexToRealEuclidean ι (T y)‖ ^ 2 + δ ^ 2)) z v v).re := by
  have hG : (fun y ↦ c * Real.log (‖complexToRealEuclidean ι (T y)‖ ^ 2 + δ ^ 2)) =
      c • ((fun y ↦ Real.log (‖complexToRealEuclidean ι y‖ ^ 2 + δ ^ 2)) ∘ T) := by
    funext y; simp
  rw [hG, leviForm_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    leviForm_comp_apply (contDiff_log_norm_sq_complexToRealEuclidean_add_sq hδ).contDiffAt
      T.contDiff.contDiffAt, T.fderiv, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_nonneg hc (re_leviForm_log_norm_sq_complexToRealEuclidean_add_sq_apply_self_nonneg
    hδ _ _)

/-- **A lower bound on the Levi form, uniform in `δ`.** Let `χ` be `C²` with compact support,
`0 ≤ χ`, and `χ = 1` near `0`, and let `0 ≤ c`. There is `B ≥ 0` such that for every
`δ ∈ (0, 1]` the Levi form `L` of `z ↦ χ(z) · c · log (|T z|² + δ²)` satisfies
`-B ‖v‖² ≤ Re L(v, v)` at every point and for every `v`. -/
theorem exists_neg_mul_sq_norm_le_re_leviForm_mul_log_norm_sq_complexToRealEuclidean_add_sq
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ z, 0 ≤ χ z)
    (hχ1 : χ =ᶠ[𝓝 0] 1) (hc : 0 ≤ c) :
    ∃ B, 0 ≤ B ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z v : E, -(B * ‖v‖ ^ 2) ≤
      (leviForm (fun y ↦
        χ y * c * Real.log (‖complexToRealEuclidean ι (T y)‖ ^ 2 + δ ^ 2)) z v v).re := by
  obtain ⟨W, hW, hWo, hW0⟩ := mem_nhds_iff.1 hχ1
  obtain ⟨r, hr, hrW⟩ := exists_pos_forall_norm_complexToRealEuclidean_lt_mem T
    (hWo.mem_nhds hW0)
  obtain ⟨R, hR⟩ := hχc.isCompact.exists_bound_of_continuousOn
    ((complexToRealEuclidean ι).continuous.comp T.continuous).continuousOn
  obtain ⟨C, hC⟩ := exists_abs_log_norm_sq_complexToRealEuclidean_add_sq_le (ι := ι) hr R
  have hχ' : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  obtain ⟨D₁, hD₁⟩ := (hχ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hχc.fderiv (𝕜 := ℝ))
  obtain ⟨D₂, hD₂⟩ := (hχ'.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((hχc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hD₁0 : 0 ≤ D₁ := (norm_nonneg _).trans (hD₁ 0)
  have hD₂0 : 0 ≤ D₂ := (norm_nonneg _).trans (hD₂ 0)
  set N := ‖((T : E →L[ℂ] (ι → ℂ)).restrictScalars ℝ : E →L[ℝ] (ι → ℂ))‖
  refine ⟨c * |C| * D₂ + D₁ * (c * (|C| * N)), by positivity, fun δ hδ z v ↦ ?_⟩
  set G : E → ℝ := fun y ↦ c * Real.log (‖complexToRealEuclidean ι (T y)‖ ^ 2 + δ ^ 2)
  have hGd : ContDiff ℝ 2 G := contDiff_const.mul
    ((contDiff_log_norm_sq_complexToRealEuclidean_add_sq hδ.1.ne').comp
      (T.contDiff.restrict_scalars ℝ))
  have key := le_re_leviForm_add_mul_sub_apply_self (f := 0) (g := G) (β := χ) (p := z)
    contDiffAt_const hGd.contDiffAt hχ.contDiffAt v
  have hfun : (0 + χ * (G - 0) : E → ℝ) =
      fun y ↦ χ y * c * Real.log (‖complexToRealEuclidean ι (T y)‖ ^ 2 + δ ^ 2) := by
    funext y; simp [G, mul_assoc]
  have h0 : leviForm (0 : E → ℝ) z = 0 := leviForm_const 0 z
  rw [hfun, h0, sub_zero] at key
  simp only [LinearMap.zero_apply, Complex.zero_re, mul_zero, zero_add, Pi.zero_apply,
    sub_zero] at key
  have hLG : 0 ≤ χ z * (leviForm G z v v).re :=
    mul_nonneg (hχ0 z)
      (re_leviForm_const_mul_log_norm_sq_complexToRealEuclidean_add_sq_apply_self_nonneg T hc
        hδ.1.ne' z v)
  have herr : |G z| * ‖fderiv ℝ (fderiv ℝ χ) z‖ + ‖fderiv ℝ χ z‖ * ‖fderiv ℝ G z‖ ≤
      c * |C| * D₂ + D₁ * (c * (|C| * N)) := by
    by_cases hz : z ∈ W ∨ z ∉ tsupport χ
    · have h12 : fderiv ℝ χ z = 0 ∧ fderiv ℝ (fderiv ℝ χ) z = 0 := by
        rcases hz with hz | hz
        · have hEq : χ =ᶠ[𝓝 z] fun _ ↦ 1 := eventually_of_mem (hWo.mem_nhds hz) hW
          refine ⟨by rw [hEq.fderiv_eq, fderiv_const_apply], ?_⟩
          rw [hEq.fderiv.fderiv_eq]
          simp
        · exact ⟨fderiv_of_notMem_tsupport ℝ hz,
            fderiv_of_notMem_tsupport ℝ fun h ↦ hz (tsupport_fderiv_subset ℝ h)⟩
      obtain ⟨h1, h2⟩ := h12
      have e1 : ‖fderiv ℝ χ z‖ = 0 := by rw [h1, ContinuousLinearMap.opNorm_zero]
      have e2 : ‖fderiv ℝ (fderiv ℝ χ) z‖ = 0 := by rw [h2, ContinuousLinearMap.opNorm_zero]
      rw [e1, e2, mul_zero, zero_mul, add_zero]
      positivity
    · push Not at hz
      obtain ⟨hlog, hdlog⟩ := hC δ hδ (T z) (not_lt.1 fun h ↦ hz.1 (hrW z h)) (hR z hz.2)
      have hlog' := hlog.trans (le_abs_self C)
      have hdlog' := hdlog.trans (le_abs_self C)
      have hGz : |G z| ≤ c * |C| := by
        simp only [G, abs_mul, abs_of_nonneg hc]
        gcongr
      have hDG : ‖fderiv ℝ G z‖ ≤ c * (|C| * N) := by
        have hd := ((contDiff_log_norm_sq_complexToRealEuclidean_add_sq (ι := ι)
          (n := 1) hδ.1.ne').differentiable one_ne_zero (T z)).hasFDerivAt
        have hT : HasFDerivAt (fun y : E ↦ T y)
            ((T : E →L[ℂ] (ι → ℂ)).restrictScalars ℝ) z :=
          ((T : E →L[ℂ] (ι → ℂ)).restrictScalars ℝ).hasFDerivAt
        have hGf : HasFDerivAt G (c • (fderiv ℝ _ (T z)).comp
            ((T : E →L[ℂ] (ι → ℂ)).restrictScalars ℝ)) z := (hd.comp z hT).const_mul c
        rw [hGf.fderiv, norm_smul, Real.norm_of_nonneg hc]
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
      gcongr
      exacts [hD₂ z, hD₁ z]
  have := mul_le_mul_of_nonneg_right herr (sq_nonneg ‖v‖)
  linarith

end TauCeti

end
