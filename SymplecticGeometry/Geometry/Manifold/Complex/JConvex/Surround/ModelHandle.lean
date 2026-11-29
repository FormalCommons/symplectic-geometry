/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.AssembledSigns
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.AssembledStandard
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.ConvexLeaves
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Data
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataNearAxis
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataSigns
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataTop
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Switch
import SymplecticGeometry.Geometry.Manifold.Riemannian.Surface.LogCutoff.SecondDeriv
import TauCeti.Geometry.Manifold.Riemannian.Surface.LogCutoff.Profile

/-!
# The `i`-convex model handle

This file is for the model handle of Cieliebak and Eliashberg's Theorem 4.2 for the standard
complex structure on `ℂᵏ × ℂᵐ`, in the shape coordinates `s = |x|²` and `t = |y|² + |w|²` of
`Surround/Shape.lean`. So far it holds the separable interpolation below and its strictly
plurisubharmonic consequence, and the leaves of the handle near the cylinder.

## The separable interpolation

In the proof of Theorem 4.2 the book joins the functions `64 t - s` and `a t - s` by its
Proposition 3.26. Both are of the form `g t - s`, and by
`SymplecticGeometry.isStrictlyPlurisubharmonicAt_shape` such a function is strictly
plurisubharmonic wherever `g' + 2 min(g'', 0) t > 1`. So the interpolation reduces to one real
variable, and Proposition 3.26 is not used.

* `SymplecticGeometry.eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici`: for slopes
  `1 < b` and `1 < a` and `0 < L`, for every small enough `t₀ > 0` there is a smooth `g` equal to
  `b t` on `(-∞, t₀]` and to `a t` on `[L, ∞)` with `1 < g' t + 2 min(g'' t, 0) t` for all
  `t ≥ 0`. It is `g t = t (b + (a - b) ψ t)`, with `ψ` Tau Ceti's logarithmic cutoff
  `TauCeti.logCutoffProfile t₀ L`, which is `0` up to `t₀` and `1` from `L` on. Then
  `g' = b + (a - b) (ψ + t ψ')` and `t g'' = (a - b) (2 t ψ' + t² ψ'')`. By
  `TauCeti.mul_deriv_logCutoffProfile_le` and
  `TauCeti.exists_abs_sq_mul_deriv_deriv_logCutoffProfile_le`, both `t ψ'` and `t² ψ''` are
  `O(1 / Λ)` for `Λ = log (L / t₀)`, which is large once `t₀` is small, while `b + (a - b) ψ`
  lies between `a` and `b`. This `g` need not be concave.
* `SymplecticGeometry.eventually_exists_contDiff_isStrictlyPlurisubharmonicAt_sub_shape_fst`:
  this `g`, for `b = 64` and `L = γ²`, with the strict plurisubharmonicity of `g (t q) - s q`
  that `SymplecticGeometry.isStrictlyPlurisubharmonicAt_sub_shape_fst` of `Surround/Shape.lean`
  then gives: the form in which the proof of Theorem 4.2 joins `64 t - s` to `a t - s` on
  `{γ² ≤ t}`.

## The leaves near the cylinder

* `SymplecticGeometry.exists_shapeFoliation_cylinder`: for `γ > 0` and every small `δ > 0`, a
  family of leaves `r = ρ u R`, labelled by `u ∈ [-64 δ², u₂]` with `1 < u₂ < 1 + γ`, that are
  smooth in `(u, R)`, convex shapes over `R`, with `0 ≤ ∂ρ/∂R` and `∂ρ/∂u < 0`, graphs
  `t = T u s` near the axis, standard (`ρ u R = √(R² - u) / 8`) near the bottom and where
  `r ≥ γ`, constant in `R` on `[0, 1]` near the top, and with `ρ 1 0 < δ`.

  The book has no counterpart of this step: it is where the library leaves the book's corner of
  Theorem 4.2. The proof only puts together the steps of `Surround/CylinderLeaves/`. It takes the
  data of `eventually_exists_cylinderLeafData` and the leaf
  `ρ u R = smoothedMin w (ρ̂ u R) (q u R)` of those files, whose clauses are proved there for the
  labels in `[-64 δ², u₂)`: smoothness (`contDiffOn_smoothedMin_ite_cylinderCurve`), convexity
  (`isConvexShapeOverRAt_smoothedMin_ite_cylinderCurve_of_cylinderLeafData`), the signs of the
  derivatives (`CylinderLeaves/AssembledSigns.lean`), the standard leaves
  (`CylinderLeaves/AssembledStandard.lean`), the leaves near the axis
  (`exists_leavesNearAxis_of_cylinderLeafData`) and the top leaves (`CylinderLeaves/DataTop.lean`).
  The top label of the theorem is the data's `u₄`, below the data's `u₂`, so that the closed
  interval of labels lies in that half-open one.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Real Set Filter Topology TauCeti
open scoped ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}

/-- The first derivative of `t ↦ t (b + c f t)`. -/
private theorem deriv_mul_const_add_const_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (b c : ℝ) :
    deriv (fun t ↦ t * (b + c * f t)) = fun t ↦ b + c * f t + c * (t * deriv f t) := by
  funext t
  refine ((hasDerivAt_id' t).mul (((hf t).hasDerivAt.const_mul c).const_add b)).deriv.trans ?_
  ring

/-- The second derivative of `t ↦ t (b + c f t)`. -/
private theorem iteratedDeriv_two_mul_const_add_const_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (b c t : ℝ) :
    iteratedDeriv 2 (fun t ↦ t * (b + c * f t)) t =
      2 * c * deriv f t + c * (t * deriv (deriv f) t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_mul_const_add_const_mul hf]
  refine ((((hf t).hasDerivAt.const_mul c).const_add b).add
    (((hasDerivAt_id' t).mul (hf' t).hasDerivAt).const_mul c)).deriv.trans ?_
  ring

/-- The closing estimate: if the main term `m` is at least `μ`, and `P = t ψ'` and
`Q = t² ψ''` are bounded by `c₀ / Λ` and `c₁ / Λ` with `Λ` large, then the error terms
`c P + 2 min (c (2 P + Q)) 0` do not bring `m` down to `1`. -/
private theorem one_lt_add_add_two_mul_min {μ m c P Q c₀ c₁ Λ : ℝ} (hΛ : 0 < Λ) (hm : μ ≤ m)
    (hP₀ : 0 ≤ P) (hP : P ≤ c₀ / Λ) (hQ : |Q| ≤ c₁ / Λ)
    (hΛc : |c| * (5 * c₀ + 2 * c₁) < (μ - 1) * Λ) :
    1 < m + c * P + 2 * min (c * (2 * P + Q)) 0 := by
  have hcP : |c * P| ≤ |c| * (c₀ / Λ) := by
    rw [abs_mul, abs_of_nonneg hP₀]
    gcongr
  have hce : |c * (2 * P + Q)| ≤ |c| * ((2 * c₀ + c₁) / Λ) := by
    rw [abs_mul]
    gcongr
    calc |2 * P + Q| ≤ |2 * P| + |Q| := abs_add_le _ _
      _ ≤ 2 * (c₀ / Λ) + c₁ / Λ := by
        rw [abs_mul, abs_two, abs_of_nonneg hP₀]
        linarith
      _ = (2 * c₀ + c₁) / Λ := by ring
  have hmin : -|c * (2 * P + Q)| ≤ min (c * (2 * P + Q)) 0 :=
    le_min (neg_abs_le _) (neg_nonpos.2 (abs_nonneg _))
  have hsmall : |c| * (c₀ / Λ) + 2 * (|c| * ((2 * c₀ + c₁) / Λ)) < μ - 1 := by
    have : |c| * (c₀ / Λ) + 2 * (|c| * ((2 * c₀ + c₁) / Λ)) = |c| * (5 * c₀ + 2 * c₁) / Λ := by
      field_simp
      ring
    rw [this, div_lt_iff₀ hΛ]
    exact hΛc
  linarith [neg_abs_le (c * P)]

/-- **The separable interpolation between two slopes.** For slopes `1 < b` and `1 < a` and
`0 < L`, for every small enough `t₀ > 0` there is a smooth `g : ℝ → ℝ` that is `b t` on
`(-∞, t₀]`, is `a t` on `[L, ∞)`, and satisfies `1 < g' t + 2 min(g'' t, 0) t` for every
`t ≥ 0`. -/
theorem eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici {a b L : ℝ} (ha : 1 < a)
    (hb : 1 < b) (hL : 0 < L) :
    ∀ᶠ t₀ in 𝓝[>] 0, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn g (fun t ↦ b * t) (Iic t₀) ∧
      EqOn g (fun t ↦ a * t) (Ici L) ∧
      ∀ t, 0 ≤ t → 1 < deriv g t + 2 * min (iteratedDeriv 2 g t) 0 * t := by
  obtain ⟨c₁, hc₁⟩ := exists_abs_sq_mul_deriv_deriv_logCutoffProfile_le
  set c := a - b
  set μ := min a b
  have hμ : 0 < μ - 1 := sub_pos.2 (lt_min ha hb)
  -- Take `t₀ < L / 4` with `Λ = log (L / t₀)` larger than `Λ₀`.
  set Λ₀ := |c| * (5 * logCutoffConst + 2 * c₁) / (μ - 1)
  filter_upwards [Ioo_mem_nhdsGT (exp_pos (log L - Λ₀)), Ioo_mem_nhdsGT (by positivity : 0 < L / 4)]
    with t₀ ht₀ ht₀'
  have ht₀₀ : 0 < t₀ := ht₀.1
  have h4 : 4 * t₀ ≤ L := by linarith [ht₀'.2]
  have h2 : 2 * t₀ ≤ L := by linarith
  set ψ := logCutoffProfile t₀ L
  set Λ := log (L / t₀)
  have hΛ₀ : 0 < Λ := log_pos ((one_lt_div ht₀₀).2 (by linarith))
  have hΛc : |c| * (5 * logCutoffConst + 2 * c₁) < (μ - 1) * Λ := by
    have := (log_lt_iff_lt_exp ht₀₀).2 ht₀.2
    rw [← div_lt_iff₀' hμ, show Λ = log L - log t₀ from log_div hL.ne' ht₀₀.ne']
    linarith
  have hψ : ContDiff ℝ ∞ ψ := contDiff_logCutoffProfile hL.ne'
  have hψ₁ : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hψ₂ : Differentiable ℝ (deriv ψ) := by
    simpa using hψ.differentiable_iteratedDeriv 1 (by simp)
  -- The function is `g t = t (b + c ψ t)`.
  refine ⟨fun t ↦ t * (b + c * ψ t), contDiff_id.mul (contDiff_const.add (contDiff_const.mul hψ)),
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp [ψ, logCutoffProfile_eq_zero_of_le h2 (mem_Iic.1 ht), mul_comm]
  · simp only [ψ, logCutoffProfile_eq_one_of_ge ht₀₀ h2 (mem_Ici.1 ht), c]
    ring
  rw [deriv_mul_const_add_const_mul hψ₁, iteratedDeriv_two_mul_const_add_const_mul hψ₁ hψ₂,
    mul_assoc, min_mul_of_nonneg _ _ ht, zero_mul]
  -- The main term `b + c ψ` lies between `a` and `b`.
  have hmain : μ ≤ b + c * ψ t := by
    have := logCutoffProfile_nonneg ht₀₀ h2 t
    have := logCutoffProfile_le_one ht₀₀ h2 t
    have h₁ : μ ≤ a := min_le_left a b
    have h₂ : μ ≤ b := min_le_right a b
    simp only [c]
    nlinarith
  -- `t ψ'` and `t² ψ''` are `O(1 / Λ)`.
  have H := one_lt_add_add_two_mul_min hΛ₀ hmain
    (mul_nonneg ht (deriv_logCutoffProfile_nonneg ht₀₀ h2 t))
    (mul_deriv_logCutoffProfile_le ht₀₀ h4 t) (hc₁ ht₀₀ h4 t) hΛc
  convert H using 4
  ring

/-- For `1 < a` and `0 < γ`, for every small enough `t₀ > 0` there is a smooth `g` that is
`64 t` on `(-∞, t₀]` and `a t` on `[γ², ∞)`, with `1 < g' t + 2 min(g'' t, 0) t` for `t ≥ 0`,
such that `q ↦ g (t q) - s q` is strictly plurisubharmonic at every point of `ℂᵏ × ℂᵐ`. It
joins `64 t - s` to the model handle function `a t - s`. -/
theorem eventually_exists_contDiff_isStrictlyPlurisubharmonicAt_sub_shape_fst {a γ : ℝ}
    (ha : 1 < a) (hγ : 0 < γ) :
    ∀ᶠ t₀ in 𝓝[>] 0, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn g (fun t ↦ 64 * t) (Iic t₀) ∧
      EqOn g (fun t ↦ a * t) (Ici (γ ^ 2)) ∧
      (∀ t, 0 ≤ t → 1 < deriv g t + 2 * min (iteratedDeriv 2 g t) 0 * t) ∧
      ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        IsStrictlyPlurisubharmonicAt (fun q ↦ g (shape q).2 - (shape q).1) p := by
  filter_upwards [eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici ha
    (by norm_num : (1 : ℝ) < 64)
    (pow_pos hγ 2)] with t₀ ⟨g, hg, h₁, h₂, h⟩
  exact ⟨g, hg, h₁, h₂, h, fun p ↦ isStrictlyPlurisubharmonicAt_sub_shape_fst
    (hg.contDiffAt.of_le (by norm_num)) (h _ (shape_snd_nonneg p))⟩

/-- **The leaves of the model handle near the cylinder.** For `γ > 0` and every small `δ > 0`,
write `u₀ = -64 δ²`. There are a top label `u₂ ∈ (1, 1 + γ)`, a width `ε > 0` of the standard
leaves at the bottom, a radius `σ > 0` near the axis and functions `ρ` and `T` such that:

* the leaves `r = ρ u R`, for `u ∈ [u₀, u₂]` and `R > 0`, are jointly smooth in `(u, R)`, convex
  shapes over `R`, with `0 ≤ ∂ρ/∂R` and `∂ρ/∂u < 0`;
* near the axis, `ρ u R ^ 2 = T u (R ^ 2)` for `0 ≤ R` with `R ^ 2 < σ`, where `T` is jointly
  smooth in `(u, s)` for `|s| < σ`, and for `s ∈ [0, σ)` the leaf `t = T u s` is positive, with
  `0 ≤ ∂T/∂s`, `∂T/∂s + 2 s max (∂²T/∂s², 0) < 1` and `∂T/∂u < 0`;
* the leaves `u ∈ [u₀, u₀ + ε]` are the standard leaves `ρ u R = √(R ^ 2 - u) / 8`, and so is
  every leaf at the heights `R ≥ 0` where `γ ≤ ρ u R` or `64 γ ^ 2 + u ≤ R ^ 2`;
* for some `u₁ < 1`, the leaves `u ∈ [u₁, u₂]` are constant in `R` on `[0, 1]`;
* `ρ 1 0 < δ`. -/
theorem exists_shapeFoliation_cylinder {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ δ in 𝓝[>] 0, ∃ u₂ > 1, u₂ < 1 + γ ∧ ∃ ε > 0, ∃ σ > 0,
      ∃ ρ T : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry ρ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi 0) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R →
        IsConvexShapeOverRAt (ρ u) R ∧ deriv (fun u' ↦ ρ u' R) u < 0 ∧
          0 ≤ deriv (ρ u) R) ∧
      ContDiffOn ℝ ∞ (Function.uncurry T) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioo (-σ) σ) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → R ^ 2 < σ →
        ρ u R ^ 2 = T u (R ^ 2)) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ s ∈ Ico 0 σ, 0 < T u s ∧
        0 ≤ deriv (T u) s ∧
        deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 ∧
        deriv (fun u' ↦ T u' s) u < 0) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
        ρ u R = √(R ^ 2 - u) / 8) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
        (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8) ∧
      (∃ u₁ < 1, ∀ u ∈ Icc u₁ u₂, ∀ R ∈ Icc 0 1, ρ u R = ρ u 0) ∧
      ρ 1 0 < δ := by
  filter_upwards [eventually_exists_cylinderLeafData hγ, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show 0 < γ / 104 by positivity)] with δ hdata hδ hδγ
  replace hδ : 0 < δ := hδ
  have hγδ : 104 * δ < γ := by linarith [hδγ.2]
  obtain ⟨χ, -, hχ₂, hχ₃, -, hχ₅, hχ₆, -, -, hχ₉, -, hχ₁₁, -,
    r₀, hr₀, hr₀δ, -, ℓ₃, -, -, -, u₃, u₃', v, hu₃₀, hu₃₃', -, hu₃'v, hv, hvstd,
    uB, huB, -, -, u₁, hu₁, ε, -, hεm, u₄, u₂, hu₄, hu₄₂, hu₂γ, hu₂δ,
    ψ, hψ₁, hψ₂, hψ₃, hψ₄, hψ₅, hψ₆, hkeep, -, -, hψ₁₀, hht₁, hht₂,
    M₀, -, hM₁, hM₂, hM₃, -, R_q, C_L, R_T, hR_q, hC_L, hR_T,
    η, w, w_Q, w_R, u_V, u_T, Q, P, S, R₀, c, V, a, hη, hw, hw_Q, hw_R, hu, hQ, hP, hS,
    hR₀, hc, hV⟩ := hdata
  obtain ⟨hQs, hQ0, hdQ, hdQ₀, hdQ₁, hdQ₂, hddQ, hQq, hQ₃, hQ₀⟩ := hQ
  obtain ⟨hPs, hP0, hPm, hP₀, hdP, -, hdPa, ha₀, haδ, hPa', hPa, hddP, hC_L'⟩ := hP
  obtain ⟨hSs, hS0, -, -, hdS, hdSI, hSm, hS₀⟩ := hS
  obtain ⟨hR₀s, hR₀m, hR₀V, hR₀T, hR₀I, hR₀eq⟩ := hR₀
  obtain ⟨hcs, hc', hc3, hcη, hcδ, hcw⟩ := hc
  obtain ⟨hVs, -, hVI, hVη, hV0, hV'⟩ := hV
  obtain ⟨hη₀, hη₃₂, hηu₃⟩ := hη
  obtain ⟨hw₀, hwδ, hwu₃'⟩ := hw
  obtain ⟨hw_Q₀, hw_Qw, hw_Qδ⟩ := hw_Q
  obtain ⟨hw_R₀, hw_Rδ⟩ := hw_R
  obtain ⟨hu_V, hu_VT, hu_T⟩ := hu
  -- The near-axis leaves.
  obtain ⟨σ, hσ, -, -, T, hTs, hρT, hT⟩ := exists_leavesNearAxis_of_cylinderLeafData (ψ := ψ)
    (u₃' := u₃') (C_L := C_L) hr₀δ hR_q hη₀ hη₃₂ hw₀ hwδ hw_Q₀ hw_R₀ hQ0 hP0 ha₀ hS0 hR₀I hcs
    hc' hcη hcδ hcw hu₄₂.le
  -- The radii of the bend and of the slope step are smooth.
  obtain ⟨hRp, hRs⟩ := contDiff_ite_bendRadius (C_L := C_L) (δ := δ) hψ₁ hψ₂ hu₄.le hu₄₂ hR₀s
    hR₀eq (m := -64 * δ ^ 2 + η / 2) ⟨by linarith, by linarith⟩
  have hu₁η : -64 * δ ^ 2 + η ≤ u₁ := by linarith [huB.1, hu₁.1]
  have hu₁V : u_V ≤ u₁ := by linarith [huB.1, hu₁.1]
  -- Past `u₁`, both `if`s of the leaf take their second branch.
  have htop : ∀ u, u₁ ≤ u → ∀ R,
      smoothedMin w
        (if u ≤ -64 * δ ^ 2 + η then √(R ^ 2 - u) / 8
          else max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
        (cylinderCurve w_Q c V Q (fun u R ↦
          P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
            else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
          S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
            else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u R) =
      smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
        (cylinderCurve w_Q c V Q (fun u R ↦
          P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
          S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
            6 * δ / 5))) u R) := fun u hu R ↦ by
    have h₁ : ¬u ≤ -64 * δ ^ 2 + η := by linarith [huB.1, hu₁.1]
    have h₂ : ¬u ≤ -64 * δ ^ 2 + η / 2 := by linarith
    simp only [h₁, ↓reduceIte]
    exact congrArg (smoothedMin w _)
      (congrFun (cylinderCurve_congr (by simp only [h₂, ↓reduceIte])) R)
  refine ⟨u₄, hu₄, by linarith, η / 3, by positivity, σ, hσ, fun u R ↦ smoothedMin w
      (if u ≤ -64 * δ ^ 2 + η then √(R ^ 2 - u) / 8
        else max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u R), T,
    ?_, fun u hu R hR ↦ ⟨?_, ?_, ?_⟩, hTs, hρT, hT, fun u hu R hR ↦ ?_,
    fun u hu R hR h ↦ ?_, ⟨u₁, hu₁.2, fun u hu R hR ↦ ?_⟩, ?_⟩
  · -- Smoothness, from that across the switch at `u₀ + η`.
    have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ cylinderCurve w_Q c V Q (fun u R ↦
        P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) p.1 p.2 :=
      contDiff_cylinderCurve w_Q hcs hVs hQs
        ((hPs.comp (contDiff_snd.sub (hRp.comp contDiff_fst))).add
          (hSs.comp (contDiff_snd.sub (hRs.comp contDiff_fst))))
    refine (contDiffOn_smoothedMin_ite_cylinderCurve (u₀ := -64 * δ ^ 2) (u₂ := u₂) hδ
      (by linarith) hr₀.1 hR_q hη₀ (by linarith) (by linarith) (by linarith) hw_Q₀ hw_Qw hwδ
      hQs.continuous.continuousAt hQ0 hPm hP₀ ha₀ hPa (fun x hx ↦ hS0 hx) hS₀ hcη hVη
      (fun u hu ↦ hcδ u hu.le) (fun u _ ↦ (hVI u).2) (fun u hu ↦ ?_)
      (fun u _ ↦ ite_bendRadius_add_le hδ.le hw_R₀ _ u) hq.continuous hq.contDiffOn
      (isConvexShapeAt_of_cylinderLeafData hδ.le hχ₅ (by linarith) hψ₅ hkeep)
      (fun u hu ↦ ?_) (hψ₂.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      (fun u hu ↦ ?_) (fun u hu r hr ↦ ?_)).mono
      (prod_mono (fun x hx ↦ lt_of_le_of_lt hx.2 hu₄₂) (subset_univ _))
    · rw [ite_eq_right (show ¬u ≤ -64 * δ ^ 2 + η / 2 by linarith)]
      exact (hR₀I u).1.trans (le_smoothedMax_left hw_R₀ _ _)
    · have hstd : (fun r ↦ √(64 * r ^ 2 + u)) =ᶠ[atTop] ψ u :=
        (eventually_ge_atTop γ).mono fun r hr ↦ (hψ₆ u hu.1.le r hr).symm
      exact Tendsto.congr' hstd (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ u
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))))
    · rw [ite_eq_right (show ¬u ≤ -64 * δ ^ 2 + η / 2 by linarith [hu.1])]
      linarith [le_smoothedMax_right hw_R₀ (R₀ u) (ψ u (5 * δ / 4) - a)]
    · rw [hkeep u hu.2]
      exact hvstd u ⟨hu.1.le, by linarith [hu.2]⟩ r hr
  · exact isConvexShapeOverRAt_smoothedMin_ite_cylinderCurve_of_cylinderLeafData hδ hχ₂ hχ₅ hχ₆
      hχ₉ hr₀ hr₀δ hu₃₀ hu₃₃' hu₃'v hv hvstd hεm hu₄ hu₄₂ hu₂δ hψ₁ hψ₂ hψ₃ hψ₅ hψ₆ hkeep hψ₁₀
      hht₁ hM₁ hM₃ hR_q hC_L hR_T hη₀ hw₀ hwδ hwu₃' hw_Q₀ hw_Qw hw_R₀ hw_Rδ hu_V hu_VT hu_T hQs
      hQ0 hdQ hdQ₀ hdQ₁ hdQ₂ hddQ hQq hQ₃ hQ₀ hPs hP0 hPm hP₀ hdP hdPa ha₀ haδ hPa' hPa hddP
      hC_L' hSs hS0 hdS hdSI hS₀ hR₀V hR₀T hR₀I hR₀eq hcs hcδ hcw hVs hVI hVη hV0
      ⟨hu.1, lt_of_le_of_lt hu.2 hu₄₂⟩ hR
  · exact deriv_smoothedMin_ite_cylinderCurve_left_neg_of_cylinderLeafData hδ hχ₅ hr₀.1 hu₃'v
      hv hvstd hu₄ hu₄₂ hψ₁ hψ₂ hψ₃ hψ₄ hψ₅ hψ₆ hkeep hR_q hη₀ hη₃₂ hηu₃ hu₃₃' hwδ hw_Q₀ hw_Qw
      hw_R₀ (by linarith) hQs hQ0 hPs hPm hP₀ ha₀ hPa hSs hS0 hSm hS₀ hR₀s hR₀m hR₀I hR₀eq hcs
      hc' hcη hcδ hVs hVI hVη hV' ⟨hu.1, lt_of_le_of_lt hu.2 hu₄₂⟩ R
  · exact deriv_smoothedMin_ite_cylinderCurve_nonneg_of_cylinderLeafData hδ hχ₅
      (by linarith) hu₄ hu₄₂ hψ₁ hψ₂ hψ₅ hψ₆ hkeep hη₀ hη₃₂ hwδ hw_Q₀ hw_Qw hw_R₀
      (by linarith) hQs hdQ hdQ₀ hPs hPm hPa hSs hS0 hSm hR₀s hR₀eq hcs hcδ hVs hVI
      ⟨hu.1, lt_of_le_of_lt hu.2 hu₄₂⟩ hR.le
  · exact smoothedMin_ite_cylinderCurve_eq_sqrt_of_cylinderLeafData_of_mem_Icc hδ hr₀δ hR_q
      hC_L ⟨hη₀, hη₃₂, hηu₃⟩ ⟨hw₀, hwδ, hwu₃'⟩ ⟨hw_Q₀, hw_Qw, hw_Qδ⟩ ⟨hw_R₀, hw_Rδ⟩
      ⟨hu_V, hu_VT, hu_T⟩ hQs hQ0 hdQ hdQ₁ hdQ₂ hQq hQ₃ hQ₀ hPs hP₀ hdPa ha₀ haδ hSs hdS hdSI
      hS₀ hR₀V hR₀eq hc3 hVη hu hR
  · exact smoothedMin_ite_cylinderCurve_eq_sqrt_of_cylinderLeafData hδ hγδ hχ₃ hχ₅ hχ₆ hr₀
      hr₀δ hu₃₃' (by linarith) hu₃'v hvstd hψ₂ hψ₃ hψ₅ hψ₆ hkeep hht₁ hM₁ hM₂ hM₃ hR_q hC_L
      hR_T ⟨hη₀, hη₃₂, hηu₃⟩ ⟨hw₀, hwδ, hwu₃'⟩ ⟨hw_Q₀, hw_Qw, hw_Qδ⟩ ⟨hw_R₀, hw_Rδ⟩
      ⟨hu_V, hu_VT, hu_T⟩ hQs hQ0 hdQ hdQ₁ hdQ₂ hQq hQ₃ hQ₀ hPs hP0 hPm hP₀ hdP hdPa ha₀ haδ
      hPa' hPa hSs hS0 hdS hdSI hS₀ hR₀V hR₀T hR₀I hR₀eq hcδ hcw hVI hVη hV0
      ⟨hu.1, lt_of_le_of_lt hu.2 hu₄₂⟩ hR h
  · simp only
    rw [htop u hu.1 R, htop u hu.1 0]
    exact smoothedMin_max_leafOverR_eq_apply_zero_of_cylinderLeafData hχ₁₁ hu₁η hu₁V hht₂ hw₀
      hwδ hw_Q₀ hw_R₀ hQ₀ hP0 haδ hS0 hcδ hV0 hu.1 hR
  · simp only
    rw [htop 1 hu₁.2.le 0]
    exact smoothedMin_max_leafOverR_one_zero_lt_of_cylinderLeafData hχ₁₁ hu₁η hu₁V hu₁.2.le
      hht₂ hw₀ hwδ hw_Q₀ hw_R₀ hQ₀ hP0 haδ hS0 hcδ hV0

end SymplecticGeometry

end
