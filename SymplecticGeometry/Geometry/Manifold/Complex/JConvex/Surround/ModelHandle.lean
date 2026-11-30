/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ShapeFoliation.Level

import SymplecticGeometry.Analysis.Calculus.ContDiff.Blend
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.AssembledSigns
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.AssembledStandard
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.ConvexLeaves
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Data
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataNearAxis
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataSigns
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataTop
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Leaf
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Switch
import SymplecticGeometry.Geometry.Manifold.Riemannian.Surface.LogCutoff.SecondDeriv
import SymplecticGeometry.Order.Monotone.Basic
import TauCeti.Geometry.Manifold.Riemannian.Surface.LogCutoff.Profile

/-!
# The `i`-convex model handle

This file is for the model handle of Cieliebak and Eliashberg's Theorem 4.2 for the standard
complex structure on `ℂᵏ × ℂᵐ`, in the shape coordinates `s = |x|²` and `t = |y|² + |w|²` of
`Surround/Shape.lean`. So far it holds the separable interpolation below and its strictly
plurisubharmonic consequence, the leaves of the handle near the cylinder, and the level
function glued from them on the outside of the leaf `1`.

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
  `ρ = assembledCylinderLeaf …` (`CylinderLeaves/Leaf.lean`), whose clauses are proved there for the
  labels in `[-64 δ², u₂)`: smoothness (`contDiffOn_assembledCylinderLeaf`), convexity
  (`isConvexShapeOverRAt_assembledCylinderLeaf_of_cylinderLeafData`), the signs of the
  derivatives (`CylinderLeaves/AssembledSigns.lean`), the standard leaves
  (`CylinderLeaves/AssembledStandard.lean`), the leaves near the axis
  (`exists_leavesNearAxis_of_cylinderLeafData`) and the top leaves (`CylinderLeaves/DataTop.lean`).
  The top label of the theorem is the data's `u₄`, below the data's `u₂`, so that the closed
  interval of labels lies in that half-open one.

## The glued level

* `SymplecticGeometry.glueShapeLevel H g χ θ`: below the height `θ`, the blend
  `(1 - χ ∘ L) * H + (χ ∘ L) * L` of a level function `H` of the leaves with `L = 64 t - s`;
  from `θ` on, `g t - s`.
* `SymplecticGeometry.shapeLevel_eq_of_standardLeaf`: on the closed quadrant, a level function
  of the leaves is `L` wherever the label `s - 64 t` is that of a standard leaf, since such a
  point lies on that leaf.
* `SymplecticGeometry.contDiffAt_glueShapeLevel`: for the leaves of
  `exists_shapeFoliation_cylinder`, their level function `H` of
  `exists_contDiff_shapeLevel_overR_overS`, a `g` as above that is `64 t` up to `t₀`, a cutoff
  `χ` that switches from `0` to `1` along a band of standard leaves and `γ ² < θ < t₀`, the glued
  function is smooth at each point of the closed quadrant on or above the leaf `1`, with
  `∂/∂t > 0`, `∂/∂s ≤ 0` and Levi-positive levels. Near such a point it is `g t - s`; or `H`, on a
  leaf with label in `[u', 1]` found by `existsUnique_cylinderLeaf_sq_eq`; or, in the band, the
  blend of `H` with `L`, which agree there on the quadrant, so that the blend lemmas of
  `SymplecticGeometry/Analysis/Calculus/ContDiff/Blend.lean` and
  `SymplecticGeometry.IsLeviPosShapeLevelAt.one_sub_mul_add_mul` apply. At the height `θ`, both
  formulas are `L` nearby, by the standard leaves where `γ ² ≤ t`.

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
  obtain ⟨hPs, hP0, hPm, hdP, -, hdPa, ha₀, haδ, hPa', hPa, hddP⟩ := hP
  have hP₀ : ∀ x, 0 ≤ P x := hPm.le_of_eqOn_Iic hP0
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
  have hRp := contDiff_cylinderBendRadius hψ₁ hψ₂ hu₄.le hu₄₂ hR₀s hR₀eq
    (m := -64 * δ ^ 2 + η / 2) ⟨by linarith, by linarith⟩
  have hRs := contDiff_cylinderSlopeStepRadius (C_L := C_L) (δ := δ) hRp
  have hu₁η : -64 * δ ^ 2 + η ≤ u₁ := by linarith [huB.1, hu₁.1]
  have hu₁V : u_V ≤ u₁ := by linarith [huB.1, hu₁.1]
  -- The curve and the leaf, written once.
  let q : ℝ → ℝ → ℝ := cylinderCurve w_Q c V Q (cylinderProfile P S
    (cylinderBendRadius R₀ ψ (5 * δ / 4) a w_R (-64 * δ ^ 2 + η / 2))
    (cylinderSlopeStepRadius R₀ ψ (5 * δ / 4) a w_R (-64 * δ ^ 2 + η / 2) C_L δ))
  let ρ : ℝ → ℝ → ℝ := assembledCylinderLeaf w ψ δ (5 * δ / 4) u₃' (-64 * δ ^ 2 + η) w_Q c V Q P
    S (cylinderBendRadius R₀ ψ (5 * δ / 4) a w_R (-64 * δ ^ 2 + η / 2))
    (cylinderSlopeStepRadius R₀ ψ (5 * δ / 4) a w_R (-64 * δ ^ 2 + η / 2) C_L δ)
  -- Past `u₁`, both `if`s of the leaf take their second branch.
  have htop : ∀ u, u₁ ≤ u → ∀ R, ρ u R =
      smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
        (cylinderCurve w_Q c V Q (cylinderProfile P S
          (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
          (fun u ↦ smoothedMax w_R C_L
            (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))) u R) := fun u hu R ↦ by
    have h₁ : -64 * δ ^ 2 + η < u := by linarith [huB.1, hu₁.1]
    have h₂ : -64 * δ ^ 2 + η / 2 < u := by linarith
    simp only [ρ]
    rw [assembledCylinderLeaf_of_lt h₁, cylinderCurve_cylinderBendRadius_of_lt w_Q c V Q P S h₂]
  refine ⟨u₄, hu₄, by linarith, η / 3, by positivity, σ, hσ, ρ, T,
    ?_, fun u hu R hR ↦ ⟨?_, ?_, ?_⟩, hTs, hρT, hT, fun u hu R hR ↦ ?_,
    fun u hu R hR h ↦ ?_, ⟨u₁, hu₁.2, fun u hu R hR ↦ ?_⟩, ?_⟩
  · -- Smoothness, from that across the switch at `u₀ + η`.
    have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ q p.1 p.2 :=
      contDiff_cylinderCurve w_Q hcs hVs hQs (contDiff_cylinderProfile hPs hSs hRp hRs)
    refine (contDiffOn_assembledCylinderLeaf (u₀ := -64 * δ ^ 2) (u₂ := u₂) hδ
      (by linarith) hr₀.1 hR_q hη₀ (by linarith) (by linarith) (by linarith) hw_Q₀ hw_Qw hwδ
      hQs.continuous.continuousAt hQ0 hPm hP₀ ha₀ hPa (fun x hx ↦ hS0 hx) hS₀ hcη hVη
      (fun u hu ↦ hcδ u hu.le) (fun u _ ↦ (hVI u).2)
      (fun u _ ↦ le_cylinderBendRadius hw_R₀ (hR₀I u).1)
      (fun _ _ ↦ cylinderBendRadius_add_le_cylinderSlopeStepRadius hδ.le hw_R₀) hq.continuous
      hq.contDiffOn
      (isConvexShapeAt_of_cylinderLeafData hδ.le hχ₅ (by linarith) hψ₅ hkeep)
      (fun u hu ↦ ?_) (hψ₂.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      (fun u hu ↦ ?_) (fun u hu r hr ↦ ?_)).mono
      (prod_mono (fun x hx ↦ lt_of_le_of_lt hx.2 hu₄₂) (subset_univ _))
    · exact Real.tendsto_atTop_of_eq_sqrt_mul_sq_add (by norm_num) (hψ₆ u hu.1.le)
    · exact apply_le_cylinderBendRadius_add hw_R₀ (by linarith [hu.1])
    · rw [hkeep u hu.2]
      exact hvstd u ⟨hu.1.le, by linarith [hu.2]⟩ r hr
  · exact isConvexShapeOverRAt_assembledCylinderLeaf_of_cylinderLeafData hδ hχ₂ hχ₅ hχ₆
      hχ₉ hr₀ hr₀δ hu₃₀ hu₃₃' hu₃'v hv hvstd hεm hu₄ hu₄₂ hu₂δ hψ₁ hψ₂ hψ₃ hψ₅ hψ₆ hkeep hψ₁₀
      hht₁ hM₁ hM₃ hR_q hC_L hR_T hη₀ hw₀ hwδ hwu₃' hw_Q₀ hw_Qw hw_R₀ hw_Rδ hu_V hu_VT hu_T hQs
      hQ0 hdQ hdQ₀ hdQ₁ hdQ₂ hddQ hQq hQ₃ hQ₀ hPs hP0 hPm hdP hdPa ha₀ haδ hPa' hPa hddP
      hSs hS0 hdS hdSI hS₀ hR₀V hR₀T hR₀I hR₀eq hcs hcδ hcw hVs hVI hVη hV0
      ⟨hu.1, lt_of_le_of_lt hu.2 hu₄₂⟩ hR
  · exact deriv_assembledCylinderLeaf_left_neg_of_cylinderLeafData hδ hχ₅ hr₀.1 hu₃'v
      hv hvstd hu₄ hu₄₂ hψ₁ hψ₂ hψ₃ hψ₄ hψ₅ hψ₆ hkeep hR_q hη₀ hη₃₂ hηu₃ hu₃₃' hwδ hw_Q₀ hw_Qw
      hw_R₀ (by linarith) hQs hQ0 hPs hPm hP₀ ha₀ hPa hSs hS0 hSm hS₀ hR₀s hR₀m hR₀I hR₀eq hcs
      hc' hcη hcδ hVs hVI hVη hV' ⟨hu.1, lt_of_le_of_lt hu.2 hu₄₂⟩ R
  · exact deriv_assembledCylinderLeaf_nonneg_of_cylinderLeafData hδ hχ₅
      (by linarith) hu₄ hu₄₂ hψ₁ hψ₂ hψ₅ hψ₆ hkeep hη₀ hη₃₂ hwδ hw_Q₀ hw_Qw hw_R₀
      (by linarith) hQs hdQ hdQ₀ hPs hPm hPa hSs hS0 hSm hR₀s hR₀eq hcs hcδ hVs hVI
      ⟨hu.1, lt_of_le_of_lt hu.2 hu₄₂⟩ hR.le
  · exact assembledCylinderLeaf_eq_sqrt_of_cylinderLeafData_of_mem_Icc hδ hr₀δ hR_q
      hC_L ⟨hη₀, hη₃₂, hηu₃⟩ ⟨hw₀, hwδ, hwu₃'⟩ ⟨hw_Q₀, hw_Qw, hw_Qδ⟩ ⟨hw_R₀, hw_Rδ⟩
      ⟨hu_V, hu_VT, hu_T⟩ hQs hQ0 hdQ hdQ₁ hdQ₂ hQq hQ₃ hQ₀ hPs hP₀ hdPa ha₀ haδ hSs hdS hdSI
      hS₀ hR₀V hR₀eq hc3 hVη hu hR
  · exact assembledCylinderLeaf_eq_sqrt_of_cylinderLeafData hδ hγδ hχ₃ hχ₅ hχ₆ hr₀
      hr₀δ hu₃₃' (by linarith) hu₃'v hvstd hψ₂ hψ₃ hψ₅ hψ₆ hkeep hht₁ hM₁ hM₂ hM₃ hR_q hC_L
      hR_T ⟨hη₀, hη₃₂, hηu₃⟩ ⟨hw₀, hwδ, hwu₃'⟩ ⟨hw_Q₀, hw_Qw, hw_Qδ⟩ ⟨hw_R₀, hw_Rδ⟩
      ⟨hu_V, hu_VT, hu_T⟩ hQs hQ0 hdQ hdQ₁ hdQ₂ hQq hQ₃ hQ₀ hPs hP0 hPm hdP hdPa ha₀ haδ
      hPa' hPa hSs hS0 hdS hdSI hS₀ hR₀V hR₀T hR₀I hR₀eq hcδ hcw hVI hVη hV0
      ⟨hu.1, lt_of_le_of_lt hu.2 hu₄₂⟩ hR h
  · rw [htop u hu.1 R, htop u hu.1 0]
    exact smoothedMin_max_leafOverR_eq_apply_zero_of_cylinderLeafData hχ₁₁ hu₁η hu₁V hht₂ hw₀
      hwδ hw_Q₀ hw_R₀ hQ₀ hP0 haδ hS0 hcδ hV0 hu.1 hR
  · rw [htop 1 hu₁.2.le 0]
    exact smoothedMin_max_leafOverR_one_zero_lt_of_cylinderLeafData hχ₁₁ hu₁η hu₁V hu₁.2.le
      hht₂ hw₀ hwδ hw_Q₀ hw_R₀ hQ₀ hP0 haδ hS0 hcδ hV0

/-! ### The glued level on the outside of the leaf `1` -/

/-- The level function of the model handle near the cylinder, glued from a level function `H`
of the leaves, the function `L = 64 t - s` and a function `g t - s`: below the height `θ` it is
the blend `(1 - χ ∘ L) * H + (χ ∘ L) * L`, and from `θ` on it is `g t - s`. -/
noncomputable def glueShapeLevel (H : ℝ × ℝ → ℝ) (g χ : ℝ → ℝ) (θ : ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.2 < θ then (1 - χ (64 * q.2 - q.1)) * H q + χ (64 * q.2 - q.1) * (64 * q.2 - q.1)
  else g q.2 - q.1

theorem glueShapeLevel_def (H : ℝ × ℝ → ℝ) (g χ : ℝ → ℝ) (θ : ℝ) (q : ℝ × ℝ) :
    glueShapeLevel H g χ θ q =
      if q.2 < θ then (1 - χ (64 * q.2 - q.1)) * H q + χ (64 * q.2 - q.1) * (64 * q.2 - q.1)
      else g q.2 - q.1 :=
  (rfl)

/-- **The level of the leaves is `64 t - s` on the standard leaves.** Let `H` be `-u` at the
points `(R ², ρ u R ²)`, `R ≥ 0`, of the leaves `u ∈ Icc u₀ u₂`, where the leaves `u ≤ u₀ + ε`
are the standard leaves `ρ u R = √(R ² - u) / 8`, and so is every leaf at the heights where
`γ ≤ ρ u R` or `64 γ ² + u ≤ R ²`. Let `q` be a point of the closed quadrant whose label
`u = s - 64 t` lies in `Icc u₀ u₂`, with `u ≤ u₀ + ε` or `γ ² ≤ t`. Then `q` lies on the leaf
`u`, so `H q = 64 t - s`. -/
theorem shapeLevel_eq_of_standardLeaf {ρ : ℝ → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {γ u₀ u₂ ε : ℝ}
    (hH : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hstd₀ : ∀ u ∈ Icc u₀ (u₀ + ε), ∀ R, 0 ≤ R → ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hu : q.1 - 64 * q.2 ∈ Icc u₀ u₂)
    (hstd' : q.1 - 64 * q.2 ≤ u₀ + ε ∨ γ ^ 2 ≤ q.2) :
    H q = 64 * q.2 - q.1 := by
  set u := q.1 - 64 * q.2 with hu_def
  have hR := Real.sqrt_nonneg q.1
  have hRsq : √q.1 ^ 2 = q.1 := Real.sq_sqrt hq₁
  have hρ : ρ u √q.1 = √(√q.1 ^ 2 - u) / 8 := by
    rcases hstd' with h | h
    · exact hstd₀ u ⟨hu.1, h⟩ _ hR
    · exact hstd u hu _ hR (Or.inr (by rw [hRsq, hu_def]; linarith))
  have hρsq : ρ u √q.1 ^ 2 = q.2 := by
    rw [hρ, div_pow, hRsq, Real.sq_sqrt (by rw [hu_def]; linarith), hu_def]
    ring
  have h := hH u hu _ hR
  rw [hRsq, hρsq] at h
  rw [h, hu_def]
  ring

/-- Where a function `F` agrees near `q` with `g t - s`, for a smooth `g` with
`1 < g' t + 2 min (g'' t, 0) t` for `t ≥ 0`, it is smooth at `q`, with `∂F/∂t > 0`,
`∂F/∂s ≤ 0` and Levi-positive levels over `q`. -/
private theorem clauses_of_eventuallyEq_sub {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {q : ℝ × ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, 0 ≤ t → 1 < deriv g t + 2 * min (iteratedDeriv 2 g t) 0 * t)
    (hq₂ : 0 ≤ q.2) (h : F =ᶠ[𝓝 q] fun z ↦ g z.2 - z.1) :
    ContDiffAt ℝ ∞ F q ∧ 0 < fderiv ℝ F q (0, 1) ∧ fderiv ℝ F q (1, 0) ≤ 0 ∧
      IsLeviPosShapeLevelAt F q := by
  have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ g z.2 - z.1)
      (deriv g q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((hg.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd).sub
      hasFDerivAt_fst
  have hg₁ : 1 < deriv g q.2 := by
    have := hg' q.2 hq₂
    have : 2 * min (iteratedDeriv 2 g q.2) 0 * q.2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [min_le_right (iteratedDeriv 2 g q.2) 0]) hq₂
    linarith
  rw [h.fderiv_eq, hd.fderiv]
  refine ⟨((hg.comp contDiff_snd).sub contDiff_fst).contDiffAt.congr_of_eventuallyEq h,
    by simp; linarith, by simp, ?_⟩
  refine IsLeviPosShapeLevelAt.congr_of_eventuallyEq (isLeviPosShapeLevelAt_iff.2 fun p hp ↦ ?_) h
  subst hp
  exact (isStrictlyPlurisubharmonicAt_sub_shape_fst (hg.contDiffAt.of_le (by norm_num))
    (hg' _ (shape_snd_nonneg p))).isLeviPosLevelAt

/-- A point `q` of the closed quadrant between the leaf `w` and a leaf `v ≤ w` of a family
`r = ρ u R`, `u ∈ Icc u₀ u₂`, as in `SymplecticGeometry.exists_contDiff_shapeLevel_overR_overS`,
lies on a leaf `u ∈ Icc v w`. -/
private theorem exists_mem_Icc_cylinderLeaf_eq {ρ T : ℝ → ℝ → ℝ} {u₀ u₂ σ v w : ℝ}
    {q : ℝ × ℝ} (hσ : 0 < σ)
    (hρc : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R →
      IsConvexShapeOverRAt (ρ u) R ∧ deriv (fun u' ↦ ρ u' R) u < 0 ∧ 0 ≤ deriv (ρ u) R)
    (hρT : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → R ^ 2 < σ → ρ u R ^ 2 = T u (R ^ 2))
    (hTu : ∀ u ∈ Icc u₀ u₂, deriv (fun u' ↦ T u' 0) u < 0) (hv : u₀ ≤ v) (hw : w ≤ u₂)
    (hvw : v ≤ w) (hq₁ : 0 ≤ q.1) (hq : ρ w √q.1 ^ 2 ≤ q.2) (hq' : q.2 ≤ ρ v √q.1 ^ 2) :
    ∃ u ∈ Icc v w, (√q.1 ^ 2, ρ u √q.1 ^ 2) = q := by
  obtain ⟨u, ⟨hu, hut⟩, -⟩ := existsUnique_cylinderLeaf_sq_eq (T := T) hq₁
    (fun R hR u hu ↦ (differentiableAt_of_deriv_ne_zero
      (hρc u hu R hR).2.1.ne).continuousAt.continuousWithinAt)
    (fun u hu R hR ↦ (hρc u hu R hR).1.pos_value)
    (fun R hR ↦ StrictAntiOn.of_forall_deriv_neg (convex_Icc _ _)
      fun u hu ↦ (hρc u hu R hR).2.1)
    (fun u hu ↦ by simpa using hρT u hu 0 le_rfl (by simpa using hσ))
    (fun u hu ↦ (differentiableAt_of_deriv_ne_zero
      (hTu u hu).ne).continuousAt.continuousWithinAt)
    (StrictAntiOn.of_forall_deriv_neg (convex_Icc _ _) hTu) hv hw hvw ⟨hq, hq'⟩
  exact ⟨u, hu, by rw [Real.sq_sqrt hq₁, hut]⟩

/-- **The glued level on the outside of the leaf `1`.** Write `u₀ = -64 δ ²`, with
`0 < δ < γ`. Let the leaves `r = ρ u R`, `u ∈ Icc u₀ u₂` with `1 < u₂`, be convex shapes with
`∂ρ/∂u < 0` and `0 ≤ ∂ρ/∂R` at `R > 0`, with `ρ u R ^ 2 = T u (R ^ 2)` near the axis and
`∂T/∂u < 0` at `s = 0`, standard (`ρ u R = √(R ² - u) / 8`) for `u ≤ u₀ + ε` and wherever
`γ ≤ ρ u R` or `64 γ ² + u ≤ R ²`, as `SymplecticGeometry.exists_shapeFoliation_cylinder`
gives them. Let `H` be a level function of the leaves with the clauses of
`SymplecticGeometry.exists_contDiff_shapeLevel_overR_overS`. Let `g` be smooth, `64 t` up to
`t₀`, with `1 < g' t + 2 min (g'' t, 0) t` for `t ≥ 0`, as
`SymplecticGeometry.eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici` gives it. Let
`u₀ < u'' < u' < min (u₀ + ε) 1`, let `χ` be smooth, `0` on `Iic (-u')` and `1` on
`Ici (-u'')`, and let `γ ² < θ < t₀`. Then at each point `q` of the closed quadrant on or above
the leaf `1`, the glued function `SymplecticGeometry.glueShapeLevel H g χ θ` is smooth, with
`∂/∂t > 0` and `∂/∂s ≤ 0`, and its levels over `q` are Levi-positive. -/
theorem contDiffAt_glueShapeLevel {γ δ u₂ ε σ t₀ θ u' u'' : ℝ} {ρ T : ℝ → ℝ → ℝ}
    {H : ℝ × ℝ → ℝ} {g χ : ℝ → ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hu₂ : 1 < u₂) (hσ : 0 < σ)
    (hρc : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R →
      IsConvexShapeOverRAt (ρ u) R ∧ deriv (fun u' ↦ ρ u' R) u < 0 ∧ 0 ≤ deriv (ρ u) R)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → R ^ 2 < σ → ρ u R ^ 2 = T u (R ^ 2))
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hH₀ : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hH : ∀ u ∈ Ioo (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      ContDiffAt ℝ ∞ H (R ^ 2, ρ u R ^ 2) ∧ 0 < fderiv ℝ H (R ^ 2, ρ u R ^ 2) (0, 1) ∧
        fderiv ℝ H (R ^ 2, ρ u R ^ 2) (1, 0) ≤ 0 ∧
        IsLeviPosShapeLevelAt H (R ^ 2, ρ u R ^ 2))
    (hg : ContDiff ℝ ∞ g) (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀))
    (hg' : ∀ t, 0 ≤ t → 1 < deriv g t + 2 * min (iteratedDeriv 2 g t) 0 * t)
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : EqOn χ 0 (Iic (-u'))) (hχ₁ : EqOn χ 1 (Ici (-u'')))
    (hu'' : -64 * δ ^ 2 < u'') (hu''u' : u'' < u') (hu'ε : u' < -64 * δ ^ 2 + ε)
    (hu'₁ : u' < 1) (hθ : γ ^ 2 < θ) (hθt₀ : θ < t₀)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hq : ρ 1 √q.1 ^ 2 ≤ q.2) :
    ContDiffAt ℝ ∞ (glueShapeLevel H g χ θ) q ∧
      0 < fderiv ℝ (glueShapeLevel H g χ θ) q (0, 1) ∧
      fderiv ℝ (glueShapeLevel H g χ θ) q (1, 0) ≤ 0 ∧
      IsLeviPosShapeLevelAt (glueShapeLevel H g χ θ) q := by
  set F := glueShapeLevel H g χ θ with hF
  set L : ℝ × ℝ → ℝ := fun z ↦ 64 * z.2 - z.1 with hL_def
  have hLc : ContDiff ℝ ∞ L := by fun_prop
  have hLq : ∀ z : ℝ × ℝ, z.2 < t₀ → L z = g z.2 - z.1 := fun z hz ↦ by
    rw [hg₆₄ (mem_Iic.2 hz.le)]
  -- The cases of the definition of `F` at a point `z`.
  have hFg : ∀ z : ℝ × ℝ, z.2 < t₀ → -u'' < L z → F z = g z.2 - z.1 := fun z hz hLz ↦ by
    rw [hF, glueShapeLevel_def]
    split_ifs
    · rw [hχ₁ (mem_Ici.2 hLz.le), hg₆₄ (mem_Iic.2 hz.le)]
      simp
    · rfl
  have hFθ : ∀ z : ℝ × ℝ, θ ≤ z.2 → F z = g z.2 - z.1 := fun z hz ↦ by
    simp only [hF, glueShapeLevel_def, hz.not_gt, ↓reduceIte]
  have hFB : ∀ z : ℝ × ℝ, z.2 < θ → F z = (1 - χ (L z)) * H z + χ (L z) * L z :=
    fun z hz ↦ by simp only [hF, hL_def, glueShapeLevel_def, hz, ↓reduceIte]
  have hFH : ∀ z : ℝ × ℝ, z.2 < θ → L z < -u' → F z = H z := fun z hz hLz ↦ by
    rw [hFB z hz, hχ₀ (mem_Iic.2 hLz.le)]
    simp
  have hG := fun h ↦ clauses_of_eventuallyEq_sub (F := F) hg hg' hq₂ h
  have hδ₀ : -64 * δ ^ 2 < 0 := by nlinarith
  have hγδ : δ ^ 2 < γ ^ 2 := pow_lt_pow_left₀ hδγ hδ.le two_ne_zero
  have hsnd := continuous_snd.continuousAt (x := q)
  have hLa := hLc.continuous.continuousAt (x := q)
  rcases lt_trichotomy q.2 θ with hlt | heq | hgt
  · rcases lt_or_ge (L q) (-u') with hL | hL
    · -- Below `θ` and past the band, `F = H`, and `q` lies on a leaf `u ∈ Icc u' 1`.
      have hev : F =ᶠ[𝓝 q] H := by
        filter_upwards [hsnd.eventually_lt continuousAt_const hlt,
          hLa.eventually_lt continuousAt_const hL] with z h₁ h₂ using hFH z h₁ h₂
      have hρu' : ρ u' √q.1 ^ 2 = (q.1 - u') / 64 := by
        rw [hstd₀ u' ⟨by linarith, hu'ε.le⟩ _ (Real.sqrt_nonneg q.1), div_pow, Real.sq_sqrt hq₁,
          Real.sq_sqrt (by simp only [hL_def] at hL; linarith)]
        norm_num
      obtain ⟨u, hu, hqe⟩ := exists_mem_Icc_cylinderLeaf_eq hσ hρc hρT hTu (by linarith) hu₂.le
        hu'₁.le hq₁ hq (by rw [hρu']; simp only [hL_def] at hL; linarith)
      obtain ⟨hc, hd₁, hd₂, hl⟩ := hH u ⟨by linarith [hu.1], by linarith [hu.2]⟩ _
        (Real.sqrt_nonneg q.1)
      rw [hqe] at hc hd₁ hd₂ hl
      rw [hev.fderiv_eq]
      exact ⟨hc.congr_of_eventuallyEq hev, hd₁, hd₂, hl.congr_of_eventuallyEq hev⟩
    rcases le_or_gt (L q) (-u'') with hL' | hL'
    · -- In the band, `F` is the blend of `H` and `L`, which agree on the quadrant near `q`.
      have hev : F =ᶠ[𝓝 q] fun z ↦ (1 - χ (L z)) * H z + χ (L z) * L z := by
        filter_upwards [hsnd.eventually_lt continuousAt_const hlt] with z hz using hFB z hz
      have hLcl := clauses_of_eventuallyEq_sub (F := L) hg hg' hq₂ (by
        filter_upwards [hsnd.eventually_lt continuousAt_const (hlt.trans hθt₀)]
          with z h₁ using hLq z h₁)
      have hHL : H =ᶠ[𝓝[Ici 0 ×ˢ Ici 0] q] L := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (hLa.eventually_lt continuousAt_const (show L q < 64 * δ ^ 2 by linarith)),
          nhdsWithin_le_nhds (continuousAt_const.eventually_lt hLa
            (show -(-64 * δ ^ 2 + ε) < L q by linarith)),
          nhdsWithin_le_nhds (continuousAt_const.eventually_lt hLa
            (show -u₂ < L q by linarith))] with z hz h₁ h₂ h₃
        simp only [hL_def] at h₁ h₂ h₃ ⊢
        exact shapeLevel_eq_of_standardLeaf hH₀ hstd₀ hstd hz.1 hz.2
          ⟨by linarith, by linarith⟩ (Or.inl (by linarith))
      set u := q.1 - 64 * q.2 with hu_def
      have hρq : ρ u √q.1 ^ 2 = q.2 := by
        rw [hstd₀ u ⟨by simp only [hL_def] at hL'; linarith,
          by simp only [hL_def] at hL; linarith⟩ _ (Real.sqrt_nonneg q.1), div_pow,
          Real.sq_sqrt hq₁, Real.sq_sqrt (by rw [hu_def]; linarith), hu_def]
        ring
      have hqe : (√q.1 ^ 2, ρ u √q.1 ^ 2) = q := by rw [Real.sq_sqrt hq₁, hρq]
      have hHc := (hH u ⟨by simp only [hL_def] at hL'; linarith,
        by simp only [hL_def] at hL; linarith⟩ _ (Real.sqrt_nonneg q.1)).1
      rw [hqe] at hHc
      have hU : UniqueDiffWithinAt ℝ (Ici (0 : ℝ) ×ˢ Ici 0) q :=
        (uniqueDiffOn_Ici 0 _ hq₁).prod (uniqueDiffOn_Ici 0 _ hq₂)
      rw [hev.fderiv_eq, fderiv_one_sub_mul_add_mul_of_eventuallyEq_nhdsWithin
        (w := fun z ↦ χ (L z))
        (hHc.differentiableAt (by simp)) (hLc.differentiable (by simp) q)
        ((hχ.comp hLc).differentiable (by simp) q) hHL hU]
      exact ⟨(hHc.one_sub_comp_mul_add_comp_mul hLc.contDiffAt
          hχ.contDiffAt).congr_of_eventuallyEq hev, hLcl.2.1, hLcl.2.2.1,
        (hLcl.2.2.2.one_sub_mul_add_mul hHL _).congr_of_eventuallyEq hev⟩
    · -- Below `θ` and before the band, `F = L = g t - s`.
      exact hG (by
        filter_upwards [hsnd.eventually_lt continuousAt_const (hlt.trans hθt₀),
          continuousAt_const.eventually_lt hLa hL'] with z h₁ h₂ using hFg z h₁ h₂)
  · rcases lt_or_ge (-u'') (L q) with hL | hL
    · exact hG (by
        filter_upwards [hsnd.eventually_lt continuousAt_const (heq.trans_lt hθt₀),
          continuousAt_const.eventually_lt hLa hL] with z h₁ h₂ using hFg z h₁ h₂)
    · -- At the height `θ` and in or past the band, `H = L` near `q`, as the leaves there are
      -- standard, so both formulas give `L = g t - s`.
      simp only [hL_def] at hL
      have hs : 0 < q.1 := by nlinarith
      have h₁ : q.1 - 64 * q.2 ≤ 1 := by
        by_contra hc
        push Not at hc
        have hR := hstd 1 ⟨by linarith, hu₂.le⟩ _ (Real.sqrt_nonneg q.1)
          (Or.inr (by rw [Real.sq_sqrt hq₁]; nlinarith))
        rw [hR, div_pow, Real.sq_sqrt hq₁, Real.sq_sqrt (by linarith)] at hq
        linarith
      exact hG (by
        filter_upwards [hsnd.eventually_lt continuousAt_const (heq.trans_lt hθt₀),
          continuousAt_const.eventually_lt hsnd (heq ▸ hθ : γ ^ 2 < q.2),
          continuousAt_const.eventually_lt continuous_fst.continuousAt hs,
          hLa.eventually_lt continuousAt_const (show L q < 64 * δ ^ 2 by linarith),
          continuousAt_const.eventually_lt hLa (show -u₂ < L q by linarith)]
          with z hzt hzγ hz₁ hz₂ hz₃
        simp only [hL_def] at hz₂ hz₃
        rcases lt_or_ge z.2 θ with hzθ | hzθ
        · rw [hFB z hzθ, shapeLevel_eq_of_standardLeaf hH₀ hstd₀ hstd hz₁.le
            ((sq_nonneg γ).trans hzγ.le) ⟨by linarith, by linarith⟩ (Or.inr hzγ.le),
            hg₆₄ (mem_Iic.2 hzt.le)]
          ring
        · exact hFθ z hzθ)
  · -- Above `θ`, `F = g t - s`.
    exact hG (by
      filter_upwards [continuousAt_const.eventually_lt hsnd hgt] with z hz using hFθ z hz.le)

end SymplecticGeometry

end
