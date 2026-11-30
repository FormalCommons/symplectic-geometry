/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Defs
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.HandOver
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.NearBottom
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Profile
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.StandardLeaves
import SymplecticGeometry.Order.Monotone.Basic

/-!
# The leaves of the hand-over are convex shapes over `R`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves `u`
with `u₀ + η < u ≤ u_T`. The leaf is `ρ u R = smoothedMin w (g R) (q u R)`, where
`q = cylinderCurve w_Q c V Q P_u` (`CylinderLeaves/Curve.lean`) is built with the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` (`CylinderLeaves/Profile.lean`), and `g` stands for
`max δ (ψ̂ u)`: it is at least `δ` at every height, and it is the standard leaf
`st u R = √(R² - u) / 8` above a height `R₁ < R_q`, as the leaves `u < u₃` are standard above
`R_q`. This file shows that `ρ u` satisfies the criterion over `R` at every `R > 0`.

* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve`:
  from `R_q` on, the leaf `smoothedMin w (st u) (q u)` satisfies the criterion over `R`. The
  curve `q u` is the smoothed minimum of `c u + Q + k₁` and `c u + P_u + k₂`
  (`cylinderCurve_eq_smoothedMin_add`), and
  `isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_smoothedMin` (`HandOver.lean`) applies:
  below `C_L`, each of the two curves satisfies the criterion where it is below `st u + 2 w`
  (`isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_left` of `NearBottom.lean`
  and `isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_right`), with the width
  hypotheses of `width_smoothedMin_const_add_add_const`; from `C_L` on, both are at least
  `st u + 2 w` (`sqrt_sq_sub_div_eight_add_le_const_add_left` and `_right`), so no hypothesis
  of the criterion is needed there.
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_eqOn_sqrt`: the leaf
  `ρ u` satisfies the criterion over `R` at every `R > 0`. Below `R_q`, both `Q` and `P_u`
  vanish, so `q u` is the constant `c u ≤ δ - w`, and `ρ u` is `c u` near `R`; from `R_q` on,
  `ρ u` is `smoothedMin w (st u) (q u)` near `R`.
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve`: the same
  for `g = max δ (leafOverR ψ δ rₐ u₃' u)`, where the leaf `ψ u` is standard from a radius
  `γ ≥ δ` on, by `max_leafOverR_eq_sqrt_of_sq_le` (`CylinderLeaves/StandardLeaves.lean`).

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

variable {w w_Q δ a R_q R_T C_L : ℝ} {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ}

/-- **The leaf of the hand-over from `R_q` on.** Let `w ≤ δ / 16`, `0 < w_Q ≤ w / 1000`,
`-64 δ² ≤ u` and `16 w ≤ √(-u)`, so that `0 < w`, `0 < δ` and `u < 0`. Let `Q` be `C²`
and nonnegative, with `(x - 3 R_q) / 2 ≤ Q x`, and with monotone slope that is `0` up to `R_q`
and `1 / 2` on `[3 R_q, C_L + δ]`, and `Q'' ≤ 1 / (2 R_q)` up to `C_L + δ`. Let `P` be `C²`,
nondecreasing and nonnegative, with monotone slope equal to `7 / 4` on `[a, ∞)`, `P a ≤ 7 δ / 8`
and `P'' ≤ 1 / (2 (δ / 32 + P))`, and let `S` be `C²` and nonnegative, vanishing on `(-∞, 0]`.
Let `w_Q ≤ c u ≤ δ / 32`, `0 ≤ V u ≤ 2 w_Q + δ / 160`, `0 ≤ a`, `0 ≤ R_T`, `R_p u ≤ R_T`,
`C_L ≤ R_s u`, `40 δ ≤ R_q`, `6 R_q ≤ C_L` and `7 (R_T + a) / 4 + 3 δ ≤ 13 C_L / 8`. Then at
every `R ≥ R_q` the leaf `smoothedMin w (√(R² - u) / 8) (q u R)`, for the curve `q` of width
`w_Q` with the profile `P (R - R_p u) + S (R - R_s u)`, satisfies the criterion over `R`. -/
theorem isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve
    (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hu₀ : -(64 * δ ^ 2) ≤ u)
    (hwu : 16 * w ≤ √(-u))
    (hQ : ContDiff ℝ 2 Q) (hdQ : Monotone (deriv Q)) (hdQ₀ : EqOn (deriv Q) 0 (Iic R_q))
    (hdQ₁ : EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)))
    (hddQ : ∀ x ≤ C_L + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q))
    (hQ₃ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ₀ : ∀ x, 0 ≤ Q x)
    (hP : ContDiff ℝ 2 P) (hPm : Monotone P) (hP₀ : ∀ x, 0 ≤ P x) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hPa : P a ≤ 7 * δ / 8)
    (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : ContDiff ℝ 2 S) (hS0 : EqOn S 0 (Iic 0)) (hS₀ : ∀ x, 0 ≤ S x)
    (hc : w_Q ≤ c u) (hcδ : c u ≤ δ / 32) (hV₀ : 0 ≤ V u) (hV : V u ≤ 2 * w_Q + δ / 160)
    (ha : 0 ≤ a) (hR_T : 0 ≤ R_T) (hR_p : R_p u ≤ R_T) (hR_s : C_L ≤ R_s u)
    (hR_q : 40 * δ ≤ R_q) (hC_L : 6 * R_q ≤ C_L)
    (hC_L' : 7 * (R_T + a) / 4 + 3 * δ ≤ 13 * C_L / 8) (hR : R_q ≤ R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8)
      (cylinderCurve w_Q c V Q (cylinderProfile P S R_p R_s) u R)) R := by
  have hδ : 0 < δ := by linarith
  obtain ⟨k₁, hk₁, k₂, hk₂, hq⟩ := cylinderCurve_eq_smoothedMin_add hw_Q (by linarith) c V Q
    (cylinderProfile P S R_p R_s) hV₀ hV
  simp only [hq]
  have hca : ContDiffAt ℝ 2 (fun R ↦ c u + Q R + k₁) R := by fun_prop
  have hPu : ContDiff ℝ 2 (cylinderProfile P S R_p R_s u) := by
    simp only [cylinderProfile_def]
    fun_prop
  have hcb : ContDiffAt ℝ 2 (fun R ↦ c u + cylinderProfile P S R_p R_s u R + k₂) R := by
    fun_prop
  have hδ₀ : 0 < c u + k₁ := by linarith [hk₁.1]
  rcases le_or_gt C_L R with hRC | hRC
  · -- From `C_L` on, both curves are at least `st u + 2 w`, so no hypothesis is needed.
    have h₁ : √(R ^ 2 - u) / 8 + 2 * w ≤ c u + k₁ + Q R :=
      sqrt_sq_sub_div_eight_add_le_const_add_left hδ.le hwδ (by linarith) hu₀ hδ₀.le hQ₃
        (by linarith)
    have h₂ : √(R ^ 2 - u) / 8 + 2 * w ≤ c u + k₂ + cylinderProfile P S R_p R_s u R := by
      simpa only [cylinderProfile_def] using sqrt_sq_sub_div_eight_add_le_const_add_right
        (hP.differentiable (by norm_num)) hdPa hP₀ hS₀ hR_p (by linarith [hk₂.1]) hδ.le hwδ
        hu₀ (by linarith) ha hR_T
    have hm : √(R ^ 2 - u) / 8 + 2 * w - w_Q / 2 ≤
        smoothedMin w_Q (c u + Q R + k₁) (c u + cylinderProfile P S R_p R_s u R + k₂) :=
      le_smoothedMin_of_add_le hw_Q (by linarith) (by linarith)
    refine isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_smoothedMin
      (a := fun R ↦ c u + Q R + k₁) (b := fun R ↦ c u + cylinderProfile P S R_p R_s u R + k₂)
      hwu (by linarith) hw_Q (by linarith) hca hcb (fun h ↦ ?_) (fun h ↦ ?_)
      (fun h _ ↦ ?_) (fun h ↦ ?_)
    all_goals beta_reduce at h
    · exact absurd h (by linarith)
    · exact absurd h (by linarith)
    · exact absurd h (by linarith)
    · exact absurd (abs_le.1 h).2 (by linarith)
  -- Below `C_L`, the slopes of `Q` and `P` give the criterion and the width hypotheses.
  have hRs : R < R_s u := by linarith
  have hSR : cylinderProfile P S R_p R_s u R = P (R - R_p u) := by
    rw [cylinderProfile_def]
    exact cylinderProfile_eq_of_le hS0 hRs.le
  have hd₁ : deriv (cylinderProfile P S R_p R_s u) R = deriv P (R - R_p u) := by
    rw [cylinderProfile_def]
    exact deriv_cylinderProfile_of_lt hS0 hRs
  have hd₂ : iteratedDeriv 2 (cylinderProfile P S R_p R_s u) R = deriv (deriv P) (R - R_p u) := by
    rw [cylinderProfile_def]
    exact iteratedDeriv_two_cylinderProfile_of_lt hS0 hRs
  have hdP₀ : 0 ≤ deriv P (R - R_p u) := hPm.deriv_nonneg
  have hdP₁ : deriv P (R - R_p u) ≤ 7 / 4 :=
    (hdP (le_max_left _ a)).trans_eq (hdPa (mem_Ici.2 (le_max_right _ a)))
  have hdQR₀ : 0 ≤ deriv Q R := by
    have := hdQ hR
    rwa [hdQ₀ (mem_Iic.2 le_rfl), Pi.zero_apply] at this
  have hdQR₁ : deriv Q R ≤ 1 / 2 :=
    (hdQ (show R ≤ C_L + δ by linarith)).trans_eq (hdQ₁ ⟨by linarith, le_rfl⟩)
  have hddQR : iteratedDeriv 2 Q R = deriv (deriv Q) R := by
    rw [iteratedDeriv_two]
  have hdbR : deriv (fun R ↦ c u + cylinderProfile P S R_p R_s u R + k₂) R =
      deriv P (R - R_p u) := by
    rw [deriv_add_const, deriv_const_add, hd₁]
  have hdaR : deriv (fun R ↦ c u + Q R + k₁) R = deriv Q R := by
    rw [deriv_add_const, deriv_const_add]
  refine isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_smoothedMin
    (a := fun R ↦ c u + Q R + k₁) (b := fun R ↦ c u + cylinderProfile P S R_p R_s u R + k₂)
    hwu (by linarith) hw_Q (by linarith) hca hcb (fun h ↦ ?_) (fun h ↦ ?_)
    (fun _ _ ↦ ?_) (fun _ ↦ ⟨?_, ?_, ?_, ?_⟩)
  · -- The gentle bend `c u + Q + k₁`.
    beta_reduce at h
    refine (isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_left
      (x := c u + k₁) (Q := Q) hδ hwδ (by linarith) hR hu₀ (by linarith [hQ₀ R])
      (by linarith) hdQR₀ hdQR₁ (hddQR ▸ hddQ R (by linarith))
      fun h₆ ↦ ?_).congr_of_eventuallyEq (Eventually.of_forall fun R ↦ by ring)
    -- Past `3 R_q`, the slope of `Q` is the constant `1 / 2` near `R`.
    rw [hddQR, (hdQ₁.eventuallyEq_of_mem (Icc_mem_nhds (by linarith) (by linarith))).deriv_eq,
      deriv_const]
  · -- The sharp bend and the straight part of `c u + P_u + k₂`.
    beta_reduce at h
    refine (isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_right
      (x := c u + k₂) (f := cylinderProfile P S R_p R_s u) hδ hwδ (by linarith)
      hu₀ (by linarith [hk₂.1]) (by linarith [hk₂.2]) (by rw [hSR]; exact hP₀ _)
      (by linarith) (hd₁ ▸ hdP₀) (hd₁ ▸ hdP₁) (by rw [hd₂, hSR]; exact hddP _)
      fun h₆ ↦ ?_).congr_of_eventuallyEq (Eventually.of_forall fun R ↦ by ring)
    beta_reduce at h₆
    rw [hSR] at h₆
    -- The curve is above `δ` only on the straight part, past `a`.
    have hRa : a < R - R_p u := by
      by_contra! h₇
      linarith [hPm h₇, hk₂.2]
    rw [hd₂, (hdPa.eventuallyEq_of_mem (Ici_mem_nhds hRa)).deriv_eq, deriv_const]
  · exact width_smoothedMin_const_add_add_const (P := cylinderProfile P S R_p R_s u)
      hw_Q.le hc hk₁.1 hk₂.1 (by linarith) (hQ₀ R) (by rw [hSR]; exact hP₀ _)
      (abs_le.2 ⟨by linarith, hdQR₁⟩) (abs_le.2 ⟨by linarith [hd₁ ▸ hdP₀], hd₁ ▸ hdP₁⟩)
  · rw [hdaR]
    exact hdQR₀
  · rw [hdaR]
    linarith
  · rw [hdbR]
    exact hdP₀
  · rw [hdbR]
    exact hdP₁

/-- **The leaves of the hand-over are shapes over `R`.** Under the hypotheses of
`isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve` other than `R_q ≤ R`
(and `0 ≤ R_T`, which follows) and `0 ≤ P`, let also `Q` and `P` vanish on `(-∞, R_q]` and
`(-∞, 0]` (so that `0 ≤ P`, `P` being monotone), and `R_q ≤ R_p u`. Let `g` be at least `δ`
at every height, and the standard leaf `√(R² - u) / 8` above a height `R₁ < R_q`. Then at
every `R > 0` the leaf
`smoothedMin w (g R) (q u R)`, for the curve `q` of width `w_Q` with the profile
`P (R - R_p u) + S (R - R_s u)`, satisfies the criterion over `R`. -/
theorem isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_eqOn_sqrt {g : ℝ → ℝ} {R₁ : ℝ}
    (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hu₀ : -(64 * δ ^ 2) ≤ u)
    (hwu : 16 * w ≤ √(-u))
    (hQ : ContDiff ℝ 2 Q) (hQ0 : EqOn Q 0 (Iic R_q)) (hdQ : Monotone (deriv Q))
    (hdQ₀ : EqOn (deriv Q) 0 (Iic R_q))
    (hdQ₁ : EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)))
    (hddQ : ∀ x ≤ C_L + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q))
    (hQ₃ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ₀ : ∀ x, 0 ≤ Q x)
    (hP : ContDiff ℝ 2 P) (hP0 : EqOn P 0 (Iic 0)) (hPm : Monotone P)
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : ContDiff ℝ 2 S) (hS0 : EqOn S 0 (Iic 0)) (hS₀ : ∀ x, 0 ≤ S x)
    (hc : w_Q ≤ c u) (hcδ : c u ≤ δ / 32) (hV₀ : 0 ≤ V u) (hV : V u ≤ 2 * w_Q + δ / 160)
    (ha : 0 ≤ a) (hR_qp : R_q ≤ R_p u) (hR_p : R_p u ≤ R_T)
    (hR_s : C_L ≤ R_s u) (hR_q : 40 * δ ≤ R_q) (hC_L : 6 * R_q ≤ C_L)
    (hC_L' : 7 * (R_T + a) / 4 + 3 * δ ≤ 13 * C_L / 8) (hg : ∀ R, δ ≤ g R)
    (hgs : EqOn g (fun R ↦ √(R ^ 2 - u) / 8) (Ioi R₁)) (hR₁ : R₁ < R_q) (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (cylinderProfile P S R_p R_s) u R)) R := by
  have hP₀ : ∀ x, 0 ≤ P x := hPm.le_of_eqOn_Iic hP0
  rcases lt_or_ge R R_q with hRq | hRq
  · -- Below `R_q`, the leaf is the cylinder `c u` near `R`.
    have hc₀ : 0 < c u := hw_Q.trans_le hc
    have hw : 0 < w := by linarith
    have he : (fun R ↦ smoothedMin w (g R)
        (cylinderCurve w_Q c V Q (cylinderProfile P S R_p R_s) u R)) =ᶠ[𝓝 R]
          fun _ ↦ c u := by
      filter_upwards [Iio_mem_nhds hRq] with R' hR'
      rw [cylinderCurve_eq_of_le_bendRadius w_Q c V
        (hQ0 (mem_Iic.2 (mem_Iio.1 hR').le)) hP0 hS0
        (by linarith [mem_Iio.1 hR']) (by linarith [mem_Iio.1 hR'])]
      exact smoothedMin_eq_right hw (by linarith [hg R'])
    exact (isConvexShapeOverRAt_const hR hc₀).congr_of_eventuallyEq he
  · -- From `R_q` on, the leaf is the smoothed minimum with the standard leaf near `R`.
    refine (isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve hwδ hw_Q hw_Qw
      hu₀ hwu hQ hdQ hdQ₀ hdQ₁ hddQ hQ₃ hQ₀ hP hPm hP₀ hdP hdPa hPa hddP hS hS0
      hS₀ hc hcδ hV₀ hV ha (by linarith) hR_p hR_s hR_q hC_L hC_L' hRq).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (hR₁.trans_le hRq)] with R' hR'
    rw [hgs hR']

/-- **The leaves of the hand-over are shapes over `R`**, for the clamped leaf over `R`. Under
the hypotheses of `isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_eqOn_sqrt` on the curve,
let the leaf `ψ u` be an `i`-convex shape at every radius above its corner (`δ` for `u ≤ u₃'`,
`rₐ` beyond), and standard, `ψ u r = √(64 r² + u)`, from a radius `γ ≥ δ` above that corner on,
and let `R₁ < R_q` be a height with `0 ≤ R₁` and `64 γ² + u ≤ R₁²`. Then at every `R > 0` the
leaf `smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)` satisfies the criterion
over `R`. -/
theorem isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve {ψ : ℝ → ℝ → ℝ}
    {rₐ u₃' γ R₁ : ℝ} (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000)
    (hu₀ : -(64 * δ ^ 2) ≤ u) (hwu : 16 * w ≤ √(-u)) (hQ : ContDiff ℝ 2 Q)
    (hQ0 : EqOn Q 0 (Iic R_q))
    (hdQ : Monotone (deriv Q)) (hdQ₀ : EqOn (deriv Q) 0 (Iic R_q))
    (hdQ₁ : EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)))
    (hddQ : ∀ x ≤ C_L + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q))
    (hQ₃ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ₀ : ∀ x, 0 ≤ Q x)
    (hP : ContDiff ℝ 2 P) (hP0 : EqOn P 0 (Iic 0)) (hPm : Monotone P)
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : ContDiff ℝ 2 S) (hS0 : EqOn S 0 (Iic 0)) (hS₀ : ∀ x, 0 ≤ S x)
    (hc : w_Q ≤ c u) (hcδ : c u ≤ δ / 32) (hV₀ : 0 ≤ V u) (hV : V u ≤ 2 * w_Q + δ / 160)
    (ha : 0 ≤ a) (hR_qp : R_q ≤ R_p u) (hR_p : R_p u ≤ R_T)
    (hR_s : C_L ≤ R_s u) (hR_q : 40 * δ ≤ R_q) (hC_L : 6 * R_q ≤ C_L)
    (hC_L' : 7 * (R_T + a) / 4 + 3 * δ ≤ 13 * C_L / 8)
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hγ : (if u ≤ u₃' then δ else rₐ) < γ) (hstd : ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hδγ : δ ≤ γ) (hR₁ : 0 ≤ R₁) (hR₁γ : 64 * γ ^ 2 + u ≤ R₁ ^ 2) (hR₁q : R₁ < R_q)
    (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (cylinderProfile P S R_p R_s) u R)) R :=
  isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_eqOn_sqrt hwδ hw_Q hw_Qw hu₀ hwu hQ hQ0 hdQ
    hdQ₀ hdQ₁ hddQ hQ₃ hQ₀ hP hP0 hPm hdP hdPa hPa hddP hS hS0 hS₀ hc hcδ hV₀ hV ha hR_qp hR_p
    hR_s hR_q hC_L hC_L' (fun _ ↦ le_max_left _ _)
    (fun _ hR' ↦ max_leafOverR_eq_sqrt_of_sq_le hconv hγ hstd hδγ (hR₁.trans (le_of_lt hR'))
      (hR₁γ.trans (pow_le_pow_left₀ hR₁ (le_of_lt hR') 2))) hR₁q hR

end SymplecticGeometry

end
