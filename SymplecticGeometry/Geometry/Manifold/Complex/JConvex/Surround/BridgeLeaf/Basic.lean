/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.BridgeLeaf.StruweLineShape
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CutoffLeaf

import SymplecticGeometry.Analysis.SpecialFunctions.Log.Bounds
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SmoothedMax

/-!
# The bridge leaves

The bridge leaves of Cieliebak and Eliashberg's family of §4.6 lie between the Struwe switch leaf
`7 δ` (`SymplecticGeometry.struweSwitchLeaf`) and the leaves of
`SymplecticGeometry.exists_convexShapeFamily_struweShape`. They are built under the
Struwe/line shape `SymplecticGeometry.struweLineShape δ` of
`SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.BridgeLeaf.StruweLineShape`, with
`S = struweShape δ 4 0`.

* The standard leaf `√(64 r² + ℓ²)` is at least `8 r`
  (`SymplecticGeometry.eight_mul_le_sqrt_sixtyFour_mul_sq_add`), at most `8 r + ℓ` for
  `ℓ, r ≥ 0` (`SymplecticGeometry.sqrt_sixtyFour_mul_sq_add_le`), and has slope at most `8`
  (`SymplecticGeometry.deriv_sqrt_sixtyFour_mul_sq_add_le`).

Every bridge leaf is `SymplecticGeometry.bridgeLeaf δ η G t`, the smoothed maximum of width `η` of
a shape `G` and `r ↦ struweLineShape δ r + t`; it is `G` or the raised shape where one of them is
`η` above the other (`SymplecticGeometry.bridgeLeaf_eq_left`,
`SymplecticGeometry.bridgeLeaf_eq_right`).

* `SymplecticGeometry.isConvexShapeAt_bridgeLeaf_sqrtAddLeaf`: for `G = sqrtAddLeaf L δ ℓ` with
  `ℓ ∈ [7 δ, 15 δ / 2]` and `L` as in `isConvexShapeAt_sqrtAddLeaf`, `η = δ / 200` and
  `65 δ / 8 ≤ S δ + t`, the bridge leaf is an `i`-convex shape at every `r > δ`. Where the raised
  shape is used it is at least `G r - η`, which is at least `7 δ` up to `2 δ` and `8 r - 5 δ / 2`
  from there on; that gives the conditions of `isConvexShapeAt_struweLineShape_add`. Where the two
  pieces are within `η`, below `2 δ` the raised shape is at least `65 δ / 8` and `G` is
  `δ / 8 + ℓ + 8 w`, `w = √(r² - δ²)`, so `w ≥ δ / 40`, against slopes `8 r / w` and
  `√2 r / w` (`deriv_struweLineShape_of_lt`, `Real.one_div_sqrt_log_div_le`); from
  `2 δ` on the slopes are at most `11` and `2`.
* `SymplecticGeometry.isConvexShapeAt_bridgeLeaf_sqrt`: for the standard leaf
  `G r = √(64 r² + ℓ²)`, `0 < η ≤ δ / 200` and `3 ℓ + 30 δ ≤ S δ + t`, the bridge leaf is an
  `i`-convex shape at every `r > δ`. Where the raised shape is used it is at least `30 δ`, and there
  `8 r ≤ G r ≤ 2 r + t + δ / 8 + η`, which gives `r < 8 (t - 8 δ)`; the two pieces are
  within `η` only beyond `7 δ / 2`, where their slopes are at most `8` and `2`
  (`SymplecticGeometry.isConvexShapeAt_smoothedMax_of_imp`).
* `SymplecticGeometry.bridgeLeaf_sqrtAddLeaf_eqOn_struweSwitchLeaf`: with
  `G = sqrtAddLeaf L δ (7 δ)`, `η = δ / 200` and `t = 65 δ / 8 - S δ`, the bridge leaf is
  `struweSwitchLeaf L δ (7 δ)` on `(δ, ∞)`. Up to `7 δ / 2` the raised shape is the Struwe
  shape of that leaf, since Struwe's shapes over one cylinder differ by constants; beyond,
  both leaves are `G`, which is at least `8 r - 3 δ` there, while the raised shape is at
  most `2 r + 14 δ`.
* `SymplecticGeometry.bridgeLeaf_sqrtAddLeaf_eqOn_sqrt`: once `3 ℓ + 8 (3 + L) δ ≤ S δ + t`, the
  cutoff region `r < (2 + L) δ` of `sqrtAddLeaf L δ ℓ` lies under the raised shape, so in the
  bridge leaf of width `δ / 200` the standard leaf may replace it.
* `SymplecticGeometry.isConvexShapeAt_bridgeLeaf_of_eq_struweShape`: for a shape `G` that is a
  Struwe shape `c₀ + S` up to `9 δ / 2`, at least `ℓ ≥ 24 δ`, the standard leaf from `ℓ / 4` on,
  and of slope at most `M ≥ 8` on `[3 δ, ℓ / 4]`, the bridge leaf of width
  `η ≤ 6 δ / (2 + M)` is an `i`-convex shape at every `r > δ`, for every `t`. Up to `7 δ / 2`
  it is `G` plus a nonnegative constant; beyond, the raised shape is used only where it is at
  least `ℓ - η`, and there `r < 8 (t - 8 δ)` because `G` is at least `ℓ ≥ 4 r` or `8 r`; the
  two pieces have slopes at most `M` and `2`, and `η (M + 2) ≤ 6 δ ≤ 2 r`.
* `SymplecticGeometry.bridgeLeaf_eq_of_le`: for `t ≤ 8 δ` the raised shape, at most
  `2 r + 8 δ + δ / 8`, lies at least `η ≤ 3 δ` below such a `G`, so the bridge leaf is `G`.
* `SymplecticGeometry.bridgeLeaf_sqrt_eq`: once `3 ℓ + η ≤ S δ + t`, the raised shape lies at
  least `η` above both `G` and the standard leaf up to `ℓ / 4`, where both are at most
  `√5 ℓ ≤ 3 ℓ`, so in the bridge leaf `G` may replace the standard leaf.

The file also gives what the glued bridge family
(`SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.BridgeLeaf.Family`) needs of a
single bridge leaf: it depends smoothly on its width, height and shape
(`SymplecticGeometry.contDiffAt_bridgeLeaf`); it is Struwe's shape near the cylinder where the
raised shape starts more than the width above `G`
(`SymplecticGeometry.exists_eqOn_bridgeLeaf_struweShape`); far out it is the standard leaf
(`SymplecticGeometry.bridgeLeaf_eq_sqrt`); and for the standard leaf under a high enough raised
shape it has the Struwe slope up to `7 δ / 2` (`SymplecticGeometry.deriv_bridgeLeaf_sqrt_of_lt`)
and slope at least `2 / 3` everywhere
(`SymplecticGeometry.two_div_three_le_deriv_bridgeLeaf_sqrt`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.6, Proposition 4.27.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {δ : ℝ}

/-! ### The standard leaf -/

/-- The standard leaf `√(64 r² + ℓ²)` is at least `8 r`. -/
theorem eight_mul_le_sqrt_sixtyFour_mul_sq_add (ℓ r : ℝ) : 8 * r ≤ √(64 * r ^ 2 + ℓ ^ 2) :=
  le_sqrt_of_sq_le (by nlinarith [sq_nonneg ℓ])

/-- The slope of the standard leaf `r ↦ √(64 r² + ℓ²)` is at most `8`. -/
theorem deriv_sqrt_sixtyFour_mul_sq_add_le (ℓ r : ℝ) :
    deriv (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) r ≤ 8 :=
  (deriv_sqrt_mul_sq_add_le (by norm_num) (sq_nonneg ℓ)).trans_eq
    (by rw [show (64 : ℝ) = 8 ^ 2 by norm_num]; exact sqrt_sq (by norm_num))

/-- For `ℓ, r ≥ 0`, the standard leaf `√(64 r² + ℓ²)` is at most `8 r + ℓ`. -/
theorem sqrt_sixtyFour_mul_sq_add_le {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) :
    √(64 * r ^ 2 + ℓ ^ 2) ≤ 8 * r + ℓ :=
  (sqrt_le_left (by positivity)).2 (by nlinarith)

/-! ### The bridge leaves -/

/-- **The bridge leaf** over the cylinder of radius `δ`: the smoothed maximum, of width `η`, of a
shape `G` and the Struwe/line shape raised by `t`. Every stage of the bridge is of this form, for
its own `G`, `η` and `t`. -/
def bridgeLeaf (δ η : ℝ) (G : ℝ → ℝ) (t r : ℝ) : ℝ :=
  smoothedMax η (G r) (struweLineShape δ r + t)

theorem bridgeLeaf_def (δ η : ℝ) (G : ℝ → ℝ) (t r : ℝ) :
    bridgeLeaf δ η G t r = smoothedMax η (G r) (struweLineShape δ r + t) :=
  (rfl)

/-- For `η > 0`, the bridge leaf is `G` at a radius where the raised Struwe/line shape lies at
least `η` below `G`. -/
theorem bridgeLeaf_eq_left {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ} {t r : ℝ}
    (h : struweLineShape δ r + t + η ≤ G r) : bridgeLeaf δ η G t r = G r := by
  rw [bridgeLeaf_def]
  exact smoothedMax_eq_left hη h

/-- For `η > 0`, the bridge leaf is the raised Struwe/line shape at a radius where `G` lies at
least `η` below it. -/
theorem bridgeLeaf_eq_right {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ} {t r : ℝ}
    (h : G r + η ≤ struweLineShape δ r + t) :
    bridgeLeaf δ η G t r = struweLineShape δ r + t := by
  rw [bridgeLeaf_def]
  exact smoothedMax_eq_right hη h

/-- For `η > 0`, the bridge leaf lies above `G`. -/
theorem le_bridgeLeaf_left {η : ℝ} (hη : 0 < η) (G : ℝ → ℝ) (t r : ℝ) :
    G r ≤ bridgeLeaf δ η G t r := by
  rw [bridgeLeaf_def]
  exact (le_max_left _ _).trans (max_le_smoothedMax hη _ _)

/-- For `δ < r` and `G` differentiable at `r`, the slope of the bridge leaf at `r` is at least the
smaller of the slopes of `G` and of the Struwe/line shape there, whatever the width `η`. -/
theorem min_deriv_le_deriv_bridgeLeaf (hδ : 0 < δ) (η : ℝ) {G : ℝ → ℝ} (t : ℝ) {r : ℝ}
    (hr : δ < r) (hG : DifferentiableAt ℝ G r) :
    min (deriv G r) (deriv (struweLineShape δ) r) ≤ deriv (bridgeLeaf δ η G t) r := by
  have hP : DifferentiableAt ℝ (fun x ↦ struweLineShape δ x + t) r :=
    (((contDiffOn_struweLineShape (n := 1) hδ).contDiffAt (Ioi_mem_nhds hr)).differentiableAt
      one_ne_zero).add_const t
  have h := min_deriv_le_deriv_smoothedMax (δ := η) hG hP
  rw [deriv_add_const] at h
  rwa [show bridgeLeaf δ η G t = _ from funext (bridgeLeaf_def δ η G t)]

/-- For `δ < r` and `η > 0`, if `G` is continuous at `r` and lies more than `η` below the raised
Struwe/line shape there, then the bridge leaf has at `r` the slope of the Struwe/line shape. -/
theorem deriv_bridgeLeaf_of_lt (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ} {t r : ℝ}
    (hr : δ < r) (hG : ContinuousAt G r) (h : G r + η < struweLineShape δ r + t) :
    deriv (bridgeLeaf δ η G t) r = deriv (struweLineShape δ) r := by
  have hP : ContinuousAt (fun x ↦ struweLineShape δ x + t) r :=
    ((contDiffOn_struweLineShape (n := 0) hδ).continuousOn.continuousAt
      (Ioi_mem_nhds hr)).add continuousAt_const
  rw [show bridgeLeaf δ η G t = _ from funext (bridgeLeaf_def δ η G t)]
  exact (smoothedMax_eventuallyEq_right_of_continuousAt hη hG hP h).deriv_eq.trans
    (deriv_add_const t)

/-- For `η > 0`, the bridge leaf at `r` is `G r`, or at most `3 η / 2` above the raised
Struwe/line shape: unless `G` lies `η` above that shape, both arguments of the smoothed maximum
are below the shape plus `η`. -/
theorem bridgeLeaf_le_add_or_eq {η : ℝ} (hη : 0 < η) (G : ℝ → ℝ) (t r : ℝ) :
    bridgeLeaf δ η G t r ≤ struweLineShape δ r + t + 3 * η / 2 ∨ bridgeLeaf δ η G t r = G r := by
  rcases le_or_gt (struweLineShape δ r + t + η) (G r) with hG | hG
  · exact Or.inr (bridgeLeaf_eq_left hη hG)
  · left
    rw [bridgeLeaf_def]
    linarith [smoothedMax_le_max_add hη (G r) (struweLineShape δ r + t),
      max_le (a := G r) (b := struweLineShape δ r + t) (c := struweLineShape δ r + t + η) hG.le
        (by linarith)]

/-- For `δ > 0` and `G` of class `Cⁿ` on `(δ, ∞)`, the bridge leaf is of class `Cⁿ` on
`(δ, ∞)`. -/
theorem contDiffOn_bridgeLeaf {n : ℕ∞} (hδ : 0 < δ) (η : ℝ) {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ n G (Ioi δ)) (t : ℝ) : ContDiffOn ℝ n (bridgeLeaf δ η G t) (Ioi δ) := by
  have hS : ContDiffOn ℝ n (struweLineShape δ) (Ioi δ) := contDiffOn_struweLineShape hδ
  have h : ContDiffOn ℝ n (fun r ↦ (G r, struweLineShape δ r + t)) (Ioi δ) :=
    hG.prodMk (hS.add contDiffOn_const)
  exact (contDiff_smoothedMax η).comp_contDiffOn h

/-- **The first bridge stage.** Let `δ > 0`, `ℓ ∈ [7 δ, 15 δ / 2]` and `t ≥ 65 δ / 8 - S δ`,
where `S = struweShape δ 4 0`. Then the bridge leaf of width `δ / 200` of `sqrtAddLeaf L δ ℓ` and
the Struwe/line shape raised by `t` is an `i`-convex shape at every `r > δ` when `L` is a
cutoff scale. -/
theorem isConvexShapeAt_bridgeLeaf_sqrtAddLeaf {L ℓ t r : ℝ}
    (hL : IsCutoffScale L) (hδ : 0 < δ)
    (hℓ : ℓ ∈ Icc (7 * δ) (15 * δ / 2)) (ht : 65 * δ / 8 - struweShape δ 4 0 δ ≤ t)
    (hr : δ < r) : IsConvexShapeAt (bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ) t) r := by
  obtain ⟨hℓ₇, hℓ₁₅⟩ := hℓ
  have hL₁ := hL.one_le
  have hr₀ : 0 < r := hδ.trans hr
  have hη : (0 : ℝ) < δ / 200 := by positivity
  have hAc : ContDiffAt ℝ 2 (sqrtAddLeaf L δ ℓ) r :=
    (contDiffOn_sqrtAddLeaf L hδ.le ℓ).contDiffAt (Ioi_mem_nhds hr)
  have hPc : ContDiffAt ℝ 2 (fun x ↦ struweLineShape δ x + t) r :=
    ((contDiffOn_struweLineShape hδ).contDiffAt (Ioi_mem_nhds hr)).add
      contDiffAt_const
  set w := √(r ^ 2 - δ ^ 2)
  have hw₀ : 0 < w := sqrt_pos.2 (by nlinarith)
  -- The leaf `A = sqrtAddLeaf L δ ℓ` is at least `8 w`, and `δ / 8 + ℓ + 8 w` up to `2 δ`; from
  -- `2 δ` on, `8 w ≥ 8 r - 5 δ / 2`.
  have hA8 := eight_mul_sqrt_le_sqrtAddLeaf L hδ.le (by linarith : 0 ≤ ℓ) r
  have hA₂ : r ≤ 2 * δ → sqrtAddLeaf L δ ℓ r = 8 * w + (δ / 8 + ℓ) :=
    sqrtAddLeaf_eq_eight_mul_sqrt_add_of_le (by linarith) hδ.le
  have hw₂ : 2 * δ ≤ r → 8 * r - 5 * δ / 2 ≤ 8 * w := fun h ↦ by
    have : r - 5 * δ / 16 ≤ w := le_sqrt_of_sq_le (by nlinarith)
    linarith
  rw [show bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ) t = _ from
    funext (bridgeLeaf_def δ (δ / 200) _ t)]
  refine isConvexShapeAt_smoothedMax_of_imp hAc hPc hη
    (fun _ ↦ isConvexShapeAt_sqrtAddLeaf hL hδ ⟨by linarith, hℓ₁₅⟩ hr)
    (fun h ↦ ?_) (fun h ↦ ?_)
  · -- Where the raised Struwe/line shape is used, it is high enough to be an `i`-convex shape.
    have hs₀ : 0 ≤ √(log (r / δ)) := sqrt_nonneg _
    have hH : r ≤ 9 * δ / 2 → r * √(log (r / δ)) + 2 * δ < struweLineShape δ r + t ∧
        2 * r * √(log (r / δ)) ^ 3 + 2 * δ < struweLineShape δ r + t := fun hr₉ ↦ by
      rcases le_total r (2 * δ) with h2 | h2
      · -- Up to `2 δ`, `√(log (r / δ)) ≤ 1` and the leaf is at least `δ / 8 + ℓ ≥ 7 δ`.
        have hs : √(log (r / δ)) ≤ 1 := sqrt_log_div_le_one hδ hr₀ h2
        have h3 : √(log (r / δ)) ^ 3 ≤ 1 := pow_le_one₀ hs₀ hs
        have e₁ : r * √(log (r / δ)) ≤ r := mul_le_of_le_one_right hr₀.le hs
        have e₂ : 2 * r * √(log (r / δ)) ^ 3 ≤ 2 * r :=
          mul_le_of_le_one_right (by positivity) h3
        have := hA₂ h2
        constructor <;> nlinarith
      · -- From `2 δ` on, `√(log (r / δ)) ≤ 13 / 10` and the leaf is at least `8 r - 5 δ / 2`.
        have hs := sqrt_log_div_le_thirteen_div_ten hδ (hδ.trans hr) hr₉
        have h3 : √(log (r / δ)) ^ 3 ≤ (13 / 10) ^ 3 := pow_le_pow_left₀ hs₀ hs 3
        have e₁ : r * √(log (r / δ)) ≤ r * (13 / 10) :=
          mul_le_mul_of_nonneg_left hs hr₀.le
        have e₂ : 2 * r * √(log (r / δ)) ^ 3 ≤ 2 * r * (13 / 10) ^ 3 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have := hw₂ h2
        constructor <;> nlinarith
    refine isConvexShapeAt_struweLineShape_add hδ hr (fun hr₉ ↦ (hH hr₉).1)
      (fun hr₉ ↦ (hH hr₉).2) (fun hr₇ ↦ ?_)
    -- Beyond `7 δ / 2`, `8 r - 5 δ / 2 ≤ A ≤ 2 r + δ / 8 + t + δ / 200` makes `t` large.
    have := hw₂ (by linarith)
    have := struweLineShape_le_two_mul_add hδ hr.le
    linarith
  · -- The width condition where the two pieces are within `δ / 200` of each other.
    obtain ⟨h₁, -⟩ := abs_le.1 h
    rcases lt_or_ge r (2 * δ) with h2 | h2
    · -- Below `2 δ`, the slopes are at most `8 r / w` and `√2 r / w`, and `w ≥ δ / 40`.
      have hdA : deriv (sqrtAddLeaf L δ ℓ) r = 8 * r / w :=
        deriv_sqrtAddLeaf_of_lt (by linarith) hδ.le hr h2
      have hdP : deriv (fun x ↦ struweLineShape δ x + t) r ≤ √2 * r / w := by
        rw [deriv_add_const, deriv_struweLineShape_of_lt hδ hr (by linarith)]
        exact Real.one_div_sqrt_log_div_le hδ hr
      -- `P r ≥ S δ + t ≥ 65 δ / 8`, so `A r ≥ P r - δ / 200` gives `w ≥ δ / 40`.
      have hSr := (strictMonoOn_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0).monotoneOn
        self_mem_Ici (mem_Ici.2 hr.le) hr.le
      have hP := struweShape_le_struweLineShape hδ r
      have hwδ : δ / 40 ≤ w := by linarith [hA₂ h2.le]
      have h2' : √2 < 2 := by rw [sqrt_lt' two_pos]; norm_num
      calc δ / 200 * (deriv (sqrtAddLeaf L δ ℓ) r + deriv (fun x ↦ struweLineShape δ x + t) r)
          ≤ δ / 200 * (8 * r / w + √2 * r / w) := by rw [hdA]; gcongr
        _ = δ / 40 * ((8 + √2) / 5 * r) / w := by ring
        _ ≤ w * (2 * r) / w := by
          gcongr
          nlinarith
        _ = 2 * r := by field_simp
    · -- From `2 δ` on, the slopes are at most `11` and `2`.
      have hdA := deriv_sqrtAddLeaf_le hL hδ ⟨by linarith, hℓ₁₅⟩ h2
      have hdP : deriv (fun x ↦ struweLineShape δ x + t) r ≤ 2 := by
        rw [deriv_add_const]
        exact deriv_struweLineShape_le hδ h2
      have : δ / 200 * (deriv (sqrtAddLeaf L δ ℓ) r +
          deriv (fun x ↦ struweLineShape δ x + t) r) ≤ δ / 200 * 13 :=
        mul_le_mul_of_nonneg_left (by linarith) hη.le
      linarith

/-- **The second bridge stage.** Let `δ > 0`, `ℓ ≥ 0`, `0 < η ≤ δ / 200`, and `t` with
`3 ℓ + 30 δ ≤ S δ + t`, where `S = struweShape δ 4 0`. Then the bridge leaf of the standard leaf
`r ↦ √(64 r² + ℓ²)` and the Struwe/line shape raised by `t` is an `i`-convex shape at every
`r > δ`. -/
theorem isConvexShapeAt_bridgeLeaf_sqrt (hδ : 0 < δ) {ℓ η t r : ℝ} (hℓ : 0 ≤ ℓ)
    (hη : η ∈ Ioc 0 (δ / 200)) (ht : 3 * ℓ + 30 * δ ≤ struweShape δ 4 0 δ + t) (hr : δ < r) :
    IsConvexShapeAt (bridgeLeaf δ η (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) t) r := by
  obtain ⟨hη₀, hη₁⟩ := hη
  have hr₀ : 0 < r := hδ.trans hr
  have hQe : (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) = fun x ↦ √(64 * x ^ 2 - -ℓ ^ 2) := by
    simp only [sub_neg_eq_add]
  have hpos : 0 < 64 * r ^ 2 - -ℓ ^ 2 := by nlinarith [sq_nonneg ℓ]
  have hQc : ContDiffAt ℝ 2 (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) r := by
    rw [hQe]
    exact (by fun_prop : ContDiffAt ℝ 2 (fun x ↦ 64 * x ^ 2 - -ℓ ^ 2) r).sqrt hpos.ne'
  have hS2 : ContDiffAt ℝ 2 (struweLineShape δ) r :=
    (contDiffOn_struweLineShape hδ).contDiffAt (Ioi_mem_nhds hr)
  have hPc : ContDiffAt ℝ 2 (fun x ↦ struweLineShape δ x + t) r :=
    hS2.add contDiffAt_const
  -- The standard leaf lies between `8 r` and `8 r + ℓ`, with slope at most `8`.
  have hQ8 := eight_mul_le_sqrt_sixtyFour_mul_sq_add ℓ r
  have hQle := sqrt_sixtyFour_mul_sq_add_le hℓ hr₀.le
  have hdQ := deriv_sqrt_sixtyFour_mul_sq_add_le ℓ r
  -- The raised Struwe/line shape lies between `3 ℓ + 30 δ` and `2 r + δ / 8 + t`.
  have hSδ := (struweShape_four_zero_self_mem_Icc hδ).2
  have hSr := (strictMonoOn_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0).monotoneOn
    self_mem_Ici (mem_Ici.2 hr.le) hr.le
  have hP30 : 3 * ℓ + 30 * δ ≤ struweLineShape δ r + t := by
    linarith [struweShape_le_struweLineShape hδ r]
  have hPle : struweLineShape δ r + t ≤ 2 * r + δ / 8 + t := by
    linarith [struweLineShape_le_two_mul_add hδ hr.le]
  rw [show bridgeLeaf δ η (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) t = _ from
    funext (bridgeLeaf_def δ η _ t)]
  refine isConvexShapeAt_smoothedMax_of_imp hQc hPc hη₀ (fun _ ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_)
  · rw [show (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) = fun x ↦ √(ℓ ^ 2 + 64 * x ^ 2) from
      funext fun x ↦ by rw [add_comm]]
    exact isConvexShapeAt_sqrt (by norm_num) hr₀
  · -- Where the raised Struwe/line shape is used, it is high enough to be an `i`-convex shape.
    exact isConvexShapeAt_struweLineShape_add_of_le hδ hr (fun _ ↦ by linarith)
      (fun _ ↦ by linarith)
  · -- The two pieces are within `η` of each other only beyond `7 δ / 2`, where their slopes are
    -- at most `8` and `2`.
    have h' := (abs_le.1 h).1
    have hr₇ : 7 * δ / 2 ≤ r := by
      by_contra! hr₇
      linarith
    have hdP : deriv (fun x ↦ struweLineShape δ x + t) r ≤ 2 := by
      rw [deriv_add_const]
      exact deriv_struweLineShape_le hδ (by linarith [hr₇])
    have : η * (deriv (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) r +
        deriv (fun x ↦ struweLineShape δ x + t) r) ≤ η * 10 :=
      mul_le_mul_of_nonneg_left (by linarith) hη₀.le
    linarith

/-- **The first bridge stage starts at the Struwe switch leaf `7 δ`.** For `δ > 0`, with
`S = struweShape δ 4 0` and `t₀ = 65 δ / 8 - S δ`, the bridge leaf of width `δ / 200` of
`sqrtAddLeaf L δ (7 δ)` and the Struwe/line shape raised by `t₀` is
`struweSwitchLeaf L δ (7 δ)` on `(δ, ∞)`. -/
theorem bridgeLeaf_sqrtAddLeaf_eqOn_struweSwitchLeaf (L : ℝ) (hδ : 0 < δ) :
    EqOn (bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ (7 * δ)) (65 * δ / 8 - struweShape δ 4 0 δ))
      (struweSwitchLeaf L δ (7 * δ)) (Ioi δ) := by
  intro r hr
  rw [mem_Ioi] at hr
  rcases le_or_gt r (7 * δ / 2) with hr₇ | hr₇
  · -- Up to `7 δ / 2` the raised shape is the Struwe shape of `struweSwitchLeaf L δ (7 δ)`.
    have hT : struweLineShape δ r + (65 * δ / 8 - struweShape δ 4 0 δ) =
        struweShape δ 1 (2 * (7 * δ) - 47 * δ / 8) r := by
      rw [struweLineShape_eq_struweShape hδ ⟨hr.le, hr₇⟩,
        struweShape_eq_struweShape_apply_mul hδ (by norm_num) le_rfl 0 hr.le, one_mul,
        add_comm, ← struweShape_add]
      congr 1
      ring
    rw [bridgeLeaf_def, struweSwitchLeaf_of_lt (by linarith), hT]
    congr 1
    ring
  · -- Beyond `7 δ / 2` both leaves are `sqrtAddLeaf L δ (7 δ)`.
    have hA := eight_mul_sqrt_le_sqrtAddLeaf L hδ.le (by positivity : (0 : ℝ) ≤ 7 * δ) r
    have hs : r - 3 * δ / 8 ≤ √(r ^ 2 - δ ^ 2) := le_sqrt_of_sq_le (by nlinarith)
    have hP := struweLineShape_le_two_mul_add hδ hr.le
    have hSδ := (struweShape_four_zero_self_mem_Icc hδ).1
    have h30 : √30 ≤ 23 / 4 := by rw [sqrt_le_left (by norm_num)]; norm_num
    rw [struweSwitchLeaf_of_two_mul_le L hδ ⟨by positivity, le_rfl⟩ (by linarith)]
    exact bridgeLeaf_eq_left (by positivity) (by nlinarith)

/-- **A high enough raised shape hides the cutoff region of `sqrtAddLeaf`.** Let `L, δ > 0`,
`ℓ ≥ 0` and `t` with `3 ℓ + 8 (3 + L) δ ≤ S δ + t`, where `S = struweShape δ 4 0`. Then on
`(δ, ∞)` the bridge leaf of width `δ / 200` of `sqrtAddLeaf L δ ℓ` and the Struwe/line shape
raised by `t` is the bridge leaf of the standard leaf `r ↦ √(64 r² + ℓ²)`. -/
theorem bridgeLeaf_sqrtAddLeaf_eqOn_sqrt {L : ℝ} (hL : 0 < L) (hδ : 0 < δ) {ℓ t : ℝ} (hℓ : 0 ≤ ℓ)
    (ht : 3 * ℓ + 8 * (3 + L) * δ ≤ struweShape δ 4 0 δ + t) :
    EqOn (bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ) t)
      (bridgeLeaf δ (δ / 200) (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) t) (Ioi δ) := by
  intro r hr
  rw [mem_Ioi] at hr
  rcases le_or_gt ((2 + L) * δ) r with hrL | hrL
  · -- From `(2 + L) δ` on, `sqrtAddLeaf L δ ℓ` is the standard leaf.
    rw [bridgeLeaf_def, bridgeLeaf_def, sqrtAddLeaf_of_ge hL hδ hrL]
  · -- Below `(2 + L) δ`, both shapes lie more than `δ / 200` below the raised shape.
    have hSr := (strictMonoOn_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0).monotoneOn
      self_mem_Ici (mem_Ici.2 hr.le) hr.le
    have hP := struweShape_le_struweLineShape hδ r
    have hA := sqrtAddLeaf_le L hδ.le hℓ (hδ.trans hr).le
    have hQ := sqrt_sixtyFour_mul_sq_add_le hℓ (hδ.trans hr).le
    rw [bridgeLeaf_eq_right (by positivity) (by nlinarith),
      bridgeLeaf_eq_right (by positivity) (by nlinarith)]

/-- **The last bridge stage.** Let `δ > 0`, `ℓ ≥ 24 δ`, `M ≥ 8`, and let `G` be `C²` on
`(δ, ∞)` and an `i`-convex shape at every `r > δ`, with `G = c₀ + S` on `(δ, 9 δ / 2]`, where
`S = struweShape δ 4 0`, `G ≥ ℓ` on `(δ, ∞)`, `G r = √(64 r² + ℓ²)` for `r ≥ ℓ / 4`, and
`|G'| ≤ M` on `[3 δ, ℓ / 4]`. Then for `0 < η ≤ 6 δ / (2 + M)` and every `t`, the bridge leaf of
width `η` of `G` and the Struwe/line shape raised by `t` is an `i`-convex shape at every
`r > δ`. -/
theorem isConvexShapeAt_bridgeLeaf_of_eq_struweShape (hδ : 0 < δ) {ℓ M c₀ η t r : ℝ}
    {G : ℝ → ℝ} (hℓ : 24 * δ ≤ ℓ) (hM : 8 ≤ M) (hGc : ∀ r, δ < r → IsConvexShapeAt G r)
    (hG2 : ContDiffOn ℝ 2 G (Ioi δ))
    (hGS : ∀ r ∈ Ioc δ (9 * δ / 2), G r = c₀ + struweShape δ 4 0 r)
    (hGℓ : ∀ r, δ < r → ℓ ≤ G r) (hGs : ∀ r, ℓ / 4 ≤ r → G r = √(64 * r ^ 2 + ℓ ^ 2))
    (hGd : ∀ r ∈ Icc (3 * δ) (ℓ / 4), |deriv G r| ≤ M) (hη : η ∈ Ioc 0 (6 * δ / (2 + M)))
    (hr : δ < r) : IsConvexShapeAt (bridgeLeaf δ η G t) r := by
  obtain ⟨hη₀, hη₁⟩ := hη
  have hη6 : η * (2 + M) ≤ 6 * δ := (le_div_iff₀ (by linarith)).1 hη₁
  have hηδ : η ≤ 3 * δ / 5 := by nlinarith
  rcases lt_or_ge r (7 * δ / 2) with hr₇ | hr₇
  · -- Up to `7 δ / 2` both pieces are Struwe's shape plus constants, so the leaf is `G` plus the
    -- constant `smoothedMax η c₀ t - c₀ ≥ 0`.
    have hc : 0 ≤ smoothedMax η c₀ t - c₀ := by
      linarith [le_max_left c₀ t, max_le_smoothedMax hη₀ c₀ t]
    refine ((hGc r hr).add_const hc).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr hr₇] with x hx
    rw [bridgeLeaf_def, struweLineShape_eq_struweShape hδ ⟨hx.1.le, hx.2.le⟩,
      hGS x ⟨hx.1, by linarith [hx.2]⟩, add_comm (struweShape δ 4 0 x) t,
      smoothedMax_add_add_right]
    ring
  have hG2r : ContDiffAt ℝ 2 G r := hG2.contDiffAt (Ioi_mem_nhds hr)
  have hPc : ContDiffAt ℝ 2 (fun x ↦ struweLineShape δ x + t) r :=
    ((contDiffOn_struweLineShape hδ).contDiffAt (Ioi_mem_nhds hr)).add
      contDiffAt_const
  -- Beyond `ℓ / 4`, `G` is the standard leaf: at least `8 r`, with slope at most `8`.
  have hG8 : ℓ / 4 ≤ r → 8 * r ≤ G r := fun h ↦
    (hGs r h).symm ▸ eight_mul_le_sqrt_sixtyFour_mul_sq_add ℓ r
  have hdG : deriv G r ≤ M := by
    rcases le_or_gt r (ℓ / 4) with h | h
    · exact (le_abs_self _).trans (hGd r ⟨by linarith, h⟩)
    · have e : G =ᶠ[𝓝 r] fun x ↦ √(64 * x ^ 2 + ℓ ^ 2) := by
        filter_upwards [Ioi_mem_nhds h] with x hx using hGs x hx.le
      rw [e.deriv_eq]
      exact (deriv_sqrt_sixtyFour_mul_sq_add_le ℓ r).trans hM
  have hP := struweLineShape_le_two_mul_add hδ hr.le
  rw [show bridgeLeaf δ η G t = _ from funext (bridgeLeaf_def δ η G t)]
  refine isConvexShapeAt_smoothedMax_of_imp hG2r hPc hη₀ (fun _ ↦ hGc r hr) (fun h ↦ ?_)
    (fun _ ↦ ?_)
  · -- Where the raised Struwe/line shape is used, it is at least `ℓ - η ≥ 22 δ`, which gives the
    -- conditions of `isConvexShapeAt_struweLineShape_add_of_le`.
    have hGr := hGℓ r hr
    refine isConvexShapeAt_struweLineShape_add_of_le hδ hr (fun _ ↦ by linarith) (fun _ ↦ ?_)
    -- Below `ℓ / 4`, `G ≥ ℓ ≥ 4 r`; beyond, `G ≥ 8 r`.
    rcases le_or_gt r (ℓ / 4) with h4 | h4
    · linarith
    · linarith [hG8 h4.le]
  · -- Where the two pieces are within `η`, `r ≥ 7 δ / 2` and the slopes are at most `M` and `2`.
    have hdP : deriv (fun x ↦ struweLineShape δ x + t) r ≤ 2 := by
      rw [deriv_add_const]
      exact deriv_struweLineShape_le hδ (by linarith)
    have : η * (deriv G r + deriv (fun x ↦ struweLineShape δ x + t) r) ≤ η * (M + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hη₀.le
    linarith

/-- **The last bridge stage ends at `G`.** Let `δ > 0`, `ℓ ≥ 24 δ`, `0 < η ≤ 3 δ` and
`t ≤ 8 δ`, and let `G ≥ ℓ` on `(δ, ∞)` with `G r = √(64 r² + ℓ²)` for `r ≥ ℓ / 4`. Then at every
`r > δ` the bridge leaf of width `η` of `G` and the Struwe/line shape raised by `t` is `G r`. -/
theorem bridgeLeaf_eq_of_le (hδ : 0 < δ) {ℓ η t r : ℝ} {G : ℝ → ℝ} (hℓ : 24 * δ ≤ ℓ)
    (hη : η ∈ Ioc 0 (3 * δ)) (ht : t ≤ 8 * δ) (hGℓ : ∀ r, δ < r → ℓ ≤ G r)
    (hGs : ∀ r, ℓ / 4 ≤ r → G r = √(64 * r ^ 2 + ℓ ^ 2)) (hr : δ < r) :
    bridgeLeaf δ η G t r = G r := by
  -- The raised Struwe/line shape is at most `2 r + 8 δ + δ / 8`, while `G ≥ ℓ ≥ 4 r` below
  -- `ℓ / 4` and `G ≥ 8 r` beyond.
  have hP := struweLineShape_le_two_mul_add hδ hr.le
  refine bridgeLeaf_eq_left hη.1 ?_
  rcases le_or_gt r (ℓ / 4) with h4 | h4
  · linarith [hGℓ r hr, hη.2]
  · linarith [hη.2, (hGs r h4.le).symm ▸ eight_mul_le_sqrt_sixtyFour_mul_sq_add ℓ r]

/-- **A high enough raised shape hides where `G` differs from the standard leaf.** Let `δ, η > 0`,
let `G` be an `i`-convex shape at every `r > δ`, with
`G r = √(64 r² + ℓ²)` for `r ≥ ℓ / 4`, and let `3 ℓ + η ≤ S δ + t`, where
`S = struweShape δ 4 0`. Then at every `r > δ` the bridge leaves of width `η` of the standard
leaf `r ↦ √(64 r² + ℓ²)` and of `G`, with the Struwe/line shape raised by `t`, agree. -/
theorem bridgeLeaf_sqrt_eq (hδ : 0 < δ) {ℓ η t r : ℝ} {G : ℝ → ℝ} (hη : 0 < η)
    (hGc : ∀ r, δ < r → IsConvexShapeAt G r) (hGs : ∀ r, ℓ / 4 ≤ r → G r = √(64 * r ^ 2 + ℓ ^ 2))
    (ht : 3 * ℓ + η ≤ struweShape δ 4 0 δ + t) (hr : δ < r) :
    bridgeLeaf δ η (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) t r = bridgeLeaf δ η G t r := by
  rcases le_or_gt (ℓ / 4) r with h4 | h4
  · rw [bridgeLeaf_def, bridgeLeaf_def, hGs r h4]
  -- Below `ℓ / 4`, both shapes are at most `√(64 (ℓ / 4)² + ℓ²) = √5 ℓ ≤ 3 ℓ`, as `G` is
  -- increasing, while the raised Struwe/line shape is at least `S δ + t`.
  have hℓ : 0 ≤ ℓ := by linarith
  have h5 : √(64 * (ℓ / 4) ^ 2 + ℓ ^ 2) ≤ 3 * ℓ :=
    (sqrt_le_left (by positivity)).2 (by nlinarith)
  -- `G` is differentiable, hence continuous, on `(δ, ∞)`, since its slope there is positive.
  have hG : ContinuousOn G (Ici r) := fun x hx ↦
    (differentiableAt_of_deriv_ne_zero (hGc x (hr.trans_le hx)).deriv_pos.ne').continuousAt
      |>.continuousWithinAt
  have hGr : G r ≤ 3 * ℓ := by
    have := (strictMonoOn_Ici_of_isConvexShapeAt hG fun x hx ↦ hGc x (hr.trans hx)).monotoneOn
      self_mem_Ici (mem_Ici.2 h4.le) h4.le
    rw [hGs _ le_rfl] at this
    linarith
  have hQr : √(64 * r ^ 2 + ℓ ^ 2) ≤ 3 * ℓ :=
    (sqrt_le_sqrt (by nlinarith [hδ.trans hr])).trans h5
  have hSr := (strictMonoOn_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0).monotoneOn
    self_mem_Ici (mem_Ici.2 hr.le) hr.le
  have hP := struweShape_le_struweLineShape hδ r
  rw [bridgeLeaf_eq_right hη (by linarith), bridgeLeaf_eq_right hη (by linarith)]

/-! ### Smoothness, the far part and the slopes of bridge leaves -/

/-- **Bridge leaves depend smoothly on their parameters.** Let `δ > 0`, and let the width `η`,
the height `t` and the shapes `G ℓ` depend on a parameter `ℓ`, with `η` and `t` smooth at `p.1`,
`η p.1 ≠ 0`, and `(ℓ, r) ↦ G ℓ r` smooth at `p`. If `δ < p.2`, then
`(ℓ, r) ↦ bridgeLeaf δ (η ℓ) (G ℓ) (t ℓ) r` is smooth at `p`. -/
theorem contDiffAt_bridgeLeaf (hδ : 0 < δ) {η t : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hη : ContDiffAt ℝ ∞ η p.1) (hη₀ : η p.1 ≠ 0) (hG : ContDiffAt ℝ ∞ (Function.uncurry G) p)
    (ht : ContDiffAt ℝ ∞ t p.1) (hp : δ < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ bridgeLeaf δ (η q.1) (G q.1) (t q.1) q.2) p := by
  have he : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ η q.1) p := hη.comp p contDiffAt_fst
  have hP : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ struweLineShape δ q.2 + t q.1) p :=
    (((contDiffOn_struweLineShape hδ).contDiffAt (Ioi_mem_nhds hp)).comp p contDiffAt_snd).add
      (ht.comp p contDiffAt_fst)
  simp only [bridgeLeaf_def]
  rw [Function.uncurry_def] at hG
  exact contDiffAt_smoothedMax he hη₀ hG hP

/-- **A bridge leaf is Struwe's shape near the cylinder** where the raised Struwe/line shape
starts above `G`. Let `δ, η > 0`, let `G` be continuous at `δ` within `[δ, ∞)`, and let
`G δ + η < S δ + t`, where `S = struweShape δ 4 0`. Then for some `u > δ` the bridge leaf of
width `η` of `G` and the Struwe/line shape raised by `t` is `struweShape δ 4 t` on `[δ, u)`. -/
theorem exists_eqOn_bridgeLeaf_struweShape (hδ : 0 < δ) {η t : ℝ} {G : ℝ → ℝ} (hη : 0 < η)
    (hG : ContinuousWithinAt G (Ici δ) δ) (h : G δ + η < struweShape δ 4 0 δ + t) :
    ∃ u, δ < u ∧ EqOn (bridgeLeaf δ η G t) (struweShape δ 4 t) (Ico δ u) := by
  obtain ⟨u, hu, hS'⟩ := exists_eqOn_smoothedMax_right (g := fun r ↦ struweShape δ 4 0 r + t) hη
    hG ((continuousOn_struweShape hδ (by norm_num) 0 δ self_mem_Ici).add continuousWithinAt_const)
    h
  refine ⟨min u (7 * δ / 2), lt_min hu (by linarith), fun r hr ↦ ?_⟩
  have hS := struweLineShape_eq_struweShape hδ ⟨hr.1, (hr.2.trans_le (min_le_right _ _)).le⟩
  rw [bridgeLeaf_def, hS]
  refine (hS' ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩).trans ?_
  beta_reduce
  rw [add_comm, ← struweShape_add, add_zero]

/-- **Far out a bridge leaf is the standard leaf.** Let `δ > 0`, `0 < η ≤ δ`, `r ≥ δ` and
`t + 2 δ ≤ 6 r`. If `G r = √(64 r² + ℓ²)`, then the bridge leaf of width `η` of `G` and the
Struwe/line shape raised by `t` is `√(64 r² + ℓ²)` at `r`: the raised shape, at most
`2 r + δ / 8 + t`, lies at least `η` below `8 r`. -/
theorem bridgeLeaf_eq_sqrt (hδ : 0 < δ) {ℓ η t r : ℝ} {G : ℝ → ℝ} (hη : η ∈ Ioc 0 δ)
    (hr : δ ≤ r) (ht : t + 2 * δ ≤ 6 * r) (hG : G r = √(64 * r ^ 2 + ℓ ^ 2)) :
    bridgeLeaf δ η G t r = √(64 * r ^ 2 + ℓ ^ 2) := by
  have hP := struweLineShape_le_two_mul_add hδ hr
  have h8 := eight_mul_le_sqrt_sixtyFour_mul_sq_add ℓ r
  rw [bridgeLeaf_eq_left hη.1 (by rw [hG]; linarith [hη.2]), hG]

/-- For `δ > 0`, `ℓ ≥ 0`, `0 < η ≤ δ`, `ℓ + 35 δ ≤ t` and `r ∈ (δ, 7 δ / 2)`, the bridge leaf
of width `η` of the standard leaf has at `r` the Struwe slope `1 / √(log (r / δ))`: the standard
leaf, at most `8 r + ℓ`, lies more than `η` below the raised shape, at least `2 r - 8 δ + t`. -/
theorem deriv_bridgeLeaf_sqrt_of_lt (hδ : 0 < δ) {ℓ η t r : ℝ} (hℓ : 0 ≤ ℓ)
    (hη : η ∈ Ioc 0 δ) (ht : ℓ + 35 * δ ≤ t) (hr : δ < r) (hr₇ : r < 7 * δ / 2) :
    deriv (bridgeLeaf δ η (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) t) r = 1 / √(log (r / δ)) := by
  have hs := sqrt_sixtyFour_mul_sq_add_le hℓ (hδ.trans hr).le
  rw [deriv_bridgeLeaf_of_lt hδ hη.1 hr (by fun_prop) ?_, deriv_struweLineShape_of_lt hδ hr hr₇]
  linarith [two_mul_sub_le_struweLineShape hδ r, hη.2]

/-- For `δ > 0`, `ℓ ≥ 0`, `0 < η ≤ δ` and `6 ℓ + 9 δ ≤ t`, the slope of the bridge leaf of width
`η` of the standard leaf is at least `2 / 3` at every `r > δ`: where the standard leaf is not `η`
below the raised shape, `6 r ≥ 5 ℓ` and its slope `64 r / √(64 r² + ℓ²)` is at least `2 / 3`. -/
theorem two_div_three_le_deriv_bridgeLeaf_sqrt (hδ : 0 < δ) {ℓ η t r : ℝ} (hℓ : 0 ≤ ℓ)
    (hη : η ∈ Ioc 0 δ) (ht : 6 * ℓ + 9 * δ ≤ t) (hr : δ < r) :
    2 / 3 ≤ deriv (bridgeLeaf δ η (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) t) r := by
  have hP := two_div_three_le_deriv_struweLineShape hδ hr
  rcases lt_or_ge (√(64 * r ^ 2 + ℓ ^ 2) + η) (struweLineShape δ r + t) with h | h
  · rwa [deriv_bridgeLeaf_of_lt hδ hη.1 hr (by fun_prop) h]
  have hpos : 0 < 64 * r ^ 2 + ℓ ^ 2 := by nlinarith
  have hd := hasDerivAt_sqrt_sub (a := 64) (c := -ℓ ^ 2) (r := r)
    (by rw [sub_neg_eq_add]; exact hpos.ne')
  simp only [sub_neg_eq_add] at hd
  refine le_trans (le_min ?_ hP) (min_deriv_le_deriv_bridgeLeaf hδ η t hr hd.differentiableAt)
  have hs := sqrt_sixtyFour_mul_sq_add_le hℓ (hδ.trans hr).le
  rw [hd.deriv, le_div_iff₀ (sqrt_pos.2 hpos)]
  linarith [two_mul_sub_le_struweLineShape hδ r, hη.2]



end SymplecticGeometry

end
