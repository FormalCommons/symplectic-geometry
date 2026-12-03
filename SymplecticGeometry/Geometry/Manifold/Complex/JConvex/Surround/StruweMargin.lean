/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape

/-!
# The margin of Struwe's shape

Quantitative forms of `SymplecticGeometry.isConvexShapeAt_struweShape_of_lt` and
`SymplecticGeometry.isConvexShapeAt_struweShape_of_le_of_mem_Ioc`: lower bounds on the margin
`SymplecticGeometry.IsShapeLevelMarginAt` of the leaf `shapeGraph (struweShape δ K c)` of
Struwe's shape.

* `SymplecticGeometry.isShapeLevelMarginAt_struweShape_of_le`: at `r > δ`, with
  `χ = struweShape δ K c` and `L = log (r / δ)`, the margin `ε` holds at `(χ r ², r ²)` once
  `r √L ≤ (1 - 2 ε) χ r` and `2 r √L³ ≤ (1 - 4 ε (1 + L)) χ r`. It is
  `SymplecticGeometry.isShapeLevelMarginAt_shapeGraph_iff` with the slope `χ' = 1 / √L` and
  Struwe's equation `χ'' = -χ'³ / (2 r)`: the first condition is the first inequality of that
  iff multiplied by `r √L χ r`, the second is the second one multiplied by `2 r √L³ χ r`, as
  `1 / χ' ^ 2 = L`.
* `SymplecticGeometry.isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc`: if the value of
  Struwe's shape at `δ` is at least `m`, with `4 R √(log (R / δ)) ≤ 3 m` and
  `4 R √(log (R / δ))³ ≤ m`, then the margin `1 / (8 (1 + log (R / δ)))` holds at every point
  of the leaf over `(δ, R]`. This `ε` has `2 ε ≤ 1 / 4` and `4 ε (1 + L) ≤ 1 / 2` for
  `L ≤ log (R / δ)`, and the shape is strictly increasing, so the pointwise form applies.

This is the margin of Cieliebak and Eliashberg's Lemma 4.31, in the sense of their
Proposition 4.30, for a single Struwe shape.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemma 4.31 and Proposition 4.30
-/

public section

namespace SymplecticGeometry

open Real Set

variable {δ K : ℝ}

/-- **The margin of Struwe's shape at a point.** For `0 < δ < r`, `1 ≤ K` and
`χ = struweShape δ K c` with `0 < χ r`, writing `L = log (r / δ)`: if `r √L ≤ (1 - 2 ε) χ r`
and `2 r √L³ ≤ (1 - 4 ε (1 + L)) χ r`, then the leaf `shapeGraph χ` has the margin `ε` at
`(χ r ², r ²)`. -/
theorem isShapeLevelMarginAt_struweShape_of_le (hδ : 0 < δ) (hK : 1 ≤ K) {c ε r : ℝ}
    (hr : δ < r) (hχ : 0 < struweShape δ K c r)
    (h₁ : r * √(log (r / δ)) ≤ (1 - 2 * ε) * struweShape δ K c r)
    (h₂ : 2 * r * √(log (r / δ)) ^ 3 ≤
      (1 - 4 * ε * (1 + log (r / δ))) * struweShape δ K c r) :
    IsShapeLevelMarginAt ε (shapeGraph (struweShape δ K c)) (struweShape δ K c r ^ 2, r ^ 2) := by
  have hr₀ : 0 < r := hδ.trans hr
  have hL : 0 < log (r / δ) := log_pos ((one_lt_div hδ).2 hr)
  have hcd : ContDiffAt ℝ 2 (struweShape δ K c) r :=
    (contDiffOn_struweShape (n := 2) hδ hK c).contDiffAt (Ioi_mem_nhds hr)
  have hd : 0 < deriv (struweShape δ K c) r := by
    rw [deriv_struweShape hδ hK c hr]
    exact one_div_pos.2 (sqrt_pos.2 hL)
  rw [isShapeLevelMarginAt_shapeGraph_iff hcd hr₀ hχ hd, deriv_struweShape hδ hK c hr,
    iteratedDeriv_two_struweShape hδ hK c hr]
  replace h₂ : 2 * r * √(log (r / δ)) ^ 3 ≤
      (1 - 4 * ε * (1 + √(log (r / δ)) ^ 2)) * struweShape δ K c r := by
    rwa [sq_sqrt hL.le]
  have ht₀ : 0 < √(log (r / δ)) := sqrt_pos.2 hL
  generalize √(log (r / δ)) = t at ht₀ h₁ h₂ ⊢
  generalize struweShape δ K c r = X at hχ h₁ h₂ ⊢
  constructor
  · have e : 1 / t / r - 1 / X - 2 * ε * (1 / t) / r = ((1 - 2 * ε) * X - r * t) / (r * t * X) := by
      field_simp
      ring
    rw [← sub_nonneg, e]
    exact div_nonneg (by linarith) (by positivity)
  · have e : -(1 / t) ^ 3 / (2 * r) + (1 / t) ^ 3 / r - 1 / X -
        2 * ε * ((1 / t) ^ 3 + 1 / t) / r =
        ((1 - 4 * ε * (1 + t ^ 2)) * X - 2 * r * t ^ 3) / (2 * r * t ^ 3 * X) := by
      field_simp
      ring
    rw [← sub_nonneg, e]
    exact div_nonneg (by linarith) (by positivity)

/-- **The margin of Struwe's shape on an interval.** For `0 < δ` and `1 ≤ K`, if the value of
`χ = struweShape δ K c` at `δ` is at least `m`, `4 R √(log (R / δ)) ≤ 3 m` and
`4 R √(log (R / δ))³ ≤ m`, then at every `r ∈ (δ, R]` the leaf `shapeGraph χ` has the margin
`1 / (8 (1 + log (R / δ)))` at `(χ r ², r ²)`. -/
theorem isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc (hδ : 0 < δ) (hK : 1 ≤ K)
    {c m R r : ℝ} (h : m ≤ struweShape δ K c δ) (h₁ : 4 * R * √(log (R / δ)) ≤ 3 * m)
    (h₂ : 4 * R * √(log (R / δ)) ^ 3 ≤ m) (hr : r ∈ Ioc δ R) :
    IsShapeLevelMarginAt (1 / (8 * (1 + log (R / δ)))) (shapeGraph (struweShape δ K c))
      (struweShape δ K c r ^ 2, r ^ 2) := by
  have hS : m < struweShape δ K c r := h.trans_lt (strictMonoOn_struweShape hδ hK _
    (mem_Ici.2 le_rfl) (mem_Ici.2 hr.1.le) hr.1)
  have hr₀ : 0 < r := hδ.trans hr.1
  have hR : 0 ≤ R := hr₀.le.trans hr.2
  have hL : 0 ≤ log (r / δ) := log_nonneg ((one_le_div hδ).2 hr.1.le)
  have hLR : log (r / δ) ≤ log (R / δ) :=
    log_le_log (div_pos hr₀ hδ) (div_le_div_of_nonneg_right hr.2 hδ.le)
  have ht₀ : 0 ≤ √(log (r / δ)) := sqrt_nonneg _
  have ht : √(log (r / δ)) ≤ √(log (R / δ)) := sqrt_le_sqrt hLR
  have hm : 0 ≤ m := le_trans (by positivity) h₂
  have hχ : 0 < struweShape δ K c r := hm.trans_lt hS
  set ε := 1 / (8 * (1 + log (R / δ)))
  have hΛ : 0 < 1 + log (R / δ) := by linarith
  have hε₀ : 0 ≤ ε := div_nonneg zero_le_one (by positivity)
  have hεΛ : ε * (8 * (1 + log (R / δ))) = 1 := one_div_mul_cancel (by positivity)
  have hε₂ : 4 * ε * (1 + log (r / δ)) ≤ 1 / 2 := by nlinarith
  refine isShapeLevelMarginAt_struweShape_of_le hδ hK hr.1 hχ ?_ ?_
  · nlinarith [mul_le_mul hr.2 ht ht₀ hR]
  · nlinarith [mul_le_mul hr.2 (pow_le_pow_left₀ ht₀ ht 3) (by positivity) hR]

end SymplecticGeometry

end
