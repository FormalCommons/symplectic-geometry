/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Real.Sqrt

/-!
# The continuation of the top leaf past `u = 1`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), which the book does not
have. The family of leaves indexed by `u ≤ 1` ends with a top leaf `χ₁`, standard
(`√(64 r² + 1)`) far out; it is continued to heights `u` past `1` by
`SymplecticGeometry.leafContinuation`:

  `leafContinuation χ₁ u r = χ₁ r + √(64 r² + u) - √(64 r² + 1)`.

Everything here holds for a general function `χ₁`.

* `SymplecticGeometry.contDiffOn_leafContinuation`: if `χ₁` is `Cⁿ` on `s`, the continuation is
  `Cⁿ` in `(u, r)` on `Ioi 0 ×ˢ s`; `SymplecticGeometry.leafContinuation_one`: its leaf `1`
  is `χ₁`.
* `SymplecticGeometry.leafContinuation_of_eq`: where `χ₁` is standard, so is each leaf.
* `SymplecticGeometry.hasDerivAt_leafContinuation_param`,
  `SymplecticGeometry.strictMonoOn_leafContinuation_param` and
  `SymplecticGeometry.lt_leafContinuation`: the leaves rise strictly with `u`, at the rate
  `1 / (2 √(64 r² + u))`, and lie above `χ₁` for `u > 1`.
* `SymplecticGeometry.abs_leafContinuation_sub_le`,
  `SymplecticGeometry.abs_deriv_leafContinuation_sub_le` and
  `SymplecticGeometry.abs_iteratedDeriv_two_leafContinuation_sub_le`: for `0 ≤ u` and `0 < r`,
  the leaf `u` differs from `χ₁` at `r` by at most `|u - 1|` in value, `|u - 1| / (16 r²)` in
  slope and `|u - 1| / (8 r³)` in second derivative, from the estimate
  `Real.abs_sqrt_sub_sqrt_div_mul_le`. The constants are explicit, since
  the slope bounds of `exists_shapeFoliation_cylinder` have little margin.
* `SymplecticGeometry.exists_forall_isConvexShapeAt_leafContinuation`: if `χ₁` is `C²` and a convex
  shape at each point of `Icc r₁ r₂`, every leaf with `u` close enough to `1` is a convex shape
  there, by `SymplecticGeometry.exists_forall_isConvexShapeAt_of_abs_sub_lt`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.25 and §4.6.
-/

public section

namespace SymplecticGeometry

open Set Filter Topology Real

variable {χ₁ : ℝ → ℝ} {u r : ℝ}

/-- The **continuation of the leaf `χ₁` to the height `u`**: `χ₁ r + √(64 r² + u) - √(64 r² + 1)`.
It is `χ₁` at `u = 1`, and the standard leaf `√(64 r² + u)` wherever `χ₁` is the standard leaf
`√(64 r² + 1)`. -/
noncomputable def leafContinuation (χ₁ : ℝ → ℝ) (u r : ℝ) : ℝ :=
  χ₁ r + √(64 * r ^ 2 + u) - √(64 * r ^ 2 + 1)

theorem leafContinuation_def (χ₁ : ℝ → ℝ) (u r : ℝ) :
    leafContinuation χ₁ u r = χ₁ r + √(64 * r ^ 2 + u) - √(64 * r ^ 2 + 1) :=
  (rfl)

theorem leafContinuation_eq_fun (χ₁ : ℝ → ℝ) (u : ℝ) :
    leafContinuation χ₁ u = fun r ↦ χ₁ r + √(64 * r ^ 2 + u) - √(64 * r ^ 2 + 1) :=
  funext (leafContinuation_def χ₁ u)

/-- The leaf `1` of the continuation is `χ₁`. -/
@[simp]
theorem leafContinuation_one (χ₁ : ℝ → ℝ) : leafContinuation χ₁ 1 = χ₁ := by
  ext r
  simp [leafContinuation_def]

/-- Where `χ₁` is the standard leaf `√(64 r² + 1)`, the leaf `u` of the continuation is the
standard leaf `√(64 r² + u)`. -/
theorem leafContinuation_of_eq (h : χ₁ r = √(64 * r ^ 2 + 1)) (u : ℝ) :
    leafContinuation χ₁ u r = √(64 * r ^ 2 + u) := by
  rw [leafContinuation_def, h]
  ring

/-- If `χ₁` is `Cⁿ` on `s`, the continuation is `Cⁿ` in `(u, r)` on `Ioi 0 ×ˢ s`. -/
theorem contDiffOn_leafContinuation {n : WithTop ℕ∞} {s : Set ℝ} (hχ : ContDiffOn ℝ n χ₁ s) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ leafContinuation χ₁ p.1 p.2) (Ioi 0 ×ˢ s) := by
  simp only [leafContinuation_def]
  refine ((hχ.comp contDiffOn_snd fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ s) ↦ hp.2).add ?_).sub ?_
  · refine fun p hp ↦ ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.sqrt (by fun_prop) ?_
    have : 0 < p.1 := hp.1
    positivity
  · exact fun p _ ↦ ContDiffAt.contDiffWithinAt <| ContDiffAt.sqrt (by fun_prop) (by positivity)

/-- The derivative of the continuation in the height `u`, where `64 r² + u ≠ 0`: it is
`1 / (2 √(64 r² + u))`. -/
theorem hasDerivAt_leafContinuation_param (h : 64 * r ^ 2 + u ≠ 0) :
    HasDerivAt (fun u ↦ leafContinuation χ₁ u r) (1 / (2 * √(64 * r ^ 2 + u))) u := by
  simp only [leafContinuation_def]
  have := (((hasDerivAt_id u).const_add (64 * r ^ 2)).sqrt h).const_add (χ₁ r)
  simpa using this.sub_const (√(64 * r ^ 2 + 1))

/-- The continuation rises strictly with the height `u`, for `-64 r² ≤ u`. -/
theorem strictMonoOn_leafContinuation_param (χ₁ : ℝ → ℝ) (r : ℝ) :
    StrictMonoOn (fun u ↦ leafContinuation χ₁ u r) (Ici (-(64 * r ^ 2))) := by
  intro u (hu : -(64 * r ^ 2) ≤ u) v _ huv
  simp only [leafContinuation_def]
  gcongr
  linarith

/-- For `u > 1`, the leaf `u` of the continuation lies strictly above `χ₁`. -/
theorem lt_leafContinuation (hu : 1 < u) : χ₁ r < leafContinuation χ₁ u r := by
  have := strictMonoOn_leafContinuation_param χ₁ r
    (show -(64 * r ^ 2) ≤ 1 by nlinarith [sq_nonneg r])
    (show -(64 * r ^ 2) ≤ u by nlinarith [sq_nonneg r]) hu
  simpa using this

/-- For `0 ≤ u`, the leaf `u` of the continuation differs from `χ₁` by at most `|u - 1|`. -/
theorem abs_leafContinuation_sub_le (hu : 0 ≤ u) :
    |leafContinuation χ₁ u r - χ₁ r| ≤ |u - 1| := by
  have ha : 0 ≤ 64 * r ^ 2 + u := by positivity
  have hb : 0 ≤ 64 * r ^ 2 + 1 := by positivity
  have h := abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt _ _ ha hb
  have h1 : 1 ≤ √(64 * r ^ 2 + 1) := one_le_sqrt.2 (by nlinarith [sq_nonneg r])
  rw [show 64 * r ^ 2 + u - (64 * r ^ 2 + 1) = u - 1 by ring] at h
  rw [leafContinuation_def, show χ₁ r + √(64 * r ^ 2 + u) - √(64 * r ^ 2 + 1) - χ₁ r =
    √(64 * r ^ 2 + u) - √(64 * r ^ 2 + 1) by ring, ← h]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [sqrt_nonneg (64 * r ^ 2 + u)])

/-- The derivative of the leaf `u` of the continuation in `r`, where `χ₁` has derivative `d` and
`64 r² + u ≠ 0`. -/
theorem hasDerivAt_leafContinuation {d : ℝ} (hχ : HasDerivAt χ₁ d r) (h : 64 * r ^ 2 + u ≠ 0) :
    HasDerivAt (leafContinuation χ₁ u)
      (d + 64 * r / √(64 * r ^ 2 + u) - 64 * r / √(64 * r ^ 2 + 1)) r := by
  have hs (c : ℝ) (hc : 64 * r ^ 2 + c ≠ 0) :
      HasDerivAt (fun r ↦ √(64 * r ^ 2 + c)) (64 * r / √(64 * r ^ 2 + c)) r := by
    simpa only [sub_neg_eq_add] using
      hasDerivAt_sqrt_sub (a := 64) (c := -c) (r := r) (by rwa [sub_neg_eq_add])
  rw [leafContinuation_eq_fun]
  exact (hχ.add (hs u h)).sub (hs 1 (by positivity))

/-- For `0 < r` and `0 ≤ u`, the slope of the leaf `u` of the continuation differs from that of
`χ₁` by at most `|u - 1| / (16 r²)`, where `χ₁` is differentiable. -/
theorem abs_deriv_leafContinuation_sub_le (hχ : DifferentiableAt ℝ χ₁ r) (hr : 0 < r)
    (hu : 0 ≤ u) :
    |deriv (leafContinuation χ₁ u) r - deriv χ₁ r| ≤ |u - 1| / (16 * r ^ 2) := by
  have _ : 0 < √(64 * r ^ 2 + u) := sqrt_pos.2 (by positivity)
  have _ : 0 < √(64 * r ^ 2 + 1) := sqrt_pos.2 (by positivity)
  have hsq : √(64 * r ^ 2) = 8 * r := by
    rw [show 64 * r ^ 2 = (8 * r) ^ 2 by ring, sqrt_sq (by positivity)]
  have hk := abs_sqrt_sub_sqrt_div_mul_le (c := 64 * r ^ 2) (by positivity)
    (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right hu)
  rw [add_sub_add_left_eq_sub, abs_sub_comm 1, mul_comm √(64 * r ^ 2 + 1), hsq,
    show 2 * (64 * r ^ 2) * (8 * r) = 1024 * r ^ 3 by ring] at hk
  rw [(hasDerivAt_leafContinuation hχ.hasDerivAt (by positivity)).deriv]
  have e : deriv χ₁ r + 64 * r / √(64 * r ^ 2 + u) - 64 * r / √(64 * r ^ 2 + 1) - deriv χ₁ r =
      64 * r * ((√(64 * r ^ 2 + 1) - √(64 * r ^ 2 + u)) /
        (√(64 * r ^ 2 + u) * √(64 * r ^ 2 + 1))) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 64 * r), abs_div,
    abs_of_pos (by positivity : 0 < √(64 * r ^ 2 + u) * √(64 * r ^ 2 + 1))]
  calc 64 * r * (|√(64 * r ^ 2 + 1) - √(64 * r ^ 2 + u)| /
        (√(64 * r ^ 2 + u) * √(64 * r ^ 2 + 1)))
      ≤ 64 * r * (|u - 1| / (1024 * r ^ 3)) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
    _ = |u - 1| / (16 * r ^ 2) := by
        field_simp
        ring

/-- The second derivative of the leaf `u` of the continuation in `r`, where `χ₁` is `C²` and
`64 r² + u > 0`. -/
theorem iteratedDeriv_two_leafContinuation (hχ : ContDiffAt ℝ 2 χ₁ r)
    (h : 0 < 64 * r ^ 2 + u) :
    iteratedDeriv 2 (leafContinuation χ₁ u) r = iteratedDeriv 2 χ₁ r +
      64 * u / √(64 * r ^ 2 + u) ^ 3 - 64 / √(64 * r ^ 2 + 1) ^ 3 := by
  have h1 : (0 : ℝ) < 64 * r ^ 2 + 1 := by positivity
  have hs (c : ℝ) (hc : 0 < 64 * r ^ 2 + c) :
      iteratedDeriv 2 (fun r ↦ √(64 * r ^ 2 + c)) r = 64 * c / √(64 * r ^ 2 + c) ^ 3 := by
    have := iteratedDeriv_two_sqrt_sub (a := 64) (c := -c) (r := r) (by rwa [sub_neg_eq_add])
    simp only [sub_neg_eq_add] at this
    rw [this]
    ring
  have hsu : ContDiffAt ℝ 2 (fun r ↦ √(64 * r ^ 2 + u)) r :=
    ContDiffAt.sqrt (by fun_prop) h.ne'
  have hs1 : ContDiffAt ℝ 2 (fun r ↦ √(64 * r ^ 2 + 1)) r :=
    ContDiffAt.sqrt (by fun_prop) h1.ne'
  rw [leafContinuation_eq_fun, iteratedDeriv_fun_sub (hχ.add hsu) hs1,
    iteratedDeriv_fun_add hχ hsu, hs u h, hs 1 h1, mul_one]

/-- For `0 < r` and `0 ≤ u`, the second derivative of the leaf `u` of the continuation differs
from that of `χ₁` by at most `|u - 1| / (8 r³)`, where `χ₁` is `C²`. -/
theorem abs_iteratedDeriv_two_leafContinuation_sub_le (hχ : ContDiffAt ℝ 2 χ₁ r) (hr : 0 < r)
    (hu : 0 ≤ u) :
    |iteratedDeriv 2 (leafContinuation χ₁ u) r - iteratedDeriv 2 χ₁ r| ≤ |u - 1| / (8 * r ^ 3) := by
  rw [iteratedDeriv_two_leafContinuation hχ (by positivity)]
  have hsq : √(64 * r ^ 2) = 8 * r := by
    rw [show 64 * r ^ 2 = (8 * r) ^ 2 by ring, sqrt_sq (by positivity)]
  have hk := abs_sqrt_sub_sqrt_div_mul_le (c := 64 * r ^ 2) (by positivity)
    (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right hu)
  rw [add_sub_add_left_eq_sub, abs_sub_comm 1, mul_comm √(64 * r ^ 2 + 1), hsq,
    show 2 * (64 * r ^ 2) * (8 * r) = 1024 * r ^ 3 by ring] at hk
  set s := √(64 * r ^ 2 + u)
  set t := √(64 * r ^ 2 + 1)
  have hs8 : 8 * r ≤ s := le_sqrt_of_sq_le (by nlinarith)
  have ht8 : 8 * r ≤ t := le_sqrt_of_sq_le (by nlinarith)
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hs2 : s ^ 2 = 64 * r ^ 2 + u := sq_sqrt (by positivity)
  have ht2 : t ^ 2 = 64 * r ^ 2 + 1 := sq_sqrt (by positivity)
  -- With `X = s² t²` and `Y = 64 r² (t² + t s + s²)`, the difference is
  -- `64 (t - s) (X - Y) / (s³ t³)`, and `0 ≤ Y ≤ 3 X` gives `|X - Y| ≤ 2 X`.
  set X := s ^ 2 * t ^ 2
  set Y := 64 * r ^ 2 * (t ^ 2 + t * s + s ^ 2)
  have e : iteratedDeriv 2 χ₁ r + 64 * u / s ^ 3 - 64 / t ^ 3 - iteratedDeriv 2 χ₁ r =
      64 * ((t - s) / (s * t)) * ((X - Y) / (s ^ 2 * t ^ 2)) := by
    have hu' : u = s ^ 2 - 64 * r ^ 2 := by linarith
    rw [hu', show (64 : ℝ) / t ^ 3 = 64 * (t ^ 2 - 64 * r ^ 2) / t ^ 3 by rw [ht2]; ring]
    simp only [X, Y]
    field_simp
    ring
  have hXY : |X - Y| ≤ 2 * X := by
    have hY0 : 0 ≤ Y := by positivity
    have hr2 : 64 * r ^ 2 ≤ s ^ 2 := by nlinarith
    have hr2' : 64 * r ^ 2 ≤ t ^ 2 := by nlinarith
    have hr2'' : 64 * r ^ 2 ≤ t * s := by nlinarith
    have hY3 : Y ≤ 3 * X := by
      simp only [X, Y]
      nlinarith [mul_le_mul_of_nonneg_left hr2' (sq_nonneg s),
        mul_le_mul_of_nonneg_left hr2 (sq_nonneg t),
        mul_le_mul_of_nonneg_left hr2'' (mul_nonneg ht0.le hs0.le)]
    rw [abs_le]
    constructor <;> nlinarith [show 0 ≤ X by positivity]
  have hX : 0 < s ^ 2 * t ^ 2 := by positivity
  rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_div, abs_div,
    abs_of_pos hX, abs_of_pos (by positivity : 0 < s * t)]
  calc 64 * (|t - s| / (s * t)) * (|X - Y| / (s ^ 2 * t ^ 2))
      ≤ 64 * (|u - 1| / (1024 * r ^ 3)) * 2 := by
        gcongr
        rw [div_le_iff₀ hX]
        exact hXY
    _ = |u - 1| / (8 * r ^ 3) := by
        field_simp
        ring

/-- **The leaves of the continuation near `u = 1` are convex shapes.** If `χ₁` is `C²` at, and a
convex shape at, every point of `Icc r₁ r₂`, then there is `η > 0` such that for `|u - 1| < η`
the leaf `u` of the continuation is a convex shape at every point of `Icc r₁ r₂`. -/
theorem exists_forall_isConvexShapeAt_leafContinuation {r₁ r₂ : ℝ}
    (hχ : ∀ r ∈ Icc r₁ r₂, ContDiffAt ℝ 2 χ₁ r) (hc : ∀ r ∈ Icc r₁ r₂, IsConvexShapeAt χ₁ r) :
    ∃ η > 0, ∀ u, |u - 1| < η → ∀ r ∈ Icc r₁ r₂, IsConvexShapeAt (leafContinuation χ₁ u) r := by
  rcases lt_or_ge r₂ r₁ with h | h
  · exact ⟨1, one_pos, fun u _ r hr ↦ absurd (hr.1.trans hr.2) (not_le.2 h)⟩
  have hr₁ : 0 < r₁ := (hc r₁ ⟨le_rfl, h⟩).pos
  have hK : IsCompact (({0} : Set ℝ) ×ˢ Icc r₁ r₂) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨η₀, hη₀, hst⟩ := exists_forall_isConvexShapeAt_of_abs_sub_lt (χ := fun _ ↦ χ₁) hK
    (fun x hx ↦ hc x.2 hx.2) fun k hk q hq ↦
      (((hχ q.2 hq.2).comp q contDiffAt_snd).continuousAt_iteratedDeriv_prod_right
        (f := fun q : ℝ × ℝ ↦ χ₁ q.2) (by exact_mod_cast hk)).continuousWithinAt
  refine ⟨min (min 1 η₀) (min (16 * r₁ ^ 2 * η₀) (8 * r₁ ^ 3 * η₀)), by positivity,
    fun u hu r hr ↦ ?_⟩
  obtain ⟨⟨hu1, hu₀⟩, hu₁, hu₂⟩ := by simpa only [lt_min_iff] using hu
  have hu0 : 0 ≤ u := by linarith [(abs_lt.1 hu1).1]
  have hr0 : 0 < r := hr₁.trans_le hr.1
  have hχr := hχ r hr
  refine hst _ ((0 : ℝ), r) ⟨rfl, hr⟩ fun k hk ↦ ?_
  interval_cases k
  · simpa only [iteratedDeriv_zero] using (abs_leafContinuation_sub_le hu0).trans_lt hu₀
  · rw [iteratedDeriv_one, iteratedDeriv_one]
    refine (abs_deriv_leafContinuation_sub_le (hχr.differentiableAt (by norm_num)) hr0
      hu0).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hr₁.le hr.1 2]
  · refine (abs_iteratedDeriv_two_leafContinuation_sub_le hχr hr0 hu0).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hr₁.le hr.1 3]

end SymplecticGeometry

end
