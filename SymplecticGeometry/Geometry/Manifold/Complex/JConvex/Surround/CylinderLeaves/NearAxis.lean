/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt

/-!
# The cylinder leaves near the axis

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`): near the axis `s = 0`
of the shape coordinates `(s, t) = (R², r²)`, the leaf of label `u` of the cylinder foliation is
the graph `t = T u s` of

`T u s = smoothedMin w (√(s - u) / 8) (c u) ^ 2`,

the square of the smoothed minimum of the standard leaf `√(s - u) / 8` (the leaf `s = 64 t + u`)
and the cylinder of radius `c u`. The statements hold for any width `w > 0` and any radius
function `c`; with `a = c u` the clauses in `s` concern one leaf.

* `SymplecticGeometry.contDiffOn_smoothedMin_sqrt_sub_div_eight_sq`: for `c` of class `Cⁿ`, `T`
  is `Cⁿ` in `(u, s)` on the open set `{p | p.1 < p.2}` where `s - u > 0`.
* `SymplecticGeometry.deriv_smoothedMin_sqrt_sub_div_eight_sq_nonneg` and
  `deriv_add_two_mul_max_iteratedDeriv_two_smoothedMin_sqrt_sub_div_eight_sq_lt`: for `u < s`
  and a nonnegative radius `m s`, `0 ≤ T'`; and for `u ≤ 0 ≤ s`, `u < s` and a nonnegative
  radius, `T' + 2 s max T'' 0 < 1`. The radius is positive, hence `T > 0`, when both curves are
  above `w / 2`, by `min_sub_le_smoothedMin`. Writing `F s = √(s - u) / 8`, the slope `m'` lies
  between `0` and `F' = 1 / (128 F)` (`min_deriv_le_deriv_smoothedMin`,
  `deriv_smoothedMin_le_max`), and `m'' ≤ max F'' 0 = 0`
  (`iteratedDeriv_two_smoothedMin_le_max`), so `T' = 2 m m' ≤ 1 / 64` and
  `2 s T'' ≤ 4 s m' ² ≤ s / (64 (s - u)) ≤ 1 / 64`.
* `SymplecticGeometry.deriv_smoothedMin_sqrt_sub_div_eight_sq_neg`: if `c' u < 0`, then
  `∂T/∂u < 0`, as both curves decrease in `u`. The smoothed minimum itself decreases in `u`
  for any curve `g u` with `g' u < 0`
  (`SymplecticGeometry.deriv_smoothedMin_sqrt_sub_div_eight_neg`); at `s = R²` this is also
  the sign of `∂ρ/∂u` for the leaves near the bottom (`CylinderLeaves/NearBottom.lean`).
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_const`: over the
  radius `R`, `T u (R²)` is by definition the square of the leaf
  `R ↦ smoothedMin w (√(R² - u) / 8) a`, which is its nonnegative square root by `Real.sqrt_sq`
  where the radius is nonnegative; for `R > 0` and a positive radius that leaf satisfies the
  criterion over `R`, by `isConvexShapeOverRAt_sqrt_comp_sq`.

The leaves of larger label are the cylinders `T u s = c u ²`, where these clauses need no lemma
of their own: `deriv_const` and `iteratedDeriv_const` give `T' = T'' = 0`, `deriv_fun_pow` gives
`∂T/∂u = 2 c u c' u < 0` for `c u > 0 > c' u`, and the criterion over `R` for the constant `c u`
is `isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos`.

The book has no counterpart of this step: it smooths the corner of its shapes in another way
(see the paragraph on the corner in `design/stein-weinstein.md`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

namespace SymplecticGeometry

open Real Set Filter Topology

/-- The leaves near the axis, `T u s = smoothedMin w (√(s - u) / 8) (c u) ^ 2`, are `Cⁿ` in
`(u, s)` where `u < s`, for `c` of class `Cⁿ`. -/
theorem contDiffOn_smoothedMin_sqrt_sub_div_eight_sq {n : ℕ∞} {w : ℝ} {c : ℝ → ℝ}
    (hc : ContDiff ℝ n c) :
    ContDiffOn ℝ n (Function.uncurry fun u s ↦ smoothedMin w (√(s - u) / 8) (c u) ^ 2)
      {p : ℝ × ℝ | p.1 < p.2} := by
  intro p hp
  have hp' : p.2 - p.1 ≠ 0 := (sub_pos.2 hp).ne'
  have h₁ : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ √(q.2 - q.1) / 8) p :=
    ((contDiffAt_sqrt hp').comp p (contDiffAt_snd.sub contDiffAt_fst)).div_const 8
  have h₂ : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ c q.1) p := hc.contDiffAt.comp p contDiffAt_fst
  exact ((h₁.smoothedMin h₂ w).pow 2).contDiffWithinAt

/-- The standard leaf `s ↦ √(s - u) / 8` has slope `1 / (16 √(s - u))` where `s - u ≠ 0`. -/
theorem hasDerivAt_sqrt_sub_div_eight {u s : ℝ} (h : s - u ≠ 0) :
    HasDerivAt (fun s ↦ √(s - u) / 8) (1 / (16 * √(s - u))) s := by
  convert (((hasDerivAt_id' s).sub_const u).sqrt h).div_const 8 using 1
  field_simp
  ring

/-- The second derivative of the standard leaf `s ↦ √(s - u) / 8` is nonpositive where
`u < s`. -/
theorem iteratedDeriv_two_sqrt_sub_div_eight_nonpos {u s : ℝ} (h : u < s) :
    iteratedDeriv 2 (fun s ↦ √(s - u) / 8) s ≤ 0 := by
  have hsu : 0 < s - u := sub_pos.2 h
  rw [iteratedDeriv_div_const, iteratedDeriv_comp_sub_const (f := (√·)) (s := u)]
  simp only [iteratedDeriv_two_sqrt hsu]
  exact div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by norm_num)

/-- The slope in `s` of the smoothed minimum `m s = smoothedMin w (√(s - u) / 8) a`, at `u < s`,
lies between `0` and the slope `1 / (16 √(s - u))` of the standard leaf. -/
theorem deriv_smoothedMin_sqrt_sub_div_eight_mem_Icc {w u s a : ℝ} (h : u < s) :
    deriv (fun s ↦ smoothedMin w (√(s - u) / 8) a) s ∈ Icc 0 (1 / (16 * √(s - u))) := by
  have hF := hasDerivAt_sqrt_sub_div_eight (sub_pos.2 h).ne'
  have hpos : 0 < 1 / (16 * √(s - u)) := by
    have : 0 < √(s - u) := sqrt_pos.2 (sub_pos.2 h)
    positivity
  have h₁ := min_deriv_le_deriv_smoothedMin (δ := w) hF.differentiableAt
    (differentiableAt_const a)
  have h₂ := deriv_smoothedMin_le_max (δ := w) hF.differentiableAt (differentiableAt_const a)
  rw [hF.deriv, deriv_const] at h₁ h₂
  rw [min_eq_right hpos.le] at h₁
  rw [max_eq_left hpos.le] at h₂
  exact ⟨h₁, h₂⟩

/-- The leaf `T s = smoothedMin w (√(s - u) / 8) a ^ 2` near the axis is nondecreasing in `s`,
where `u < s` and its radius is nonnegative. -/
theorem deriv_smoothedMin_sqrt_sub_div_eight_sq_nonneg {w u s a : ℝ} (h : u < s)
    (hm : 0 ≤ smoothedMin w (√(s - u) / 8) a) :
    0 ≤ deriv (fun s ↦ smoothedMin w (√(s - u) / 8) a ^ 2) s := by
  have hF := hasDerivAt_sqrt_sub_div_eight (sub_pos.2 h).ne'
  have hd : DifferentiableAt ℝ (fun s ↦ smoothedMin w (√(s - u) / 8) a) s :=
    ((contDiff_smoothedMin (n := 1) w).differentiable one_ne_zero).differentiableAt.comp s
      (hF.differentiableAt.prodMk (differentiableAt_const a))
  rw [deriv_fun_pow hd]
  have := (deriv_smoothedMin_sqrt_sub_div_eight_mem_Icc (w := w) (a := a) h).1
  positivity

/-- **The leaves near the axis satisfy the criterion in the shape coordinates.** Let `0 < w`,
`u ≤ 0 ≤ s` with `u < s`, and let the radius `smoothedMin w (√(s - u) / 8) a` be nonnegative.
Then `T = fun s ↦ smoothedMin w (√(s - u) / 8) a ^ 2` has
`T' s + 2 s max (T'' s) 0 < 1`. -/
theorem deriv_add_two_mul_max_iteratedDeriv_two_smoothedMin_sqrt_sub_div_eight_sq_lt
    {w u s a : ℝ} (hw : 0 < w) (hu : u ≤ 0) (hs : 0 ≤ s) (h : u < s)
    (hm : 0 ≤ smoothedMin w (√(s - u) / 8) a) :
    deriv (fun s ↦ smoothedMin w (√(s - u) / 8) a ^ 2) s +
      2 * s * max (iteratedDeriv 2 (fun s ↦ smoothedMin w (√(s - u) / 8) a ^ 2) s) 0 < 1 := by
  set m := fun s ↦ smoothedMin w (√(s - u) / 8) a
  have hsu : 0 < s - u := sub_pos.2 h
  have hq2 : √(s - u) ^ 2 = s - u := sq_sqrt hsu.le
  have hF2 : ContDiffAt ℝ 2 (fun s ↦ √(s - u) / 8) s :=
    ((contDiffAt_sqrt hsu.ne').comp s (contDiffAt_id.sub contDiffAt_const)).div_const 8
  have hm2 : ContDiffAt ℝ 2 m s := hF2.smoothedMin contDiffAt_const w
  have hmF : m s ≤ √(s - u) / 8 := smoothedMin_le_left hw _ a
  obtain ⟨hd₀, hd₁⟩ := deriv_smoothedMin_sqrt_sub_div_eight_mem_Icc (w := w) (a := a) h
  -- `m'' ≤ max F'' 0 = 0`.
  have he : iteratedDeriv 2 m s ≤ 0 := by
    refine (iteratedDeriv_two_smoothedMin_le_max hF2 contDiffAt_const hw.le).trans
      (max_le (iteratedDeriv_two_sqrt_sub_div_eight_nonpos h) ?_)
    rw [iteratedDeriv_const]
    simp
  have hsq : (fun s ↦ m s ^ 2) = (fun x ↦ x ^ 2) ∘ m := rfl
  have hT' : deriv (fun s ↦ m s ^ 2) s = 2 * m s * deriv m s := by
    rw [deriv_fun_pow (hm2.differentiableAt two_ne_zero)]
    ring
  have hT'' : iteratedDeriv 2 (fun s ↦ m s ^ 2) s =
      2 * deriv m s ^ 2 + 2 * m s * iteratedDeriv 2 m s := by
    rw [hsq, iteratedDeriv_comp_two (by fun_prop) hm2]
    simp [iteratedDeriv_succ]
  rw [hT', hT'']
  -- `T' = 2 m m' ≤ 2 F F' = 1 / 64` and `T'' ≤ 2 m' ² ≤ 2 F' ² = 1 / (128 (s - u))`.
  have hmm : m s * deriv m s ≤ √(s - u) / 8 * (1 / (16 * √(s - u))) :=
    mul_le_mul hmF hd₁ hd₀ (by positivity)
  have hmm' : √(s - u) / 8 * (1 / (16 * √(s - u))) = 1 / 128 := by
    field_simp
    ring
  have hd2 : deriv m s ^ 2 ≤ 1 / (256 * (s - u)) := by
    calc deriv m s ^ 2 ≤ (1 / (16 * √(s - u))) ^ 2 := pow_le_pow_left₀ hd₀ hd₁ 2
      _ = 1 / (256 * (s - u)) := by rw [div_pow, mul_pow, hq2]; ring
  have hmax : max (2 * deriv m s ^ 2 + 2 * m s * iteratedDeriv 2 m s) 0 ≤
      1 / (128 * (s - u)) := by
    refine max_le ?_ (by positivity)
    have : 2 * m s * iteratedDeriv 2 m s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) he
    have : 2 * (1 / (256 * (s - u))) = 1 / (128 * (s - u)) := by
      field_simp
      ring
    linarith
  have hs' : 2 * s * (1 / (128 * (s - u))) ≤ 1 / 64 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2 * s)
  linarith

/-- For `u < s`, where `g` is differentiable at `u` with negative derivative, the smoothed
minimum of the standard leaf `√(s - u) / 8` and `g u` is decreasing in `u` at `u`: both curves
are. -/
theorem deriv_smoothedMin_sqrt_sub_div_eight_neg {w u s : ℝ} {g : ℝ → ℝ} (h : u < s)
    (hg : DifferentiableAt ℝ g u) (hg' : deriv g u < 0) :
    deriv (fun u ↦ smoothedMin w (√(s - u) / 8) (g u)) u < 0 := by
  have hsu : 0 < s - u := sub_pos.2 h
  have hfd : HasDerivAt (fun u ↦ √(s - u) / 8) (-1 / (2 * √(s - u)) / 8) u :=
    (((hasDerivAt_id u).const_sub s).sqrt hsu.ne').div_const 8
  refine (deriv_smoothedMin_le_max hfd.differentiableAt hg).trans_lt ?_
  rw [hfd.deriv]
  have : 0 < √(s - u) := sqrt_pos.2 hsu
  exact max_lt (by rw [neg_div, neg_div]; simp only [Left.neg_neg_iff]; positivity) hg'

/-- **The leaves near the axis decrease in their label.** Let `u < s`, let `c` be
differentiable at `u` with `c' u < 0`, and let the radius
`smoothedMin w (√(s - u) / 8) (c u)` be positive. Then
`T u s = smoothedMin w (√(s - u) / 8) (c u) ^ 2` is decreasing in `u` at `u`. -/
theorem deriv_smoothedMin_sqrt_sub_div_eight_sq_neg {w u s : ℝ} {c : ℝ → ℝ} (h : u < s)
    (hc : DifferentiableAt ℝ c u) (hc' : deriv c u < 0)
    (hm : 0 < smoothedMin w (√(s - u) / 8) (c u)) :
    deriv (fun u ↦ smoothedMin w (√(s - u) / 8) (c u) ^ 2) u < 0 := by
  have hsu : 0 < s - u := sub_pos.2 h
  have hfd : HasDerivAt (fun u ↦ √(s - u) / 8) (-1 / (2 * √(s - u)) / 8) u :=
    (((hasDerivAt_id u).const_sub s).sqrt hsu.ne').div_const 8
  have hd : DifferentiableAt ℝ (fun u ↦ smoothedMin w (√(s - u) / 8) (c u)) u :=
    ((contDiff_smoothedMin (n := 1) w).differentiable one_ne_zero).differentiableAt.comp u
      (hfd.differentiableAt.prodMk hc)
  have hneg := deriv_smoothedMin_sqrt_sub_div_eight_neg (w := w) h hc hc'
  rw [deriv_fun_pow hd]
  have : (2 : ℝ) * smoothedMin w (√(s - u) / 8) (c u) ^ (2 - 1) *
      deriv (fun u ↦ smoothedMin w (√(s - u) / 8) (c u)) u < 0 := by
    rw [pow_one]
    exact mul_neg_of_pos_of_neg (by positivity) hneg
  simpa using this

/-- **The leaves near the axis are shapes over `R`.** Let `0 < w`, `u ≤ 0`, `0 < R`, and let the
radius `smoothedMin w (√(R² - u) / 8) a` be positive. Then
`R ↦ smoothedMin w (√(R² - u) / 8) a` satisfies the criterion over `R` at `R`. -/
theorem isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_const {w u a R : ℝ}
    (hw : 0 < w) (hu : u ≤ 0) (hR : 0 < R)
    (hm : 0 < smoothedMin w (√(R ^ 2 - u) / 8) a) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8) a) R := by
  have hsu : u < R ^ 2 := by nlinarith
  have hT : ContDiffAt ℝ 2 (fun s ↦ smoothedMin w (√(s - u) / 8) a ^ 2) (R ^ 2) :=
    ((((contDiffAt_sqrt (sub_pos.2 hsu).ne').comp (R ^ 2)
      (contDiffAt_id.sub contDiffAt_const)).div_const 8).smoothedMin contDiffAt_const w).pow 2
  refine (isConvexShapeOverRAt_sqrt_comp_sq hT hR (by positivity)
    (deriv_add_two_mul_max_iteratedDeriv_two_smoothedMin_sqrt_sub_div_eight_sq_lt hw hu
      (sq_nonneg R) hsu hm.le)).congr_of_eventuallyEq ?_
  -- Near `R`, the radius stays positive, so it is the square root of its square.
  have hcont : ContinuousAt (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8) a) R :=
    ((contDiff_smoothedMin (n := 0) w).continuous.continuousAt).comp
      (((continuous_sqrt.comp ((continuous_pow 2).sub continuous_const)).div_const
        8).continuousAt.prodMk continuousAt_const)
  filter_upwards [hcont.eventually (lt_mem_nhds hm)] with x hx
  exact (sqrt_sq hx.le).symm

end SymplecticGeometry

end
