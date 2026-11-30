/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedMin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt

/-!
# The cylinder leaves near the axis

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle/Basic.lean`): near the axis
`s = 0` of the shape coordinates `(s, t) = (R², r²)`, the leaf of label `u` of the cylinder
foliation is the graph `t = T u s` of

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

`SymplecticGeometry.pos_and_deriv_smoothedMin_sqrt_sub_div_eight_sq` collects the four clauses
in `(u, s)` for these leaves. The leaves of larger label are the cylinders `T u s = c u ²`, whose
four clauses are `SymplecticGeometry.pos_and_deriv_sq_of_deriv_neg`: `T' = T'' = 0` and
`∂T/∂u = 2 c u c' u < 0` for `c u > 0 > c' u`; the criterion over `R` for the constant `c u` is
`isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos`.

`SymplecticGeometry.exists_leavesNearAxis` puts the two kinds together, from the bounds on the
radius `c` that `eventually_exists_cylinderLeafData` (`CylinderLeaves/Data.lean`) gives. Over
`s ≥ 0` the smoothed minimum is already `c u` for `u ∈ [u₀ + η / 2, u₀ + η]`, as
`c u ≤ √(-u) / 8 - w` there, but the smoothness in `(u, s)` asks for `s` slightly below `0` too,
where that bound leaves no room. From `u₀ + η` on, `c u ≤ δ / 32` is far below the standard leaf,
so the two forms agree on a neighbourhood of `[u₀ + η, u₀ + 5 η / 4] × [-η / 8, ∞)`
(`SymplecticGeometry.smoothedMin_sqrt_sub_div_eight_eq_right`), and `T` switches from one to the
other at `u₀ + 9 η / 8`, with `σ ≤ η / 8`. The radius stays positive by
`smoothedMin_pos`, as the standard leaf is at least `5 δ / 8` there and `w ≤ δ / 16`.

The book has no counterpart of this step: it smooths the corner of its shapes in another way
(see the paragraph on the corner in `design/stein-weinstein.md`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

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

/-- The standard leaf `u ↦ √(s - u) / 8`, as a function of its label, has slope
`-(1 / (16 √(s - u)))` where `s - u ≠ 0`. -/
theorem hasDerivAt_sqrt_const_sub_div_eight {u s : ℝ} (h : s - u ≠ 0) :
    HasDerivAt (fun u ↦ √(s - u) / 8) (-(1 / (16 * √(s - u)))) u := by
  convert (((hasDerivAt_id' u).const_sub s).sqrt h).div_const 8 using 1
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

/-- For `u < s`, where `g` has negative derivative at `u`, the smoothed minimum of the standard
leaf `√(s - u) / 8` and `g u` is decreasing in `u` at `u`: both curves are. -/
theorem deriv_smoothedMin_sqrt_sub_div_eight_neg {w u s : ℝ} {g : ℝ → ℝ} (h : u < s)
    (hg' : deriv g u < 0) :
    deriv (fun u ↦ smoothedMin w (√(s - u) / 8) (g u)) u < 0 := by
  have hF := hasDerivAt_sqrt_const_sub_div_eight (sub_pos.2 h).ne'
  refine deriv_smoothedMin_neg ?_ hg'
  rw [hF.deriv, Left.neg_neg_iff]
  have : 0 < √(s - u) := sqrt_pos.2 (sub_pos.2 h)
  positivity

/-- **The leaves near the axis decrease in their label.** Let `u < s`, let `c' u < 0`, and let the
radius `smoothedMin w (√(s - u) / 8) (c u)` be positive. Then
`T u s = smoothedMin w (√(s - u) / 8) (c u) ^ 2` is decreasing in `u` at `u`. -/
theorem deriv_smoothedMin_sqrt_sub_div_eight_sq_neg {w u s : ℝ} {c : ℝ → ℝ} (h : u < s)
    (hc' : deriv c u < 0)
    (hm : 0 < smoothedMin w (√(s - u) / 8) (c u)) :
    deriv (fun u ↦ smoothedMin w (√(s - u) / 8) (c u) ^ 2) u < 0 := by
  have hneg := deriv_smoothedMin_sqrt_sub_div_eight_neg (w := w) h hc'
  rw [deriv_fun_pow (differentiableAt_of_deriv_ne_zero hneg.ne)]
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

/-- **The leaves near the axis, together.** Let `0 < w`, `u ≤ 0 ≤ s` with `u < s`, `c' u < 0`,
and let the radius `smoothedMin w (√(s - u) / 8) (c u)` be positive. Then
`T u s = smoothedMin w (√(s - u) / 8) (c u) ^ 2` has `T > 0`, `0 ≤ ∂T/∂s`,
`∂T/∂s + 2 s max (∂²T/∂s²) 0 < 1` and `∂T/∂u < 0` at `(u, s)`. -/
theorem pos_and_deriv_smoothedMin_sqrt_sub_div_eight_sq {w u s : ℝ} {c : ℝ → ℝ} (hw : 0 < w)
    (hu : u ≤ 0) (hs : 0 ≤ s) (h : u < s) (hc' : deriv c u < 0)
    (hm : 0 < smoothedMin w (√(s - u) / 8) (c u)) :
    0 < smoothedMin w (√(s - u) / 8) (c u) ^ 2 ∧
      0 ≤ deriv (fun s ↦ smoothedMin w (√(s - u) / 8) (c u) ^ 2) s ∧
      deriv (fun s ↦ smoothedMin w (√(s - u) / 8) (c u) ^ 2) s +
        2 * s * max (iteratedDeriv 2 (fun s ↦ smoothedMin w (√(s - u) / 8) (c u) ^ 2) s) 0 < 1 ∧
      deriv (fun u ↦ smoothedMin w (√(s - u) / 8) (c u) ^ 2) u < 0 :=
  ⟨pow_pos hm 2, deriv_smoothedMin_sqrt_sub_div_eight_sq_nonneg h hm.le,
    deriv_add_two_mul_max_iteratedDeriv_two_smoothedMin_sqrt_sub_div_eight_sq_lt hw hu hs h hm.le,
    deriv_smoothedMin_sqrt_sub_div_eight_sq_neg h hc' hm⟩

/-- **The cylinder leaves, together.** If `c u > 0` and `c' u < 0`, then the cylinder
`T u s = c u ^ 2`, constant in `s`, has `T > 0`, `0 ≤ ∂T/∂s`,
`∂T/∂s + 2 s max (∂²T/∂s²) 0 < 1` and `∂T/∂u < 0` at `(u, s)`. -/
theorem pos_and_deriv_sq_of_deriv_neg {u s : ℝ} {c : ℝ → ℝ} (hc : 0 < c u)
    (hc' : deriv c u < 0) :
    0 < c u ^ 2 ∧ 0 ≤ deriv (fun _ : ℝ ↦ c u ^ 2) s ∧
      deriv (fun _ : ℝ ↦ c u ^ 2) s + 2 * s * max (iteratedDeriv 2 (fun _ : ℝ ↦ c u ^ 2) s) 0 < 1 ∧
      deriv (fun u ↦ c u ^ 2) u < 0 := by
  have hd := (differentiableAt_of_deriv_ne_zero hc'.ne).hasDerivAt
  have hsq : deriv (fun u ↦ c u ^ 2) u = 2 * c u * deriv c u := by
    simp_rw [sq]
    rw [(hd.fun_mul hd).deriv]
    ring
  rw [deriv_const, iteratedDeriv_const, hsq]
  refine ⟨pow_pos hc 2, le_rfl, by simp, ?_⟩
  nlinarith

/-- The smoothed minimum of width `w` of the standard leaf `√(s - u) / 8` and a radius
`x ≤ δ / 32` is `x` when `w ≤ δ / 16` and `(3 δ / 4)² ≤ s - u`. -/
theorem smoothedMin_sqrt_sub_div_eight_eq_right {w δ u s x : ℝ} (hw : 0 < w) (hwδ : w ≤ δ / 16)
    (hx : x ≤ δ / 32) (hsu : (3 * δ / 4) ^ 2 ≤ s - u) :
    smoothedMin w (√(s - u) / 8) x = x :=
  smoothedMin_eq_right hw (by linarith [le_sqrt_of_sq_le hsu])

/-- **The cylinder leaves near the axis, as graphs `t = T u s`.** Let `η, w, R_q > 0` with
`η ≤ 32 δ²` and `w ≤ δ / 16`, write `u₀ = -64 δ²`, and let `c` be a smooth radius with `c' < 0`,
`c u ≤ √(-u) / 8 - w` for `u ∈ [u₀ + η / 2, u₀ + η]`, `c u ≤ δ / 32` for `u ≥ u₀ + η` and
`c u > 0` for `u ≤ u₂`. Let `ρ` be leaves over `R` with
`ρ u R = smoothedMin w (√(R² - u) / 8) (c u)` for `u ∈ [u₀, u₀ + η / 2]` and `ρ u R = c u` for
`u ∈ (u₀ + η / 2, u₂]`, both for `R ∈ [0, R_q]`.

Then there are `σ ∈ (0, R_q²)`, with `σ < -(u₀ + η / 2)`, and `T`, smooth in `(u, s)` where
`-σ < s`, such that `ρ u R ^ 2 = T u (R²)` for `u ∈ [u₀, u₂]`, `0 ≤ R` and `R² < σ`, and such
that for `u ≤ u₂` and `0 ≤ s`: `0 < T u s`, `0 ≤ ∂T/∂s`, `∂T/∂s + 2 s max (∂²T/∂s²) 0 < 1` and
`∂T/∂u < 0`. -/
theorem exists_leavesNearAxis {δ η w u₂ R_q : ℝ} {c : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hη : 0 < η) (hηδ : η ≤ 32 * δ ^ 2) (hw : 0 < w) (hwδ : w ≤ δ / 16)
    (hR_q : 0 < R_q) (hc : ContDiff ℝ ∞ c) (hc' : ∀ u, deriv c u < 0)
    (hcη : ∀ u ∈ Icc (-64 * δ ^ 2 + η / 2) (-64 * δ ^ 2 + η), c u ≤ √(-u) / 8 - w)
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32) (hc₀ : ∀ u ≤ u₂, 0 < c u)
    (hρ₁ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + η / 2), ∀ R ∈ Icc 0 R_q,
      ρ u R = smoothedMin w (√(R ^ 2 - u) / 8) (c u))
    (hρ₂ : ∀ u ∈ Ioc (-64 * δ ^ 2 + η / 2) u₂, ∀ R ∈ Icc 0 R_q, ρ u R = c u) :
    ∃ σ > 0, σ < R_q ^ 2 ∧ σ < -(-64 * δ ^ 2 + η / 2) ∧ ∃ T : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry T) {p | -σ < p.2} ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → R ^ 2 < σ → ρ u R ^ 2 = T u (R ^ 2)) ∧
      ∀ u ≤ u₂, ∀ s, 0 ≤ s → 0 < T u s ∧ 0 ≤ deriv (T u) s ∧
        deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 ∧
        deriv (fun u' ↦ T u' s) u < 0 := by
  set u₀ := -64 * δ ^ 2
  -- The smoothed minimum is the cylinder over `s ≥ 0` for `u ∈ [u₀ + η / 2, u₀ + η]`, and,
  -- as `c u ≤ δ / 32` there, over `s ≥ -η / 8` for `u ∈ [u₀ + η, u₀ + 5 η / 4]`.
  have hagree₀ : ∀ u ∈ Icc (u₀ + η / 2) (u₀ + η), ∀ s, 0 ≤ s →
      smoothedMin w (√(s - u) / 8) (c u) = c u := fun u hu s hs ↦ by
    refine smoothedMin_eq_right hw ?_
    linarith [hcη u hu, sqrt_le_sqrt (show -u ≤ s - u by linarith)]
  have hagree : ∀ u ∈ Icc (u₀ + η) (u₀ + 5 * η / 4), ∀ s, -(η / 8) ≤ s →
      smoothedMin w (√(s - u) / 8) (c u) = c u := fun u hu s hs ↦
    smoothedMin_sqrt_sub_div_eight_eq_right hw hwδ (hcδ u hu.1) (by nlinarith [hu.2])
  -- The leaves switch from the smoothed minimum to the cylinder at `u₀ + 9 η / 8`.
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ → ℝ, ∀ u s, T u s = if u ≤ u₀ + 9 * η / 8 then
      smoothedMin w (√(s - u) / 8) (c u) ^ 2 else c u ^ 2 := ⟨_, fun _ _ ↦ rfl⟩
  have hT₁ : ∀ u ≤ u₀ + 9 * η / 8, T u = fun s ↦ smoothedMin w (√(s - u) / 8) (c u) ^ 2 :=
    fun u hu ↦ funext fun s ↦ by simp [hT, hu]
  have hT₂ : ∀ u, u₀ + 9 * η / 8 < u → T u = fun _ ↦ c u ^ 2 :=
    fun u hu ↦ funext fun s ↦ by simp [hT, hu.not_ge]
  have hTA : ∀ u ≤ u₀ + 5 * η / 4, ∀ s, -(η / 8) ≤ s →
      T u s = smoothedMin w (√(s - u) / 8) (c u) ^ 2 := fun u hu s hs ↦ by
    rcases le_or_gt u (u₀ + 9 * η / 8) with h | h
    · rw [hT₁ u h]
    · rw [hT₂ u h, hagree u ⟨by linarith, hu⟩ s hs]
  have hTB : ∀ u, u₀ + η ≤ u → ∀ s, -(η / 8) ≤ s → T u s = c u ^ 2 := fun u hu s hs ↦ by
    rcases le_or_gt u (u₀ + 9 * η / 8) with h | h
    · rw [hTA u (by linarith) s hs, hagree u ⟨hu, by linarith⟩ s hs]
    · rw [hT₂ u h]
  set σ := min (η / 8) (R_q ^ 2 / 2)
  have hσ₀ : 0 < σ := by positivity
  have hση : σ ≤ η / 8 := min_le_left _ _
  have hσR : σ < R_q ^ 2 := (min_le_right _ _).trans_lt (by linarith [pow_pos hR_q 2])
  refine ⟨σ, hσ₀, hσR, by linarith, T, ?_, ?_, ?_⟩
  · -- Near each point, `T` is one of its two forms, both smooth there.
    intro p hp
    have hp : -σ < p.2 := hp
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge p.1 (u₀ + 5 * η / 4) with h | h
    · have hF := (contDiffOn_smoothedMin_sqrt_sub_div_eight_sq (w := w) hc).contDiffAt
        ((isOpen_lt continuous_fst continuous_snd).mem_nhds
          (show p.1 < p.2 by nlinarith))
      refine hF.congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)).mem_nhds
          (show p ∈ {q : ℝ × ℝ | q.1 < u₀ + 5 * η / 4} ∩ {q | -(η / 8) < q.2} from
            ⟨h, show -(η / 8) < p.2 by linarith⟩)] with q hq
      exact hTA q.1 hq.1.le q.2 hq.2.le
    · have hF : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ c q.1 ^ 2) p :=
        ((hc.comp contDiff_fst).pow 2).contDiffAt
      refine hF.congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd)).mem_nhds
          (show p ∈ {q : ℝ × ℝ | u₀ + η < q.1} ∩ {q | -(η / 8) < q.2} from
            ⟨show u₀ + η < p.1 by linarith, show -(η / 8) < p.2 by linarith⟩)] with q hq
      exact hTB q.1 hq.1.le q.2 hq.2.le
  · -- Over `[0, R_q]` the leaves are the two forms of `T`, as `R² < σ < R_q²`.
    intro u hu R hR hRσ
    have hRq : R ∈ Icc 0 R_q := ⟨hR, by nlinarith⟩
    rcases le_or_gt u (u₀ + η / 2) with h | h
    · rw [hρ₁ u ⟨hu.1, h⟩ R hRq, hTA u (by linarith) _ (by nlinarith)]
    · rw [hρ₂ u ⟨h, hu.2⟩ R hRq]
      rcases le_or_gt u (u₀ + η) with h' | h'
      · rw [hTA u (by linarith) _ (by nlinarith), hagree₀ u ⟨h.le, h'⟩ _ (sq_nonneg R)]
      · rw [hTB u h'.le _ (by nlinarith)]
  · intro u hu s hs
    rcases le_or_gt u (u₀ + 9 * η / 8) with h | h
    · -- The smoothed minimum, by the lemmas above.
      have hus : u < s := by nlinarith
      have h5 : 5 * δ ≤ √(s - u) := le_sqrt_of_sq_le (by nlinarith)
      have hm : 0 < smoothedMin w (√(s - u) / 8) (c u) :=
        smoothedMin_pos hw (by linarith) (hc₀ u hu)
      have hu' : deriv (fun u' ↦ T u' s) u =
          deriv (fun u' ↦ smoothedMin w (√(s - u') / 8) (c u') ^ 2) u := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [Iio_mem_nhds (show u < u₀ + 5 * η / 4 by linarith)] with u' hu'
        exact hTA u' hu'.le s (by linarith)
      rw [hT₁ u h, hu']
      exact pos_and_deriv_smoothedMin_sqrt_sub_div_eight_sq hw (by nlinarith) hs hus (hc' u) hm
    · -- The cylinder `T u s = c u ²`, constant in `s`.
      have hu' : deriv (fun u' ↦ T u' s) u = deriv (fun u' ↦ c u' ^ 2) u := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [Ioi_mem_nhds h] with u' hu'
        rw [hT₂ u' hu']
      rw [hT₂ u h, hu']
      exact pos_and_deriv_sq_of_deriv_neg (hc₀ u hu) (hc' u)

end SymplecticGeometry

end
