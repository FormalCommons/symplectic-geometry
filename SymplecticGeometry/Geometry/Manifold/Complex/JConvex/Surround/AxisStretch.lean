/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape

import SymplecticGeometry.Analysis.Calculus.Deriv.EventuallyConst
import SymplecticGeometry.Analysis.Calculus.Deriv.Inverse
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import SymplecticGeometry.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Order.Monotone.InvFunOn

/-!
# Struwe's shape and the turn near the axis, read over the height

Near the axis, the leaves of the model handle are read as curves `r = ρ (R)` over the height `R`
rather than as graphs over the radius `r`. This file reads the Struwe shape of width `1` with
value `0` at `1`, `P = struweShape 1 1 0`, in this way.

* `SymplecticGeometry.two_mul_sqrt_log_le_struweShape` and
  `SymplecticGeometry.struweShape_le_two_mul_mul_sqrt_log`: for `1 ≤ x`,
  `2 √(log x) ≤ P x ≤ 2 x √(log x)`. All three functions vanish at `1`, and their slopes
  compare on `(1, ∞)`: `1 / (x √(log x)) ≤ 1 / √(log x) ≤ 2 √(log x) + 1 / √(log x)`. So `P`
  takes every value `v > 0` on `(1, ∞)`.
* `SymplecticGeometry.struweOverR`: the inverse of `P` on `(1, ∞)`, as
  `Function.invFunOn`. For `v > 0` it is the only point `x > 1` with `P x = v`
  (`SymplecticGeometry.one_lt_struweOverR`, `SymplecticGeometry.struweShape_struweOverR`,
  `SymplecticGeometry.struweOverR_struweShape`), so near each `x > 1` it is a left inverse of
  `P` (`SymplecticGeometry.eventually_struweOverR_struweShape`); it is strictly increasing on
  `(0, ∞)` (`SymplecticGeometry.strictMonoOn_struweOverR`), at most `exp (v ^ 2 / 4)`
  (`SymplecticGeometry.struweOverR_le_exp`) by the lower bound on `P`, and tends to `1` at `0`
  from the right (`SymplecticGeometry.tendsto_struweOverR_nhdsGT_zero`).
* `SymplecticGeometry.contDiffOn_struweOverR`: it is smooth on `(0, ∞)`, as a local left inverse
  of the smooth map `P` with positive slope (`ContDiffAt.to_local_left_inverse`).
  Its slope is `√(log (struweOverR v))` (`SymplecticGeometry.hasDerivAt_struweOverR`,
  `SymplecticGeometry.deriv_struweOverR`), the inverse of the slope of `P`, and its second
  derivative is `1 / (2 struweOverR v)` (`SymplecticGeometry.iteratedDeriv_two_struweOverR`),
  from Struwe's equation for `P` and `ContDiffAt.iteratedDeriv_two_to_local_left_inverse`. So
  `ρ = struweOverR` solves `ρ ρ'' = 1 / 2`
  (`SymplecticGeometry.struweOverR_mul_iteratedDeriv_two`), Struwe's equation read over the
  height.

The leaf near the axis leaves its cylinder by a turn `Q`, a function of `v = y - c` for the
height `y` over the leaf's width and a shift `c`. It is built from two ramps of slope `1 / 18`
(`Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le`), `f₁` on `[-2 / 9, 0]` and `f₂` on
`[-1 / 100, 0]`, as `Q v = 999 / 1000 + f₁ v - f₁ 0 - f₂ (v - 11 / 50)`: its slope
rises from `0` to `1 / 18` on `[-2 / 9, 0]` and falls back to `0` on `[21 / 100, 11 / 50]`.

* `SymplecticGeometry.axisTurnRadius`: the constant `κ₀ = 999 / 1000 - f₁ 0` that `Q` takes on
  `(-∞, -2 / 9]`, the radius factor of the cylinders near the axis, with
  `999 / 1000 - 1 / 81 ≤ κ₀ ≤ 999 / 1000` (`SymplecticGeometry.axisTurnRadius_mem_Icc`).
* `SymplecticGeometry.exists_axisTurnProfile`: `Q` is smooth and nondecreasing, equal to `κ₀`
  on `(-∞, -2 / 9]`, to `999 / 1000 + v / 18` on `[0, 21 / 100]` and to a constant in
  `[1.0106, 1.0113]` on `[11 / 50, ∞)`; `0 ≤ Q' ≤ 1 / 18`, `Q' = 0` off `(-2 / 9, 11 / 50)`,
  `Q'' ≤ 1 / 2`, and `Q'' ≤ 0` on `[0, ∞)`. For `7 ≤ c` the curve `r = Q (y - c)` has the
  margin `1 / 5` at every `y > 0`, by `SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_iff`:
  `Q'` vanishes unless `y > c - 2 / 9 ≥ 61 / 9`, so `Q' / y ≤ 1 / 100`, and `Q'' ≤ 1 / 2` with
  `Q ≤ 1.0113` leaves room in the curvature conditions.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemma 4.31, Proposition 4.30 and Theorem 4.2.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

/-- **A lower bound on Struwe's shape of width `1`.** For `1 ≤ x`,
`2 √(log x) ≤ struweShape 1 1 0 x`: both vanish at `1`, and the slope `1 / (x √(log x))` of the
former is at most the slope `1 / √(log x)` of the latter. -/
theorem two_mul_sqrt_log_le_struweShape {x : ℝ} (hx : 1 ≤ x) :
    2 * √(log x) ≤ struweShape 1 1 0 x := by
  have hd : ∀ u : ℝ, 1 < u → HasDerivAt (fun u ↦ struweShape 1 1 0 u - 2 * √(log u))
      (1 / √(log u) - 1 / (u * √(log u))) u := fun u hu ↦ by
    have h := (hasDerivAt_struweShape one_pos le_rfl 0 hu).sub
      ((Real.hasDerivAt_sqrt_log_div one_pos hu).const_mul 2)
    simp only [div_one] at h
    convert h using 1
    have : 0 < √(log u) := sqrt_pos.2 (log_pos hu)
    field_simp
  have hm : MonotoneOn (fun u ↦ struweShape 1 1 0 u - 2 * √(log u)) (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      ((continuousOn_struweShape one_pos le_rfl 0).sub (continuousOn_const.mul
        (by simpa using Real.continuousOn_sqrt_log_div one_pos)))
      (fun u hu ↦ (hd u (by rwa [interior_Ici] at hu)).hasDerivWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, mem_Ioi] at hu
    have hS : 0 < √(log u) := sqrt_pos.2 (log_pos hu)
    rw [sub_nonneg, one_div_le_one_div (by positivity) hS]
    exact le_mul_of_one_le_left hS.le hu.le
  have h := hm self_mem_Ici hx hx
  simp only [struweShape_one_apply_self, log_one, sqrt_zero, mul_zero, sub_zero] at h
  linarith

/-- **An upper bound on Struwe's shape of width `1`.** For `1 ≤ x`,
`struweShape 1 1 0 x ≤ 2 x √(log x)`: both vanish at `1`, and the slope `1 / √(log x)` of the
former is at most the slope `2 √(log x) + 1 / √(log x)` of the latter. -/
theorem struweShape_le_two_mul_mul_sqrt_log {x : ℝ} (hx : 1 ≤ x) :
    struweShape 1 1 0 x ≤ 2 * x * √(log x) := by
  have hd : ∀ u : ℝ, 1 < u →
      HasDerivAt (fun u ↦ 2 * u * √(log u) - struweShape 1 1 0 u) (2 * √(log u)) u := by
    intro u hu
    have hS : 0 < √(log u) := sqrt_pos.2 (log_pos hu)
    have h := (((hasDerivAt_id u).const_mul 2).mul
      (Real.hasDerivAt_sqrt_log_div one_pos hu)).sub (hasDerivAt_struweShape one_pos le_rfl 0 hu)
    simp only [div_one] at h
    convert h using 1
    · ext u
      simp only [Pi.sub_apply, Pi.mul_apply, id]
    · simp only [id, mul_one]
      field_simp
      ring
  have hm : MonotoneOn (fun u ↦ 2 * u * √(log u) - struweShape 1 1 0 u) (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (((continuousOn_const.mul continuousOn_id).mul
        (by simpa using Real.continuousOn_sqrt_log_div one_pos)).sub
        (continuousOn_struweShape one_pos le_rfl 0))
      (fun u hu ↦ (hd u (by rwa [interior_Ici] at hu)).hasDerivWithinAt) fun u _ ↦ by
        positivity
  have h := hm self_mem_Ici hx hx
  simp only [struweShape_one_apply_self, log_one, sqrt_zero, mul_zero, sub_zero] at h
  linarith

/-- Struwe's shape of width `1` takes every value `v > 0` on `(1, ∞)`. -/
private theorem exists_struweShape_eq {v : ℝ} (hv : 0 < v) :
    ∃ x ∈ Ioi (1 : ℝ), struweShape 1 1 0 x = v := by
  have h₁ : 1 ≤ exp (v ^ 2 / 4) := one_le_exp (by positivity)
  have hb : v ≤ struweShape 1 1 0 (exp (v ^ 2 / 4)) := by
    refine le_trans (le_of_eq ?_) (two_mul_sqrt_log_le_struweShape h₁)
    rw [log_exp, show v ^ 2 / 4 = (v / 2) ^ 2 by ring, sqrt_sq (by positivity)]
    ring
  obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc h₁
    ((continuousOn_struweShape one_pos le_rfl 0).mono Icc_subset_Ici_self)
    ⟨by simpa using hv.le, hb⟩
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hxv⟩
  rintro rfl
  rw [struweShape_one_apply_self] at hxv
  exact hv.ne hxv

/-- **Struwe's shape read over the height**: the inverse of the Struwe shape of width `1` with
value `0` at `1`, `struweShape 1 1 0`, on `(1, ∞)`. For `v > 0` it is the point `x > 1` with
`struweShape 1 1 0 x = v`; its value at `v ≤ 0` is not meaningful. -/
def struweOverR : ℝ → ℝ :=
  Function.invFunOn (struweShape 1 1 0) (Ioi 1)

theorem struweOverR_def : struweOverR = Function.invFunOn (struweShape 1 1 0) (Ioi 1) := (rfl)

/-- For `v > 0`, `struweOverR v > 1`. -/
theorem one_lt_struweOverR {v : ℝ} (hv : 0 < v) : 1 < struweOverR v := by
  rw [struweOverR_def]
  exact (Function.invFunOn_pos (exists_struweShape_eq hv)).1

/-- For `v > 0`, Struwe's shape takes the value `v` at `struweOverR v`. -/
theorem struweShape_struweOverR {v : ℝ} (hv : 0 < v) :
    struweShape 1 1 0 (struweOverR v) = v := by
  rw [struweOverR_def]
  exact (Function.invFunOn_pos (exists_struweShape_eq hv)).2

/-- For `x > 1`, `struweOverR` recovers `x` from the value of Struwe's shape there. -/
theorem struweOverR_struweShape {x : ℝ} (hx : 1 < x) :
    struweOverR (struweShape 1 1 0 x) = x := by
  rw [struweOverR_def]
  exact ((strictMonoOn_struweShape one_pos le_rfl 0).injOn.mono Ioi_subset_Ici_self
    ).leftInvOn_invFunOn hx

/-- Near each `x > 1`, `struweOverR` is a left inverse of Struwe's shape. -/
theorem eventually_struweOverR_struweShape {x : ℝ} (hx : 1 < x) :
    ∀ᶠ y in 𝓝 x, struweOverR (struweShape 1 1 0 y) = y := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact struweOverR_struweShape hy

/-- `struweOverR` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_struweOverR : StrictMonoOn struweOverR (Ioi 0) := by
  rw [struweOverR_def]
  exact ((strictMonoOn_struweShape one_pos le_rfl 0).mono Ioi_subset_Ici_self).invFunOn.mono
    fun v (hv : 0 < v) ↦ ⟨struweOverR v, one_lt_struweOverR hv, struweShape_struweOverR hv⟩

/-- For `v > 0`, `struweOverR v ≤ exp (v ^ 2 / 4)`, from `2 √(log x) ≤ struweShape 1 1 0 x`. -/
theorem struweOverR_le_exp {v : ℝ} (hv : 0 < v) : struweOverR v ≤ exp (v ^ 2 / 4) := by
  have h₁ := one_lt_struweOverR hv
  have h := two_mul_sqrt_log_le_struweShape h₁.le
  rw [struweShape_struweOverR hv] at h
  refine (log_le_iff_le_exp (zero_lt_one.trans h₁)).1 ?_
  nlinarith [sq_sqrt (log_pos h₁).le, sqrt_nonneg (log (struweOverR v))]

/-- `struweOverR v` tends to `1` as `v` tends to `0` from the right. -/
theorem tendsto_struweOverR_nhdsGT_zero : Tendsto struweOverR (𝓝[>] 0) (𝓝 1) := by
  have hexp : Tendsto (fun v : ℝ ↦ exp (v ^ 2 / 4)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun v : ℝ ↦ exp (v ^ 2 / 4) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    exact (one_lt_struweOverR hv).le
  · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    exact struweOverR_le_exp hv

/-- `struweOverR` is smooth on `(0, ∞)`. -/
theorem contDiffOn_struweOverR : ContDiffOn ℝ ∞ struweOverR (Ioi 0) := by
  intro v (hv : 0 < v)
  have hx := one_lt_struweOverR hv
  have hd := hasDerivAt_struweShape one_pos le_rfl 0 hx
  rw [div_one] at hd
  have h := ((contDiffOn_struweShape (n := ⊤) one_pos le_rfl 0).contDiffAt (Ioi_mem_nhds hx)
    ).to_local_left_inverse (hd.hasFDerivAt_equiv (one_div_pos.2 (sqrt_pos.2 (log_pos hx))).ne')
    (by simp)
    (eventually_struweOverR_struweShape hx)
  rw [struweShape_struweOverR hv] at h
  exact h.contDiffWithinAt

/-- For `v > 0`, the slope of `struweOverR` at `v` is `√(log (struweOverR v))`, the inverse of
the slope of Struwe's shape at `struweOverR v`. -/
theorem hasDerivAt_struweOverR {v : ℝ} (hv : 0 < v) :
    HasDerivAt struweOverR (√(log (struweOverR v))) v := by
  have hx := one_lt_struweOverR hv
  have hd := (hasDerivAt_struweShape one_pos le_rfl 0 hx).deriv
  have h := (((contDiffOn_struweShape (n := 1) one_pos le_rfl 0).contDiffAt (Ioi_mem_nhds hx)
    ).hasStrictDerivAt_to_local_left_inverse one_ne_zero
    (by simpa [hd] using (sqrt_pos.2 (log_pos hx)).ne')
    (eventually_struweOverR_struweShape hx)).hasDerivAt
  rwa [struweShape_struweOverR hv, hd, div_one, one_div, inv_inv] at h

/-- For `v > 0`, the slope of `struweOverR` at `v` is `√(log (struweOverR v))`. -/
theorem deriv_struweOverR {v : ℝ} (hv : 0 < v) :
    deriv struweOverR v = √(log (struweOverR v)) :=
  (hasDerivAt_struweOverR hv).deriv

/-- For `v > 0`, the second derivative of `struweOverR` at `v` is `1 / (2 struweOverR v)`. -/
theorem iteratedDeriv_two_struweOverR {v : ℝ} (hv : 0 < v) :
    iteratedDeriv 2 struweOverR v = 1 / (2 * struweOverR v) := by
  have hx := one_lt_struweOverR hv
  have hd := (hasDerivAt_struweShape one_pos le_rfl 0 hx).deriv
  have h := ((contDiffOn_struweShape (n := 2) one_pos le_rfl 0).contDiffAt (Ioi_mem_nhds hx)
    ).iteratedDeriv_two_to_local_left_inverse (by simpa [hd] using (sqrt_pos.2 (log_pos hx)).ne')
    (eventually_struweOverR_struweShape hx)
  rw [struweShape_struweOverR hv, iteratedDeriv_two_struweShape one_pos le_rfl 0 hx, hd,
    div_one] at h
  rw [h]
  have hS : 0 < √(log (struweOverR v)) := sqrt_pos.2 (log_pos hx)
  have : 0 < struweOverR v := zero_lt_one.trans hx
  field_simp

/-- **Struwe's equation read over the height.** For `v > 0`, `ρ = struweOverR` satisfies
`ρ v * ρ'' v = 1 / 2`. -/
theorem struweOverR_mul_iteratedDeriv_two {v : ℝ} (hv : 0 < v) :
    struweOverR v * iteratedDeriv 2 struweOverR v = 1 / 2 := by
  have : 0 < struweOverR v := zero_lt_one.trans (one_lt_struweOverR hv)
  rw [iteratedDeriv_two_struweOverR hv]
  field_simp

/-- **The radius factor `κ₀` of the cylinders near the axis.** It is `999 / 1000 - f 0`, for `f`
the ramp of `Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le` on `[-2 / 9, 0]` of slope
`1 / 18`, chosen once: the value of the turn of `SymplecticGeometry.exists_axisTurnProfile` on
`(-∞, -2 / 9]`. -/
def axisTurnRadius : ℝ :=
  999 / 1000 - (Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (a := -2 / 9) (b := 0)
    (s := 1 / 18) (by norm_num) (by norm_num)).choose 0

/-- The definition of `SymplecticGeometry.axisTurnRadius`. -/
theorem axisTurnRadius_def : axisTurnRadius = 999 / 1000 -
    (Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (a := -2 / 9) (b := 0)
      (s := 1 / 18) (by norm_num) (by norm_num)).choose 0 := (rfl)

/-- **The radius factor of the cylinders near the axis lies in
`[999 / 1000 - 1 / 81, 999 / 1000]`.** -/
theorem axisTurnRadius_mem_Icc : axisTurnRadius ∈ Icc (999 / 1000 - 1 / 81) (999 / 1000) := by
  obtain ⟨-, -, -, -, -, -, -, hnn, hle, -, -⟩ :=
    (Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (a := -2 / 9) (b := 0)
      (s := 1 / 18) (by norm_num) (by norm_num)).choose_spec
  have h1 := hle 0
  have h0 := hnn 0
  rw [axisTurnRadius_def]
  norm_num at h1 ⊢
  constructor <;> linarith

/-- The margin `1 / 5` of the curve `r = Q (y - c)` over the height, for a turn `Q` with the
bounds of `SymplecticGeometry.exists_axisTurnProfile`. -/
private theorem isShapeLevelMarginAt_axisTurn {Q : ℝ → ℝ} (hQ : ContDiff ℝ 2 Q) {c y : ℝ}
    (hc : 7 ≤ c) (hy : 0 < y) (hQ₀ : 49 / 50 ≤ Q (y - c)) (hQ₁ : Q (y - c) ≤ 1.0113)
    (hd : deriv Q (y - c) ∈ Icc 0 (1 / 18)) (hd₀ : y - c ≤ -2 / 9 → deriv Q (y - c) = 0)
    (hdd : deriv (deriv Q) (y - c) ≤ 1 / 2) :
    IsShapeLevelMarginAt (1 / 5) (shapeGraphOverR fun y ↦ Q (y - c)) (y ^ 2, Q (y - c) ^ 2) := by
  have hρ : ContDiffAt ℝ 2 (fun y ↦ Q (y - c)) y :=
    (hQ.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hD : deriv (fun y ↦ Q (y - c)) = fun y ↦ deriv Q (y - c) :=
    funext fun x ↦ deriv_comp_sub_const Q c x
  have hDD : iteratedDeriv 2 (fun y ↦ Q (y - c)) y = deriv (deriv Q) (y - c) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hD, deriv_comp_sub_const]
  have hp : 0 < Q (y - c) := by linarith
  rw [isShapeLevelMarginAt_shapeGraphOverR_iff hρ hy hp, hDD, hD]
  dsimp only
  generalize deriv Q (y - c) = a at hd hd₀
  generalize deriv (deriv Q) (y - c) = e at hdd
  generalize Q (y - c) = p at hp hQ₀ hQ₁
  obtain ⟨ha₀, ha₁⟩ := hd
  -- The slope over the height is small: `a / y ≤ 1 / 100`, as `a = 0` unless `y > c - 2 / 9`.
  have hay : a / y ≤ 1 / 100 := by
    rcases le_or_gt (y - c) (-2 / 9) with h | h
    · simp [hd₀ h]
    · rw [div_le_iff₀ hy]
      linarith
  have ha3 : a ^ 3 / y ≤ 1 / 10000 := by
    have : a ^ 3 / y = a ^ 2 * (a / y) := by ring
    rw [this]
    have : a ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith [div_nonneg ha₀ hy.le]
  have hX : 49 / 50 ≤ p⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hp]
    linarith
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have : 1 / p - 2 * (1 / 5) / p = 3 / 5 * p⁻¹ := by ring
    linarith
  · have : 1 / p - 2 * (1 / 5) * (1 + a ^ 2) / p = (3 / 5 - 2 / 5 * a ^ 2) * p⁻¹ := by ring
    have : a ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith
  · have : (1 + a ^ 2) / p - 2 * (1 / 5) * (1 + a ^ 2) / p = 3 / 5 * (1 + a ^ 2) * p⁻¹ := by
      ring
    nlinarith

/-- **The turn off the cylinders near the axis.** There is a smooth nondecreasing `Q : ℝ → ℝ`
equal to `κ₀ = SymplecticGeometry.axisTurnRadius` on `(-∞, -2 / 9]`, to `999 / 1000 + v / 18`
on `[0, 21 / 100]` and to a constant `κ₁ ∈ [1.0106, 1.0113]` on `[11 / 50, ∞)`, whose slope lies
in `[0, 1 / 18]` and vanishes outside `(-2 / 9, 11 / 50)`, and whose second derivative is at most
`1 / 2` everywhere and at most `0` on `[0, ∞)`. For `7 ≤ c` the curve `r = Q (y - c)` over the
height `y` has the margin `1 / 5` at every point `(y ^ 2, Q (y - c) ^ 2)` with `y > 0`. -/
theorem exists_axisTurnProfile :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ Monotone Q ∧ EqOn Q (fun _ ↦ axisTurnRadius) (Iic (-2 / 9)) ∧
      EqOn Q (fun v ↦ 999 / 1000 + v / 18) (Icc 0 (21 / 100)) ∧
      (∃ κ₁ ∈ Icc (1.0106 : ℝ) 1.0113, EqOn Q (fun _ ↦ κ₁) (Ici (11 / 50))) ∧
      (∀ v, deriv Q v ∈ Icc 0 (1 / 18)) ∧ (∀ v ∉ Ioo (-2 / 9) (11 / 50), deriv Q v = 0) ∧
      (∀ v, deriv (deriv Q) v ≤ 1 / 2) ∧ (∀ v, 0 ≤ v → deriv (deriv Q) v ≤ 0) ∧
      ∀ c, 7 ≤ c → ∀ y, 0 < y →
        IsShapeLevelMarginAt (1 / 5) (shapeGraphOverR fun y ↦ Q (y - c))
          (y ^ 2, Q (y - c) ^ 2) := by
  set f₁ := (Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (a := -2 / 9) (b := 0)
    (s := 1 / 18) (by norm_num) (by norm_num)).choose with hf₁def
  obtain ⟨hf₁, hf₁0, -, hf₁', hf₁b, hf₁I, hf₁'', hf₁nn, hf₁le, -, -⟩ :=
    (Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (a := -2 / 9) (b := 0)
      (s := 1 / 18) (by norm_num) (by norm_num)).choose_spec
  rw [← hf₁def] at hf₁ hf₁0 hf₁' hf₁b hf₁I hf₁'' hf₁nn hf₁le
  obtain ⟨f₂, hf₂, hf₂0, hf₂m, hf₂', hf₂b, hf₂I, -, hf₂nn, hf₂le, -, -⟩ :=
    Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (a := -1 / 100) (b := 0)
      (s := 1 / 18) (by norm_num) (by norm_num)
  have hκ : axisTurnRadius = 999 / 1000 - f₁ 0 := axisTurnRadius_def
  set Q : ℝ → ℝ := fun v ↦ 999 / 1000 + f₁ v - f₁ 0 - f₂ (v - 11 / 50) with hQdef
  have hf₁d : Differentiable ℝ f₁ := hf₁.differentiable (by simp)
  have hf₂d : Differentiable ℝ f₂ := hf₂.differentiable (by simp)
  have hQ : ContDiff ℝ ∞ Q := by
    have := hf₂.comp (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun v : ℝ ↦ v - 11 / 50)
    exact ((contDiff_const.add hf₁).sub contDiff_const).sub this
  have hQd : ∀ v, deriv Q v = deriv f₁ v - deriv f₂ (v - 11 / 50) := fun v ↦ by
    have h₂ := ((hf₂d (v - 11 / 50)).hasDerivAt).comp_sub_const v (11 / 50)
    exact ((((hf₁d v).hasDerivAt.const_add (999 / 1000)).sub_const (f₁ 0)).sub h₂).deriv
  have hQdd : ∀ v, deriv (deriv Q) v = deriv (deriv f₁) v - deriv (deriv f₂) (v - 11 / 50) :=
    fun v ↦ by
      have h₁ := ((hf₁.of_le (by simp)).differentiable_deriv_two v).hasDerivAt
      have h₂ := (((hf₂.of_le (by simp)).differentiable_deriv_two (v - 11 / 50)).hasDerivAt
        ).comp_sub_const v (11 / 50)
      rw [show deriv Q = fun v ↦ deriv f₁ v - deriv f₂ (v - 11 / 50) from funext hQd]
      exact (h₁.sub h₂).deriv
  have hf₂'' : ∀ x, 0 ≤ deriv (deriv f₂) x := fun x ↦ hf₂m.deriv_nonneg
  have hf₁''0 : ∀ v, 0 ≤ v → deriv (deriv f₁) v = 0 := fun v hv ↦
    deriv_eq_zero_of_eventually_nhdsGE (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hf₁b (mem_Ici.2 (hv.trans hx)), hf₁b (mem_Ici.2 hv)])
  have hQ'I : ∀ v, deriv Q v ∈ Icc 0 (1 / 18) := fun v ↦ by
    rw [hQd]
    rcases le_or_gt v (21 / 100) with h | h
    · rw [hf₂' (show v - 11 / 50 ≤ -1 / 100 by linarith)]
      simpa using hf₁I v
    · rw [hf₁b (show (0 : ℝ) ≤ v by linarith)]
      have := hf₂I (v - 11 / 50)
      constructor <;> linarith [this.1, this.2]
  have hQm : Monotone Q := monotone_of_deriv_nonneg (hQ.differentiable (by simp))
    fun v ↦ (hQ'I v).1
  have hQ0 : EqOn Q (fun _ ↦ axisTurnRadius) (Iic (-2 / 9)) := fun v hv ↦ by
    have hv : v ≤ -2 / 9 := hv
    simp only [hQdef, hf₁0 (mem_Iic.2 hv), hf₂0 (show v - 11 / 50 ≤ -1 / 100 by linarith), hκ]
    ring
  -- A function of slope `1 / 18` on `[0, ∞)` is affine there.
  have hlin : ∀ f : ℝ → ℝ, Differentiable ℝ f → EqOn (deriv f) (fun _ ↦ 1 / 18) (Ici 0) →
      ∀ v, 0 ≤ v → f v = f 0 + v / 18 := fun f hf h v hv ↦ by
    have := constant_of_has_deriv_right_zero (f := fun x ↦ f x - x / 18) (a := 0) (b := v)
      (hf.continuous.sub (continuous_id.div_const _)).continuousOn (fun x hx ↦ by
        have := ((hf x).hasDerivAt.sub ((hasDerivAt_id x).div_const 18)).hasDerivWithinAt
          (s := Ici x)
        rwa [h (mem_Ici.2 hx.1), sub_self] at this) v ⟨hv, le_rfl⟩
    linarith
  have hf₁a := hlin f₁ hf₁d hf₁b
  have hf₂a := hlin f₂ hf₂d hf₂b
  set κ₁ := 999 / 1000 + 11 / 900 - f₂ 0 with hκ₁
  have hQ1 : EqOn Q (fun _ ↦ κ₁) (Ici (11 / 50)) := fun v hv ↦ by
    have hv : 11 / 50 ≤ v := hv
    simp only [hQdef, hf₁a v (by linarith), hf₂a (v - 11 / 50) (by linarith), hκ₁]
    ring
  have hκ₁I : κ₁ ∈ Icc (1.0106 : ℝ) 1.0113 := by
    have := hf₂le 0
    have := hf₂nn 0
    norm_num at this ⊢
    constructor <;> linarith
  have hκI := axisTurnRadius_mem_Icc
  refine ⟨Q, hQ, hQm, hQ0, fun v hv ↦ ?_, ⟨κ₁, hκ₁I, hQ1⟩, hQ'I, fun v hv ↦ ?_, fun v ↦ ?_,
    fun v hv ↦ ?_, fun c hc y hy ↦ ?_⟩
  · simp only [hQdef, hf₁a v hv.1, hf₂0 (show v - 11 / 50 ≤ -1 / 100 by linarith [hv.2])]
    ring
  · rw [hQd]
    simp only [mem_Ioo, not_and_or, not_lt] at hv
    rcases hv with h | h
    · rw [hf₁' (mem_Iic.2 h), hf₂' (show v - 11 / 50 ≤ -1 / 100 by linarith), sub_zero]
    · rw [hf₁b (show (0 : ℝ) ≤ v by linarith), hf₂b (show (0 : ℝ) ≤ v - 11 / 50 by linarith),
        sub_self]
  · rw [hQdd]
    have := hf₁'' v
    norm_num at this
    linarith [hf₂'' (v - 11 / 50)]
  · rw [hQdd, hf₁''0 v hv]
    linarith [hf₂'' (v - 11 / 50)]
  · refine isShapeLevelMarginAt_axisTurn (hQ.of_le (by simp)) hc hy ?_ ?_ (hQ'I _) ?_ ?_
    · have h := hQm (min_le_left (y - c) (-2 / 9))
      rw [hQ0 (mem_Iic.2 (min_le_right _ _))] at h
      norm_num at hκI
      linarith [hκI.1]
    · have h := hQm (le_max_left (y - c) (11 / 50))
      rw [hQ1 (mem_Ici.2 (le_max_right _ _))] at h
      linarith [hκ₁I.2]
    · intro h
      rw [hQd]
      simp only [hf₁' (mem_Iic.2 h), hf₂' (show y - c - 11 / 50 ≤ -1 / 100 by linarith),
        sub_zero]
    · rw [hQdd]
      have := hf₁'' (y - c)
      norm_num at this
      linarith [hf₂'' (y - c - 11 / 50)]

end SymplecticGeometry

end
