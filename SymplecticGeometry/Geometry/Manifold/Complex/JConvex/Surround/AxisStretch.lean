/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedMin
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape

import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Analysis.Calculus.Deriv.EventuallyConst
import SymplecticGeometry.Analysis.Calculus.Deriv.Inverse
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import SymplecticGeometry.Analysis.SpecialFunctions.ConcaveTruncation
import SymplecticGeometry.Analysis.SpecialFunctions.Log.Deriv
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.JoinMargin
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.StruweStretch
import SymplecticGeometry.Order.Monotone.Basic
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
* `SymplecticGeometry.isShapeLevelMarginAt_struweOverR_of_le_exp`: for `7 ≤ c`, `0 < v` and
  `struweOverR v ≤ exp (9 / c ^ 2)`, the curve `r = struweOverR (y - c)` over the height has the
  margin `1 / 10` at `y = c + v`. As `struweShape 1 1 c = c + P`, this curve is, near the point,
  the graph of `struweShape 1 1 c` read the other way, so the margin of
  `SymplecticGeometry.isShapeLevelMarginAt_struweShape_of_le_exp` passes to it by
  `SymplecticGeometry.isShapeLevelMarginAt_iff_of_curve`.

The leaf near the axis leaves its cylinder by a turn `Q`, a function of `v = y - c` for the
height `y` over the leaf's width and a shift `c`. It is built from two ramps of slope `1 / 18`
(`Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le`), `f₁` on `[-2 / 9, 0]` and `f₂` on
`[-1 / 100, 0]`, as `Q v = 999 / 1000 + f₁ v - f₁ 0 - f₂ (v - 11 / 50)`: its slope
rises from `0` to `1 / 18` on `[-2 / 9, 0]` and falls back to `0` on `[21 / 100, 11 / 50]`.

* `SymplecticGeometry.axisTurnRadius`: the constant `κ₀ = 999 / 1000 - f₁ 0` that `Q` takes on
  `(-∞, -2 / 9]`, the radius factor of the cylinders near the axis. As
  `f₁ x = (x - TauCeti.concaveTruncation (-2 / 9) 0 x) / 18`, it is defined in closed form as
  `999 / 1000 + TauCeti.concaveTruncation (-2 / 9) 0 0 / 18`, and the bounds on the truncation
  (`TauCeti.concaveTruncation_le_self`, `TauCeti.sub_sq_div_le_concaveTruncation`) give
  `999 / 1000 - 1 / 81 ≤ κ₀ ≤ 999 / 1000` (`SymplecticGeometry.axisTurnRadius_mem_Icc`).
* `SymplecticGeometry.exists_axisTurnProfile`: `Q` is smooth and nondecreasing, equal to `κ₀`
  on `(-∞, -2 / 9]`, to `999 / 1000 + v / 18` on `[0, 21 / 100]` and to a constant in
  `[1.0106, 1.0113]` on `[11 / 50, ∞)`; `0 ≤ Q' ≤ 1 / 18`, `Q' = 0` off `(-2 / 9, 11 / 50)`,
  `Q'' ≤ 1 / 2`, and `Q'' ≤ 0` on `[0, ∞)`. For `7 ≤ c` the curve `r = Q (y - c)` has the
  margin `1 / 5` at every `y > 0`, by `SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_iff`:
  `Q'` vanishes unless `y > c - 2 / 9 ≥ 61 / 9`, so `Q' / y ≤ 1 / 100`, and `Q'' ≤ 1 / 2` with
  `Q ≤ 1.0113` leaves room in the curvature conditions. Its witness is
  `SymplecticGeometry.axisTurn`, written in closed form through the truncation, and each of these
  properties is also a lemma about `axisTurn` (`SymplecticGeometry.contDiff_axisTurn`,
  `SymplecticGeometry.axisTurn_eqOn_Ici`, `SymplecticGeometry.isShapeLevelMarginAt_axisTurn_sub`
  and their neighbours), with the end value written as `axisTurn (11 / 50)`.

The leaf near the axis joins the turn to the Struwe piece by a smoothed minimum of width
`w = 1 / 2000`.

* `SymplecticGeometry.axisLeaf`: `v ↦ smoothedMin w (σ̂ v) (axisTurn v)`, where
  `σ̂ = SymplecticGeometry.struweOverRClamp` is `struweOverR` on `(0, ∞)` and `1` on `(-∞, 0]`.
* Its values. Below `v = 1 / 1000` the turn is at most `1 - w`, so the leaf is the turn there
  (`SymplecticGeometry.axisLeaf_eventuallyEq_axisTurn`): the kink of `σ̂` at `0` is never seen,
  the leaf is the cylinder `κ₀` on `(-∞, -2 / 9]` (`SymplecticGeometry.axisLeaf_eqOn_Iic`) and
  stays at most `1 - 2 w` on `(-∞, 0]` (`SymplecticGeometry.axisLeaf_le_of_nonpos`). On
  `[1 / 10, 3 / 20]` the turn `999 / 1000 + v / 18` is more than `w` above
  `struweOverR v ≤ exp (v ^ 2 / 4)`, so the leaf is `struweOverR`
  (`SymplecticGeometry.axisLeaf_eqOn_struweOverR`).
* `SymplecticGeometry.contDiff_axisLeaf`: it is smooth, as the turn near `(-∞, 0]` and as a
  smoothed minimum of smooth functions on `(0, ∞)`.
* Its bounds: values in `[0.986, 1.0113]` (`SymplecticGeometry.axisLeaf_mem_Icc`), slope in
  `[0, 0.109]` (`SymplecticGeometry.deriv_axisLeaf_mem_Icc`), and slope `0` outside
  `(-2 / 9, 11 / 50)` (`SymplecticGeometry.deriv_axisLeaf_eq_zero`). Where the two pieces are
  within `w`, `struweOverR v ≤ 1.0118`, so its slope is at most `0.1087`
  (`SymplecticGeometry.deriv_struweOverR_le`); from `v = 11 / 50` on, `struweOverR v > 1.0118`
  (`SymplecticGeometry.lt_struweOverR_of_le`), so the leaf is the turn, which is flat there.
* `SymplecticGeometry.isShapeLevelMarginAt_axisLeaf`: for `c ∈ [7, 8]` the curve
  `r = axisLeaf (y - c)` has the margin `1 / 10` at every `y > 0`. Near `y - c ≤ 0` it is the
  turn; for `y - c > 0`,
  `SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`
  needs the margins of the two pieces only where they are within `w`, where
  `struweOverR ≤ 1.0118 ≤ exp (9 / c ^ 2)` and both slopes are small.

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

/-- `struweOverR` is smooth at every `v > 0`. -/
theorem contDiffAt_struweOverR {v : ℝ} (hv : 0 < v) : ContDiffAt ℝ ∞ struweOverR v :=
  contDiffOn_struweOverR.contDiffAt (Ioi_mem_nhds hv)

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

/-- **The slope of `struweOverR` near its start.** For `v > 0` with `struweOverR v ≤ 1.0118`,
the slope `√(log (struweOverR v))` of `struweOverR` at `v` is at most `0.1087`, as
`log x ≤ x - 1`. -/
theorem deriv_struweOverR_le {v : ℝ} (hv : 0 < v) (h : struweOverR v ≤ 1.0118) :
    deriv struweOverR v ≤ 0.1087 := by
  rw [deriv_struweOverR hv, show (0.1087 : ℝ) = √(0.1087 ^ 2) by rw [sqrt_sq (by norm_num)]]
  refine sqrt_le_sqrt ?_
  have := log_le_sub_one_of_pos (zero_lt_one.trans (one_lt_struweOverR hv))
  norm_num at h ⊢
  linarith

/-- **`struweOverR` has left `[1, 1.0118]` by `v = 11 / 50`.** For `11 / 50 ≤ v`,
`1.0118 < struweOverR v`: otherwise `v = struweShape 1 1 0 (struweOverR v)` would be at most
`2 * 1.0118 * 0.1087 < 11 / 50`, by the upper bound `2 x √(log x)` on Struwe's shape. -/
theorem lt_struweOverR_of_le {v : ℝ} (hv : 11 / 50 ≤ v) : 1.0118 < struweOverR v := by
  have hv₀ : 0 < v := by linarith
  by_contra! h
  have h₁ := one_lt_struweOverR hv₀
  have hs := deriv_struweOverR_le hv₀ h
  rw [deriv_struweOverR hv₀] at hs
  have hP := struweShape_le_two_mul_mul_sqrt_log h₁.le
  rw [struweShape_struweOverR hv₀] at hP
  have : struweOverR v * √(log (struweOverR v)) ≤ 1.0118 * 0.1087 :=
    mul_le_mul h hs (sqrt_nonneg _) (by norm_num)
  norm_num at this hv
  linarith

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

/-- **The margin of Struwe's shape read over the height.** For `7 ≤ c`, `0 < v` and
`struweOverR v ≤ exp (9 / c ^ 2)`, the curve `r = struweOverR (y - c)` over the height `y` has
the margin `1 / 10` at its point `((c + v) ^ 2, struweOverR v ^ 2)`. -/
theorem isShapeLevelMarginAt_struweOverR_of_le_exp {c v : ℝ} (hc : 7 ≤ c) (hv : 0 < v)
    (hσ : struweOverR v ≤ exp (9 / c ^ 2)) :
    IsShapeLevelMarginAt (1 / 10) (shapeGraphOverR fun y ↦ struweOverR (y - c))
      ((c + v) ^ 2, struweOverR v ^ 2) := by
  set x := struweOverR v
  have hx : 1 < x := one_lt_struweOverR hv
  have hx₀ : 0 < x := zero_lt_one.trans hx
  set P := struweShape 1 1 c with hPdef
  -- `P = c + struweShape 1 1 0`, so `P ≥ c` on `[1, ∞)` and `P x = c + v`.
  have hP : ∀ x', 1 ≤ x' → c ≤ P x' := fun x' hx' ↦ by
    rw [hPdef, struweShape_eq_add_struweShape_zero]
    linarith [two_mul_sqrt_log_le_struweShape hx', sqrt_nonneg (log x')]
  have hPx : P x = c + v := by
    have h := struweShape_struweOverR hv
    rw [hPdef, struweShape_eq_add_struweShape_zero, h]
  have hPx₀ : 0 < P x := by linarith [hP x hx.le]
  have hPd : HasDerivAt P (1 / √(log x)) x := by
    simpa using hasDerivAt_struweShape one_pos le_rfl c hx
  have hPc : ContDiffAt ℝ 2 P x :=
    (contDiffOn_struweShape (n := 2) one_pos le_rfl c).contDiffAt (Ioi_mem_nhds hx)
  have hsx : √(x ^ 2) = x := sqrt_sq hx₀.le
  have hsP : √(P x ^ 2) = P x := sqrt_sq hPx₀.le
  -- The curve `γ` runs along the graph of `P`; it is also the curve `r = struweOverR (y - c)`.
  set γ : ℝ → ℝ × ℝ := fun x' ↦ (P x' ^ 2, x' ^ 2) with hγdef
  have hγx : γ x = ((c + v) ^ 2, x ^ 2) := by simp only [hγdef, hPx]
  have hγ : ContDiffAt ℝ 2 γ x := (hPc.pow 2).prodMk (contDiffAt_id.pow 2)
  have hγ' : deriv γ x ≠ 0 := by
    rw [((hPd.fun_pow 2).prodMk (hasDerivAt_pow 2 x)).deriv]
    intro h
    have := congrArg Prod.snd h
    norm_num at this
    exact hx₀.ne' this
  have hH : ContDiffAt ℝ 2 (shapeGraph P) (γ x) :=
    contDiffAt_shapeGraph (by rwa [hsx]) (by positivity) (by positivity)
  have hσc : ContDiffAt ℝ 2 (fun y ↦ struweOverR (y - c)) (√(P x ^ 2)) := by
    have h : ContDiffAt ℝ 2 struweOverR (P x - c) := by
      rw [hPx, add_sub_cancel_left]
      exact (contDiffOn_struweOverR.contDiffAt (Ioi_mem_nhds hv)).of_le (by simp)
    rw [hsP]
    exact h.comp (P x) (contDiffAt_id.sub contDiffAt_const)
  have hH' : ContDiffAt ℝ 2 (shapeGraphOverR fun y ↦ struweOverR (y - c)) (γ x) :=
    contDiffAt_shapeGraphOverR hσc (by positivity) (by positivity)
  have hpos : 0 < fderiv ℝ (shapeGraph P) (γ x) (0, 1) := by
    have hPd' : DifferentiableAt ℝ P (√(x ^ 2)) := by
      rw [hsx]
      exact hPd.differentiableAt
    rw [fderiv_shapeGraph_apply hPd' (by positivity) (by positivity), hsx, hPd.deriv]
    have : 0 < √(log x) := sqrt_pos.2 (log_pos hx)
    simp only [neg_zero, zero_div, zero_add, one_mul]
    positivity
  have hpos' : 0 < fderiv ℝ (shapeGraphOverR fun y ↦ struweOverR (y - c)) (γ x) (0, 1) := by
    rw [fderiv_shapeGraphOverR_apply (hσc.differentiableAt two_ne_zero) (by positivity)
      (by positivity), hsx]
    simp only [neg_zero, zero_mul, zero_div, zero_add]
    positivity
  -- Both functions vanish along `γ` on `(1, ∞)`.
  have hzero : ∀ x', 1 < x' → shapeGraph P (γ x') = 0 :=
    fun x' hx' ↦ shapeGraph_sq_sq (by linarith [hP x' hx'.le]) (by linarith)
  have hzero' : ∀ x', 1 < x' → shapeGraphOverR (fun y ↦ struweOverR (y - c)) (γ x') = 0 := by
    intro x' hx'
    have h : struweOverR (P x' - c) = x' := by
      rw [hPdef, struweShape_eq_add_struweShape_zero, add_sub_cancel_left,
        struweOverR_struweShape hx']
    simpa [hγdef, h] using shapeGraphOverR_sq_sq (ρ := fun y ↦ struweOverR (y - c))
      (R := P x') (by linarith [hP x' hx'.le]) (by rw [h]; linarith)
  have hnear : ∀ᶠ x' in 𝓝[≥] x, 1 < x' := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)
  have hm := isShapeLevelMarginAt_struweShape_of_le_exp (δ := 1) (c := c) one_pos (by linarith)
    (r := x) ⟨hx, by simpa using hσ⟩
  rw [← hγx]
  refine (isShapeLevelMarginAt_iff_of_curve hγ hγ' hH hH' hpos hpos' ?_ ?_).1 hm
  · filter_upwards [hnear] with x' hx'
    rw [hzero x' hx', hzero x hx]
  · filter_upwards [hnear] with x' hx'
    rw [hzero' x' hx', hzero' x hx]

/-- **The radius factor `κ₀` of the cylinders near the axis.** It is
`999 / 1000 + TauCeti.concaveTruncation (-2 / 9) 0 0 / 18`, that is `999 / 1000 - f 0` for the
ramp `f x = (x - TauCeti.concaveTruncation (-2 / 9) 0 x) / 18` of
`Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le` on `[-2 / 9, 0]` of slope `1 / 18`: the value
of the turn of `SymplecticGeometry.exists_axisTurnProfile` on `(-∞, -2 / 9]`. -/
def axisTurnRadius : ℝ :=
  999 / 1000 + TauCeti.concaveTruncation (-2 / 9) 0 0 / 18

/-- The definition of `SymplecticGeometry.axisTurnRadius`. -/
theorem axisTurnRadius_def :
    axisTurnRadius = 999 / 1000 + TauCeti.concaveTruncation (-2 / 9) 0 0 / 18 := (rfl)

/-- **The radius factor of the cylinders near the axis lies in
`[999 / 1000 - 1 / 81, 999 / 1000]`.** -/
theorem axisTurnRadius_mem_Icc : axisTurnRadius ∈ Icc (999 / 1000 - 1 / 81) (999 / 1000) := by
  have h₁ := TauCeti.concaveTruncation_le_self (a := -2 / 9) (b := 0) (by norm_num) 0
  have h₀ := TauCeti.sub_sq_div_le_concaveTruncation (a := -2 / 9) (b := 0) (by norm_num) 0
  rw [axisTurnRadius_def]
  norm_num at h₀ h₁ ⊢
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

/-- The ramp on `[-2 / 9, 0]` of slope `1 / 18` of
`Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le`, whose value at `0` gives
`SymplecticGeometry.axisTurnRadius`. -/
private def axisTurnRamp₁ (x : ℝ) : ℝ :=
  1 / 18 * (x - TauCeti.concaveTruncation (-2 / 9) 0 x)

private theorem axisTurnRamp₁_def (x : ℝ) :
    axisTurnRamp₁ x = 1 / 18 * (x - TauCeti.concaveTruncation (-2 / 9) 0 x) :=
  (rfl)

/-- The ramp on `[-1 / 100, 0]` of slope `1 / 18` of
`Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le`. -/
private def axisTurnRamp₂ (x : ℝ) : ℝ :=
  1 / 18 * (x - TauCeti.concaveTruncation (-1 / 100) 0 x)

private theorem axisTurnRamp₂_def (x : ℝ) :
    axisTurnRamp₂ x = 1 / 18 * (x - TauCeti.concaveTruncation (-1 / 100) 0 x) :=
  (rfl)

private theorem axisTurnRadius_eq : axisTurnRadius = 999 / 1000 - axisTurnRamp₁ 0 := by
  rw [axisTurnRadius_def, axisTurnRamp₁_def]
  ring

private theorem axisTurnRamp₁_spec : ContDiff ℝ ∞ axisTurnRamp₁ ∧
    EqOn axisTurnRamp₁ (fun _ ↦ 0) (Iic (-2 / 9)) ∧ Monotone (deriv axisTurnRamp₁) ∧
    EqOn (deriv axisTurnRamp₁) (fun _ ↦ 0) (Iic (-2 / 9)) ∧
    EqOn (deriv axisTurnRamp₁) (fun _ ↦ 1 / 18) (Ici 0) ∧
    (∀ x, deriv axisTurnRamp₁ x ∈ Icc 0 (1 / 18)) ∧
    (∀ x, deriv (deriv axisTurnRamp₁) x ≤ 2 * (1 / 18) / (0 - -2 / 9)) ∧
    (∀ x, 0 ≤ axisTurnRamp₁ x) ∧
    (∀ x, axisTurnRamp₁ x ≤ 1 / 18 * (x - -2 / 9) ^ 2 / (0 - -2 / 9)) ∧
    (∀ x, 1 / 18 * (x - 0) ≤ axisTurnRamp₁ x) ∧
    (∀ x, -2 / 9 ≤ x → axisTurnRamp₁ x ≤ 1 / 18 * (x - -2 / 9)) ∧
    ∀ x, 0 ≤ x → axisTurnRamp₁ x = axisTurnRamp₁ 0 + 1 / 18 * (x - 0) := by
  obtain ⟨f, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, rfl⟩ :=
    Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (a := -2 / 9) (b := 0) (s := 1 / 18)
      (by norm_num) (by norm_num)
  rw [funext axisTurnRamp₁_def]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩

private theorem axisTurnRamp₂_spec : ContDiff ℝ ∞ axisTurnRamp₂ ∧
    EqOn axisTurnRamp₂ (fun _ ↦ 0) (Iic (-1 / 100)) ∧ Monotone (deriv axisTurnRamp₂) ∧
    EqOn (deriv axisTurnRamp₂) (fun _ ↦ 0) (Iic (-1 / 100)) ∧
    EqOn (deriv axisTurnRamp₂) (fun _ ↦ 1 / 18) (Ici 0) ∧
    (∀ x, deriv axisTurnRamp₂ x ∈ Icc 0 (1 / 18)) ∧
    (∀ x, deriv (deriv axisTurnRamp₂) x ≤ 2 * (1 / 18) / (0 - -1 / 100)) ∧
    (∀ x, 0 ≤ axisTurnRamp₂ x) ∧
    (∀ x, axisTurnRamp₂ x ≤ 1 / 18 * (x - -1 / 100) ^ 2 / (0 - -1 / 100)) ∧
    (∀ x, 1 / 18 * (x - 0) ≤ axisTurnRamp₂ x) ∧
    (∀ x, -1 / 100 ≤ x → axisTurnRamp₂ x ≤ 1 / 18 * (x - -1 / 100)) ∧
    ∀ x, 0 ≤ x → axisTurnRamp₂ x = axisTurnRamp₂ 0 + 1 / 18 * (x - 0) := by
  obtain ⟨f, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, rfl⟩ :=
    Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (a := -1 / 100) (b := 0) (s := 1 / 18)
      (by norm_num) (by norm_num)
  rw [funext axisTurnRamp₂_def]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩

private theorem axisTurnRamp₁_eq {v : ℝ} (hv : 0 ≤ v) :
    axisTurnRamp₁ v = axisTurnRamp₁ 0 + 1 / 18 * (v - 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := axisTurnRamp₁_spec
  exact h v hv

private theorem axisTurnRamp₂_eq {v : ℝ} (hv : 0 ≤ v) :
    axisTurnRamp₂ v = axisTurnRamp₂ 0 + 1 / 18 * (v - 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := axisTurnRamp₂_spec
  exact h v hv

/-- **The turn off the cylinders near the axis**, the witness `Q` of
`SymplecticGeometry.exists_axisTurnProfile`: `κ₀ + f₁ v - f₂ (v - 11 / 50)` for
`κ₀ = SymplecticGeometry.axisTurnRadius` and the ramps
`f₁ x = (x - TauCeti.concaveTruncation (-2 / 9) 0 x) / 18` and
`f₂ x = (x - TauCeti.concaveTruncation (-1 / 100) 0 x) / 18` of
`Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le`. -/
def axisTurn (v : ℝ) : ℝ :=
  axisTurnRadius + (v - TauCeti.concaveTruncation (-2 / 9) 0 v) / 18 -
    (v - 11 / 50 - TauCeti.concaveTruncation (-1 / 100) 0 (v - 11 / 50)) / 18

/-- The definition of `SymplecticGeometry.axisTurn`. -/
theorem axisTurn_def (v : ℝ) :
    axisTurn v = axisTurnRadius + (v - TauCeti.concaveTruncation (-2 / 9) 0 v) / 18 -
      (v - 11 / 50 - TauCeti.concaveTruncation (-1 / 100) 0 (v - 11 / 50)) / 18 :=
  (rfl)

private theorem axisTurn_eq (v : ℝ) :
    axisTurn v = 999 / 1000 + axisTurnRamp₁ v - axisTurnRamp₁ 0 - axisTurnRamp₂ (v - 11 / 50) := by
  rw [axisTurn_def, axisTurnRadius_eq, axisTurnRamp₁_def v, axisTurnRamp₂_def]
  ring

/-- The turn `SymplecticGeometry.axisTurn` is smooth. -/
theorem contDiff_axisTurn : ContDiff ℝ ∞ axisTurn := by
  have h₂ := axisTurnRamp₂_spec.1.comp
    (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun v : ℝ ↦ v - 11 / 50)
  rw [funext axisTurn_eq]
  exact ((contDiff_const.add axisTurnRamp₁_spec.1).sub contDiff_const).sub h₂

private theorem deriv_axisTurn (v : ℝ) :
    deriv axisTurn v = deriv axisTurnRamp₁ v - deriv axisTurnRamp₂ (v - 11 / 50) := by
  have h₁ := ((axisTurnRamp₁_spec.1.differentiable (by simp)) v).hasDerivAt
  have h₂ := (((axisTurnRamp₂_spec.1.differentiable (by simp)) (v - 11 / 50)).hasDerivAt
    ).comp_sub_const v (11 / 50)
  rw [funext axisTurn_eq]
  exact (((h₁.const_add (999 / 1000)).sub_const (axisTurnRamp₁ 0)).sub h₂).deriv

private theorem deriv_deriv_axisTurn (v : ℝ) : deriv (deriv axisTurn) v =
    deriv (deriv axisTurnRamp₁) v - deriv (deriv axisTurnRamp₂) (v - 11 / 50) := by
  have h₁ := ((axisTurnRamp₁_spec.1.of_le (by simp)).differentiable_deriv_two v).hasDerivAt
  have h₂ := (((axisTurnRamp₂_spec.1.of_le (by simp)).differentiable_deriv_two
    (v - 11 / 50)).hasDerivAt).comp_sub_const v (11 / 50)
  rw [funext deriv_axisTurn]
  exact (h₁.sub h₂).deriv

/-- On `(-∞, -2 / 9]` the turn is the cylinder radius `SymplecticGeometry.axisTurnRadius`. -/
theorem axisTurn_eqOn_Iic : EqOn axisTurn (fun _ ↦ axisTurnRadius) (Iic (-2 / 9)) :=
  fun v hv ↦ by
    have hv : v ≤ -2 / 9 := hv
    rw [axisTurn_eq, axisTurnRamp₁_spec.2.1 (mem_Iic.2 hv),
      axisTurnRamp₂_spec.2.1 (show v - 11 / 50 ≤ -1 / 100 by linarith), axisTurnRadius_eq]
    ring

/-- On `[0, 21 / 100]` the turn is `999 / 1000 + v / 18`. -/
theorem axisTurn_eqOn_Icc :
    EqOn axisTurn (fun v ↦ 999 / 1000 + v / 18) (Icc 0 (21 / 100)) := fun v hv ↦ by
  rw [axisTurn_eq, axisTurnRamp₁_eq hv.1,
    axisTurnRamp₂_spec.2.1 (show v - 11 / 50 ≤ -1 / 100 by linarith [hv.2])]
  ring

private theorem axisTurn_eq_of_le {v : ℝ} (hv : 11 / 50 ≤ v) :
    axisTurn v = 999 / 1000 + 11 / 900 - axisTurnRamp₂ 0 := by
  rw [axisTurn_eq, axisTurnRamp₁_eq (by linarith),
    axisTurnRamp₂_eq (show 0 ≤ v - 11 / 50 by linarith)]
  ring

/-- On `[11 / 50, ∞)` the turn is constant, equal to its value at `11 / 50`. -/
theorem axisTurn_eqOn_Ici : EqOn axisTurn (fun _ ↦ axisTurn (11 / 50)) (Ici (11 / 50)) :=
  fun _ hv ↦ by rw [axisTurn_eq_of_le hv, axisTurn_eq_of_le le_rfl]

/-- The constant value of the turn on `[11 / 50, ∞)` lies in `[1.0106, 1.0113]`. -/
theorem axisTurn_end_mem_Icc : axisTurn (11 / 50) ∈ Icc (1.0106 : ℝ) 1.0113 := by
  rw [axisTurn_eq_of_le le_rfl]
  obtain ⟨-, -, -, -, -, -, -, hnn, hle, -, -, -⟩ := axisTurnRamp₂_spec
  have h₁ := hle 0
  have h₀ := hnn 0
  norm_num at h₁ ⊢
  constructor <;> linarith

/-- The slope of the turn lies in `[0, 1 / 18]`. -/
theorem deriv_axisTurn_mem_Icc (v : ℝ) : deriv axisTurn v ∈ Icc 0 (1 / 18) := by
  obtain ⟨-, -, -, -, hb₁, hI₁, -⟩ := axisTurnRamp₁_spec
  obtain ⟨-, -, -, h₀₂, -, hI₂, -⟩ := axisTurnRamp₂_spec
  rw [deriv_axisTurn]
  rcases le_or_gt v (21 / 100) with h | h
  · rw [h₀₂ (show v - 11 / 50 ≤ -1 / 100 by linarith)]
    simpa using hI₁ v
  · rw [hb₁ (show (0 : ℝ) ≤ v by linarith)]
    have := hI₂ (v - 11 / 50)
    constructor <;> linarith [this.1, this.2]

/-- The slope of the turn vanishes outside `(-2 / 9, 11 / 50)`. -/
theorem deriv_axisTurn_eq_zero {v : ℝ} (hv : v ∉ Ioo (-2 / 9) (11 / 50)) :
    deriv axisTurn v = 0 := by
  obtain ⟨-, -, -, h₀₁, hb₁, -⟩ := axisTurnRamp₁_spec
  obtain ⟨-, -, -, h₀₂, hb₂, -⟩ := axisTurnRamp₂_spec
  rw [deriv_axisTurn]
  simp only [mem_Ioo, not_and_or, not_lt] at hv
  rcases hv with h | h
  · rw [h₀₁ (mem_Iic.2 h), h₀₂ (show v - 11 / 50 ≤ -1 / 100 by linarith), sub_zero]
  · rw [hb₁ (show (0 : ℝ) ≤ v by linarith), hb₂ (show (0 : ℝ) ≤ v - 11 / 50 by linarith),
      sub_self]

/-- The second derivative of the turn is at most `1 / 2`. -/
theorem deriv_deriv_axisTurn_le (v : ℝ) : deriv (deriv axisTurn) v ≤ 1 / 2 := by
  have h₁ := axisTurnRamp₁_spec.2.2.2.2.2.2.1 v
  have h₂ : 0 ≤ deriv (deriv axisTurnRamp₂) (v - 11 / 50) := axisTurnRamp₂_spec.2.2.1.deriv_nonneg
  rw [deriv_deriv_axisTurn]
  norm_num at h₁
  linarith

/-- On `[0, ∞)` the second derivative of the turn is at most `0`. -/
theorem deriv_deriv_axisTurn_nonpos {v : ℝ} (hv : 0 ≤ v) :
    deriv (deriv axisTurn) v ≤ 0 := by
  have h₁ : deriv (deriv axisTurnRamp₁) v = 0 := deriv_eq_zero_of_eventually_nhdsGE (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [axisTurnRamp₁_spec.2.2.2.2.1 (mem_Ici.2 (hv.trans hx)),
      axisTurnRamp₁_spec.2.2.2.2.1 (mem_Ici.2 hv)])
  have h₂ : 0 ≤ deriv (deriv axisTurnRamp₂) (v - 11 / 50) := axisTurnRamp₂_spec.2.2.1.deriv_nonneg
  rw [deriv_deriv_axisTurn, h₁]
  linarith

/-- The turn is nondecreasing. -/
theorem monotone_axisTurn : Monotone axisTurn :=
  monotone_of_deriv_nonneg (contDiff_axisTurn.differentiable (by simp))
    fun v ↦ (deriv_axisTurn_mem_Icc v).1

/-- The values of the turn lie in `[999 / 1000 - 1 / 81, 1.0113]`. -/
theorem axisTurn_mem_Icc (v : ℝ) : axisTurn v ∈ Icc (999 / 1000 - 1 / 81) 1.0113 :=
  ⟨axisTurnRadius_mem_Icc.1.trans (monotone_axisTurn.le_of_eqOn_Iic axisTurn_eqOn_Iic v),
    (monotone_axisTurn.ge_of_eqOn_Ici axisTurn_eqOn_Ici v).trans axisTurn_end_mem_Icc.2⟩

/-- For `7 ≤ c` the curve `r = axisTurn (y - c)` over the height `y` has the margin `1 / 5` at
every point `(y ^ 2, axisTurn (y - c) ^ 2)` with `y > 0`. -/
theorem isShapeLevelMarginAt_axisTurn_sub {c y : ℝ} (hc : 7 ≤ c) (hy : 0 < y) :
    IsShapeLevelMarginAt (1 / 5) (shapeGraphOverR fun y ↦ axisTurn (y - c))
      (y ^ 2, axisTurn (y - c) ^ 2) := by
  have h := axisTurn_mem_Icc (y - c)
  exact isShapeLevelMarginAt_axisTurn (contDiff_axisTurn.of_le (by simp)) hc hy
    (by have := h.1; norm_num at this ⊢; linarith) h.2 (deriv_axisTurn_mem_Icc _)
    (fun h ↦ deriv_axisTurn_eq_zero fun h' ↦ by linarith [h'.1]) (deriv_deriv_axisTurn_le _)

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
          (y ^ 2, Q (y - c) ^ 2) :=
  ⟨axisTurn, contDiff_axisTurn, monotone_axisTurn, axisTurn_eqOn_Iic, axisTurn_eqOn_Icc,
    ⟨_, axisTurn_end_mem_Icc, axisTurn_eqOn_Ici⟩, deriv_axisTurn_mem_Icc,
    fun _ ↦ deriv_axisTurn_eq_zero, deriv_deriv_axisTurn_le, fun _ ↦ deriv_deriv_axisTurn_nonpos,
    fun _ hc _ hy ↦ isShapeLevelMarginAt_axisTurn_sub hc hy⟩


/-- The Struwe piece `struweOverR v` for `v > 0`, clamped to `1` for `v ≤ 0`: the first argument
of the smoothed minimum `SymplecticGeometry.axisLeaf`. -/
def struweOverRClamp (v : ℝ) : ℝ :=
  if 0 < v then struweOverR v else 1

/-- The definition of `SymplecticGeometry.struweOverRClamp`. -/
theorem struweOverRClamp_def (v : ℝ) :
    struweOverRClamp v = if 0 < v then struweOverR v else 1 :=
  (rfl)

/-- For `v > 0` the clamped Struwe piece is `struweOverR v`. -/
theorem struweOverRClamp_of_pos {v : ℝ} (hv : 0 < v) :
    struweOverRClamp v = struweOverR v := by
  rw [struweOverRClamp_def, ite_eq_left hv]

/-- For `v ≤ 0` the clamped Struwe piece is `1`. -/
theorem struweOverRClamp_of_nonpos {v : ℝ} (hv : v ≤ 0) : struweOverRClamp v = 1 := by
  rw [struweOverRClamp_def, ite_eq_right hv.not_gt]

/-- The clamped Struwe piece is at least `1`. -/
theorem one_le_struweOverRClamp (v : ℝ) : 1 ≤ struweOverRClamp v := by
  rcases lt_or_ge 0 v with h | h
  · exact (struweOverRClamp_of_pos h).symm ▸ (one_lt_struweOverR h).le
  · exact (struweOverRClamp_of_nonpos h).ge

/-- Near each `v > 0` the clamped Struwe piece is `struweOverR`. -/
theorem struweOverRClamp_eventuallyEq {v : ℝ} (hv : 0 < v) :
    struweOverRClamp =ᶠ[𝓝 v] struweOverR := by
  filter_upwards [Ioi_mem_nhds hv] with x hx
  exact struweOverRClamp_of_pos hx

/-- **The leaf near the axis, of width `1`.** The smoothed minimum, of width `1 / 2000`, of the
Struwe piece `SymplecticGeometry.struweOverRClamp v` and the turn
`SymplecticGeometry.axisTurn v`. Read over the height `y = c + v`, it runs along the cylinder
`r = κ₀` for `v ≤ -2 / 9`, turns up, follows Struwe's shape on `[1 / 10, 3 / 20]`, and is the
constant end value of the turn from `v = 11 / 50` on, where Struwe's shape has passed it. -/
def axisLeaf (v : ℝ) : ℝ :=
  smoothedMin (1 / 2000) (struweOverRClamp v) (axisTurn v)

/-- The definition of `SymplecticGeometry.axisLeaf`. -/
theorem axisLeaf_def (v : ℝ) :
    axisLeaf v = smoothedMin (1 / 2000) (struweOverRClamp v) (axisTurn v) :=
  (rfl)

/-- Below `v = 1 / 1000` the turn lies at least `1 / 2000` below `1`, so the leaf is the turn. -/
private theorem axisLeaf_eqOn_Iio : EqOn axisLeaf axisTurn (Iio (1 / 1000)) := fun v hv ↦ by
  have hv : v < 1 / 1000 := hv
  have h₁ := monotone_axisTurn hv.le
  have h₂ : axisTurn (1 / 1000) = 999 / 1000 + 1 / 1000 / 18 :=
    axisTurn_eqOn_Icc ⟨by norm_num, by norm_num⟩
  rw [axisLeaf_def]
  exact smoothedMin_eq_right (by norm_num) (by linarith [one_le_struweOverRClamp v])

/-- **Near `(-∞, 0]` the leaf near the axis is the turn.** For `v < 1 / 1000`,
`SymplecticGeometry.axisLeaf` agrees with `SymplecticGeometry.axisTurn` near `v`. -/
theorem axisLeaf_eventuallyEq_axisTurn {v : ℝ} (hv : v < 1 / 1000) :
    axisLeaf =ᶠ[𝓝 v] axisTurn := by
  filter_upwards [Iio_mem_nhds hv] with x hx
  exact axisLeaf_eqOn_Iio hx

/-- **The cylinder near the axis.** On `(-∞, -2 / 9]` the leaf near the axis is the constant
`κ₀ = SymplecticGeometry.axisTurnRadius`. -/
theorem axisLeaf_eqOn_Iic : EqOn axisLeaf (fun _ ↦ axisTurnRadius) (Iic (-2 / 9)) :=
  fun v hv ↦ by
    have hv' : v ≤ -2 / 9 := hv
    rw [axisLeaf_eqOn_Iio (show v < 1 / 1000 by linarith), axisTurn_eqOn_Iic hv]

/-- **The leaf below the corner.** On `(-∞, 0]` the leaf near the axis stays at most
`999 / 1000 = 1 - 2 * (1 / 2000)`. -/
theorem axisLeaf_le_of_nonpos {v : ℝ} (hv : v ≤ 0) : axisLeaf v ≤ 999 / 1000 := by
  rw [axisLeaf_eqOn_Iio (show v < 1 / 1000 by linarith)]
  have h := monotone_axisTurn hv
  have h₀ : axisTurn 0 = 999 / 1000 + 0 / 18 := axisTurn_eqOn_Icc ⟨le_rfl, by norm_num⟩
  linarith

/-- For `v > 0` the leaf near the axis is, near `v`, the smoothed minimum of `struweOverR` and the
turn. -/
private theorem axisLeaf_eventuallyEq_smoothedMin {v : ℝ} (hv : 0 < v) :
    axisLeaf =ᶠ[𝓝 v] fun x ↦ smoothedMin (1 / 2000) (struweOverR x) (axisTurn x) := by
  filter_upwards [struweOverRClamp_eventuallyEq hv] with x hx
  rw [axisLeaf_def, hx]

/-- **The hand-over to the Struwe piece.** On `[1 / 10, 3 / 20]` the leaf near the axis is
`struweOverR`: there the turn `999 / 1000 + v / 18` lies at least `1 / 2000` above
`struweOverR v ≤ exp (v ^ 2 / 4)`. -/
theorem axisLeaf_eqOn_struweOverR : EqOn axisLeaf struweOverR (Icc (1 / 10) (3 / 20)) :=
  fun v hv ↦ by
    obtain ⟨hv₁, hv₂⟩ := hv
    have hv₀ : 0 < v := by linarith
    have hx : |v ^ 2 / 4| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have he := (abs_le.1 (abs_exp_sub_one_sub_id_le hx)).2
    have hσ := struweOverR_le_exp hv₀
    have h4 : (v ^ 2 / 4) ^ 2 ≤ 1 / 10000 := by
      rw [div_pow, ← pow_mul]
      have : v ^ 4 ≤ (3 / 20) ^ 4 := pow_le_pow_left₀ hv₀.le hv₂ 4
      norm_num at this ⊢
      linarith
    rw [axisLeaf_def, struweOverRClamp_of_pos hv₀,
      axisTurn_eqOn_Icc ⟨hv₀.le, by linarith⟩]
    refine smoothedMin_eq_left (by norm_num) ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hv₁) (sub_nonneg.2 hv₂)]

/-- **Bounds on the leaf near the axis**: its values lie in `[0.986, 1.0113]`. -/
theorem axisLeaf_mem_Icc (v : ℝ) : axisLeaf v ∈ Icc (0.986 : ℝ) 1.0113 := by
  have hQ := axisTurn_mem_Icc v
  have h₁ := one_le_struweOverRClamp v
  rw [axisLeaf_def]
  refine ⟨le_smoothedMin_of_add_le (by norm_num) ?_ ?_,
    (smoothedMin_le_right (by norm_num) _ _).trans hQ.2⟩
  · linarith
  · have := hQ.1
    norm_num at this ⊢
    linarith

/-- Where the leaf near the axis is not the turn alone, at `v > 0` with
`struweOverR v ≤ axisTurn v + 1 / 2000`, the Struwe piece is at most `1.0118`. -/
private theorem struweOverR_le_of_le_add {v : ℝ} (h : struweOverR v ≤ axisTurn v + 1 / 2000) :
    struweOverR v ≤ 1.0118 := by
  have := (axisTurn_mem_Icc v).2
  norm_num at this ⊢
  linarith

/-- **The slope of the leaf near the axis lies in `[0, 0.109]`.** Where the leaf is the turn the
slope is at most `1 / 18`; elsewhere it is at most the larger of `1 / 18` and the slope
`√(log (struweOverR v))` of the Struwe piece, where `struweOverR v ≤ 1.0118`. -/
theorem deriv_axisLeaf_mem_Icc (v : ℝ) : deriv axisLeaf v ∈ Icc (0 : ℝ) 0.109 := by
  rcases lt_or_ge v (1 / 1000) with h | h
  · rw [(axisLeaf_eventuallyEq_axisTurn h).deriv_eq]
    have := deriv_axisTurn_mem_Icc v
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have hv : 0 < v := by linarith
  have hσ := (contDiffAt_struweOverR hv).differentiableAt (by simp)
  have hQ := (contDiff_axisTurn.differentiable (by simp)) v
  have hdQ := deriv_axisTurn_mem_Icc v
  rw [(axisLeaf_eventuallyEq_smoothedMin hv).deriv_eq]
  refine ⟨deriv_smoothedMin_nonneg hσ hQ (by rw [deriv_struweOverR hv]; positivity) hdQ.1, ?_⟩
  rcases le_or_gt (struweOverR v) (axisTurn v + 1 / 2000) with h' | h'
  · refine (deriv_smoothedMin_le_max hσ hQ).trans (max_le ?_ (hdQ.2.trans (by norm_num)))
    exact (deriv_struweOverR_le hv (struweOverR_le_of_le_add h')).trans (by norm_num)
  · rw [(smoothedMin_eventuallyEq_right_of_continuousAt (by norm_num) hσ.continuousAt
      hQ.continuousAt h').deriv_eq]
    exact hdQ.2.trans (by norm_num)

/-- **The leaf near the axis is flat outside `(-2 / 9, 11 / 50)`.** Below `-2 / 9` it is the
cylinder `κ₀`; from `11 / 50` on the Struwe piece is above `1.0118`, more than `1 / 2000` above
the turn, so the leaf is the turn, which is constant there. -/
theorem deriv_axisLeaf_eq_zero {v : ℝ} (hv : v ∉ Ioo (-2 / 9) (11 / 50)) :
    deriv axisLeaf v = 0 := by
  rcases lt_or_ge v (1 / 1000) with h | h
  · rw [(axisLeaf_eventuallyEq_axisTurn h).deriv_eq, deriv_axisTurn_eq_zero hv]
  have hv₀ : 0 < v := by linarith
  have hv' : 11 / 50 ≤ v := by
    by_contra h'
    exact hv ⟨by linarith, by linarith⟩
  have hσ := (contDiffAt_struweOverR hv₀).continuousAt
  have hQ := (contDiff_axisTurn.continuous).continuousAt (x := v)
  have hlt : axisTurn v + 1 / 2000 < struweOverR v := by
    by_contra h'
    exact (lt_struweOverR_of_le hv').not_ge (struweOverR_le_of_le_add (not_lt.1 h'))
  rw [(axisLeaf_eventuallyEq_smoothedMin hv₀).deriv_eq,
    (smoothedMin_eventuallyEq_right_of_continuousAt (by norm_num) hσ hQ hlt).deriv_eq,
    deriv_axisTurn_eq_zero hv]

/-- **The leaf near the axis is smooth.** Near `(-∞, 0]` it is the turn; for `v > 0` it is the
smoothed minimum of two smooth functions. -/
theorem contDiff_axisLeaf : ContDiff ℝ ∞ axisLeaf := by
  refine contDiff_iff_contDiffAt.2 fun v ↦ ?_
  rcases lt_or_ge v (1 / 1000) with h | h
  · exact contDiff_axisTurn.contDiffAt.congr_of_eventuallyEq (axisLeaf_eventuallyEq_axisTurn h)
  have hv : 0 < v := by linarith
  exact ((contDiffAt_struweOverR hv).smoothedMin contDiff_axisTurn.contDiffAt _
    ).congr_of_eventuallyEq (axisLeaf_eventuallyEq_smoothedMin hv)

/-- **The margin of the leaf near the axis.** For `c ∈ [7, 8]` the curve `r = axisLeaf (y - c)`
over the height `y` has the margin `1 / 10` at every point `(y ^ 2, axisLeaf (y - c) ^ 2)` with
`y > 0`. Near `y - c ≤ 0` the leaf is the turn, of margin `1 / 5`; for `y - c > 0` the join of
`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp` keeps the margin
`1 / 10` of the turn and of the Struwe piece, which has it while `struweOverR ≤ exp (9 / c ^ 2)`.
-/
theorem isShapeLevelMarginAt_axisLeaf {c y : ℝ} (hc : c ∈ Icc (7 : ℝ) 8) (hy : 0 < y) :
    IsShapeLevelMarginAt (1 / 10) (shapeGraphOverR fun y ↦ axisLeaf (y - c))
      (y ^ 2, axisLeaf (y - c) ^ 2) := by
  obtain ⟨hc₇, hc₈⟩ := hc
  have hsub : Tendsto (fun y ↦ y - c) (𝓝 y) (𝓝 (y - c)) :=
    (continuous_id.sub continuous_const).tendsto y
  rcases lt_or_ge (y - c) (1 / 1000) with h | h
  · have he : (fun y ↦ axisLeaf (y - c)) =ᶠ[𝓝 y] fun y ↦ axisTurn (y - c) :=
      (axisLeaf_eventuallyEq_axisTurn h).comp_tendsto hsub
    rw [he.eq_of_nhds]
    exact ((isShapeLevelMarginAt_axisTurn_sub hc₇ hy).mono (by norm_num)).congr_of_eventuallyEq
      (he.shapeGraphOverR hy.le _)
  obtain ⟨v, rfl⟩ : ∃ v, y = c + v := ⟨y - c, by ring⟩
  rw [add_sub_cancel_left] at h ⊢
  have hv : 0 < v := by linarith
  have hσ := contDiffAt_struweOverR hv
  have hsub' : ContDiffAt ℝ ∞ (fun y ↦ y - c) (c + v) := contDiffAt_id.sub contDiffAt_const
  have h₁ : ContDiffAt ℝ 2 (fun y ↦ struweOverRClamp (y - c)) (c + v) := by
    have : ContDiffAt ℝ 2 struweOverRClamp v :=
      (hσ.congr_of_eventuallyEq (struweOverRClamp_eventuallyEq hv)).of_le (by simp)
    rw [← add_sub_cancel_left c v] at this
    exact this.comp (c + v) (hsub'.of_le (by simp))
  have h₂ : ContDiffAt ℝ 2 (fun y ↦ axisTurn (y - c)) (c + v) :=
    ((contDiff_axisTurn.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hclamp : struweOverRClamp v = struweOverR v := struweOverRClamp_of_pos hv
  have hd₁ : deriv (fun y ↦ struweOverRClamp (y - c)) (c + v) = √(log (struweOverR v)) := by
    rw [deriv_comp_sub_const, add_sub_cancel_left,
      (struweOverRClamp_eventuallyEq hv).deriv_eq, deriv_struweOverR hv]
  have hd₂ : deriv (fun y ↦ axisTurn (y - c)) (c + v) = deriv axisTurn v := by
    rw [deriv_comp_sub_const, add_sub_cancel_left]
  have hdQ := deriv_axisTurn_mem_Icc v
  have hQ := axisTurn_mem_Icc v
  have hσ₁ := one_lt_struweOverR hv
  have hm := isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp (ε := 1 / 10)
    (δ := 1 / 2000) h₁ h₂ (by linarith) (by norm_num) (by norm_num) ?_ ?_ ?_
  · simpa only [add_sub_cancel_left, ← axisLeaf_def] using hm
  · -- The Struwe piece, where it is within `1 / 2000` above the turn.
    intro hle
    simp only [add_sub_cancel_left, hclamp] at hle
    have hle' := struweOverR_le_of_le_add hle
    have hexp : struweOverR v ≤ exp (9 / c ^ 2) := by
      refine hle'.trans ((?_ : (1.0118 : ℝ) ≤ 9 / c ^ 2 + 1).trans (add_one_le_exp _))
      have : 9 / 64 ≤ 9 / c ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      norm_num at this ⊢
      linarith
    have he : (fun y ↦ struweOverRClamp (y - c)) =ᶠ[𝓝 (c + v)] fun y ↦ struweOverR (y - c) :=
      (struweOverRClamp_eventuallyEq hv).comp_tendsto (by
        simpa using (continuous_id.sub continuous_const).tendsto (c + v) (f := fun y ↦ y - c))
    simp only [add_sub_cancel_left, hclamp]
    exact (isShapeLevelMarginAt_struweOverR_of_le_exp hc₇ hv hexp).congr_of_eventuallyEq
      (he.shapeGraphOverR (by linarith) _)
  · -- The turn.
    intro _
    exact (isShapeLevelMarginAt_axisTurn_sub hc₇ (by linarith)).mono (by norm_num)
  · -- Where the two are within `1 / 2000`, both are at least `1 / 2000` and their slopes small.
    intro hnear
    simp only [add_sub_cancel_left, hclamp] at hnear
    have hle' := struweOverR_le_of_le_add (v := v) (by linarith [(abs_le.1 hnear).2])
    have hs := deriv_struweOverR_le hv hle'
    rw [deriv_struweOverR hv] at hs
    have hs₀ := sqrt_nonneg (log (struweOverR v))
    rw [hd₁, hd₂, abs_of_nonneg hs₀, abs_of_nonneg hdQ.1]
    norm_num at hQ hdQ hs ⊢
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, by nlinarith⟩

end SymplecticGeometry

end
