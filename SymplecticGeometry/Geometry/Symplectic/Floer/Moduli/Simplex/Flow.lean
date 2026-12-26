/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Convex.OrderedSimplex
public import TauCeti.Geometry.Manifold.Flow.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The flow on a simplex

The flow lines on the simplex that index broken Floer trajectories are those of the vector field
`Floer.simplexFlowField n`, `x ↦ (-π sin (π x i))_i`, which vanishes on the simplex exactly at
the vertices (`Floer.simplexFlowField_eq_zero_iff`). Each coordinate of a flow line solves
`ẏ = -π sin (π y)`, whose solution with `y 0 = y₀ ∈ [0, 1)` is
`y s = (2 / π) arctan (exp (-π² s) tan (π y₀ / 2))`, as differentiation checks, and the constant
`1` for `y₀ = 1`. So the flow `Floer.simplexFlow n` is written down coordinatewise
(`Floer.simplexFlowCoord`), without an existence theorem for ODEs; it is defined for all times,
it preserves the simplex and the order of the coordinates, and so each face of the simplex.
The field is smooth (`Floer.contMDiff_simplexFlowField`), so by uniqueness of integral curves the
explicit flow agrees on the simplex with Tau Ceti's maximal flow `TauCeti.flowOf`
(`Floer.flowOf_simplexFlowField`, proved as Tau Ceti proves `TauCeti.flowOf_dilation`, by
`TauCeti.flowOf_eq_of_isMIntegralCurve`), and it inherits from Tau Ceti's
`TauCeti.contMDiffOn_flowOf` its joint smoothness in the time and the point
(`Floer.contDiffOn_simplexFlow`), and so its joint continuity (`Floer.continuousOn_simplexFlow`).
As the time goes to `∞` each coordinate below `1` tends to `0`, and as it goes to `-∞` each
coordinate above `0` tends to `1` (`Floer.tendsto_simplexFlowCoord_atTop`,
`Floer.tendsto_simplexFlowCoord_atBot`). On `(-1, 1)` the flow is differentiable in the initial
value (`Floer.hasDerivAt_simplexFlowCoord_right`); this derivative tends to `0` as the time goes to
`∞`, and also as it goes to `-∞` for an initial value in `(0, 1)`
(`Floer.tendsto_deriv_simplexFlowCoord_atTop`, `Floer.tendsto_deriv_simplexFlowCoord_atBot`).

## Main definitions

* `Floer.simplexFlowField n` and its flow `Floer.simplexFlow n`, written coordinatewise through
  `Floer.simplexFlowCoord`.

## Main results

* `Floer.flowOf_simplexFlowField`: on the simplex, the maximal flow of `Floer.simplexFlowField n`
  is `Floer.simplexFlow n`.
* `Floer.continuousOn_simplexFlow`, `Floer.contDiffOn_simplexFlow`: the flow is jointly
  continuous and smooth on `ℝ` times the simplex; `Floer.contDiffOn_simplexFlow_apply`: at a
  fixed time, it is smooth on the simplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.
-/

public section

open Set TauCeti

namespace SymplecticGeometry

namespace Floer

/-! ### The flow on a simplex -/

section Flow

open Real Filter
open scoped Manifold Topology

variable {n : ℕ}

/-- The **flow field on the simplex**: the vector field on `Fin n → ℝ` whose coordinate `i` at
`x` is `-π sin (π x i)`. On `orderPolytope (Fin n)` it vanishes exactly at the vertices
(`simplexFlowField_eq_zero_iff`), and its flow is `simplexFlow n` (`hasDerivAt_simplexFlow`). -/
noncomputable def simplexFlowField (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -π * sin (π * x i)

@[simp]
theorem simplexFlowField_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    simplexFlowField n x i = -π * sin (π * x i) :=
  (rfl)

/-- The flow field on the simplex has sup norm at most `π`. -/
theorem norm_simplexFlowField_le (x : Fin n → ℝ) : ‖simplexFlowField n x‖ ≤ π :=
  (pi_norm_le_iff_of_nonneg pi_pos.le).2 fun i ↦ by
    rw [simplexFlowField_apply, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos pi_pos]
    exact mul_le_of_le_one_right pi_pos.le (abs_sin_le_one _)

/-- The coordinate `i` of the flow field vanishes where `x i` is `0` or `1`. -/
theorem simplexFlowField_apply_eq_zero {x : Fin n → ℝ} {i : Fin n} (h : x i = 0 ∨ x i = 1) :
    simplexFlowField n x i = 0 := by
  rcases h with h | h <;> simp [simplexFlowField_apply, h]

/-- On the simplex `orderPolytope (Fin n)`, the flow field vanishes exactly at the vertices. -/
theorem simplexFlowField_eq_zero_iff {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    simplexFlowField n x = 0 ↔ ∃ i, simplexVertex n i = x := by
  rw [exists_simplexVertex_eq_iff, funext_iff]
  refine ⟨fun h ↦ ⟨hx, fun k ↦ ?_⟩, fun h k ↦ simplexFlowField_apply_eq_zero (h.2 k)⟩
  have hk := apply_mem_Icc_of_mem_orderPolytope hx k
  by_contra! hne
  -- strictly between `0` and `1`, the sine of `π x k` is positive
  have hsin : 0 < sin (π * x k) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (lt_of_le_of_ne hk.1 (Ne.symm hne.1)))
      (by nlinarith [pi_pos, lt_of_le_of_ne hk.2 hne.2])
  have := h k
  rw [simplexFlowField_apply, Pi.zero_apply] at this
  nlinarith [pi_pos]

/-- The coordinates of the flow on the simplex: the solution at time `s` of `ẏ = -π sin (π y)`
with initial value `y ∈ [0, 1]` (`hasDerivAt_simplexFlowCoord`). It is
`(2 / π) arctan (exp (-π² s) tan (π y / 2))` for `y ≠ 1`, and the constant `1` for `y = 1`, where
the tangent is not finite. Outside `[0, 1]` its values have no meaning. -/
noncomputable def simplexFlowCoord (s y : ℝ) : ℝ :=
  if y = 1 then 1 else 2 / π * arctan (exp (-π ^ 2 * s) * tan (π * y / 2))

theorem simplexFlowCoord_def (s y : ℝ) : simplexFlowCoord s y =
    if y = 1 then 1 else 2 / π * arctan (exp (-π ^ 2 * s) * tan (π * y / 2)) :=
  (rfl)

@[simp]
theorem simplexFlowCoord_one_right (s : ℝ) : simplexFlowCoord s 1 = 1 := by
  simp [simplexFlowCoord_def]

theorem simplexFlowCoord_of_ne_one (s : ℝ) {y : ℝ} (hy : y ≠ 1) :
    simplexFlowCoord s y = 2 / π * arctan (exp (-π ^ 2 * s) * tan (π * y / 2)) := by
  simp [simplexFlowCoord_def, hy]

@[simp]
theorem simplexFlowCoord_zero_right (s : ℝ) : simplexFlowCoord s 0 = 0 := by
  simp [simplexFlowCoord_of_ne_one]

theorem simplexFlowCoord_mem_Ico (s : ℝ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    simplexFlowCoord s y ∈ Ico (0 : ℝ) 1 := by
  have := hy.1
  rw [simplexFlowCoord_of_ne_one s hy.2.ne]
  exact two_div_pi_mul_arctan_mem_Ico (mul_nonneg (exp_pos _).le
    (tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity)
      (pi_mul_div_two_mem_Ioo_of_mem_Ioo (Ico_subset_Ioo_left neg_one_lt_zero hy)).2.le))

theorem simplexFlowCoord_mem_Icc (s : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    simplexFlowCoord s y ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_ne y 1 with rfl | h1
  · simp
  exact Ico_subset_Icc_self (simplexFlowCoord_mem_Ico s ⟨hy.1, lt_of_le_of_ne hy.2 h1⟩)

/-- Along the flow, `tan (π y / 2)` is multiplied by `exp (-π² s)`. -/
theorem tan_pi_mul_simplexFlowCoord_div_two (s : ℝ) {y : ℝ} (hy : y ≠ 1) :
    tan (π * simplexFlowCoord s y / 2) = exp (-π ^ 2 * s) * tan (π * y / 2) := by
  rw [simplexFlowCoord_of_ne_one s hy, tan_pi_mul_two_div_pi_mul_arctan_div_two]

theorem simplexFlowCoord_zero_left {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    simplexFlowCoord 0 y = y := by
  rcases eq_or_ne y 1 with rfl | h1
  · exact simplexFlowCoord_one_right 0
  rw [simplexFlowCoord_of_ne_one 0 h1, mul_zero, exp_zero, one_mul,
    two_div_pi_mul_arctan_tan_pi_mul_div_two
      ⟨neg_one_lt_zero.trans_le hy.1, lt_of_le_of_ne hy.2 h1⟩]

/-- Following the flow for time `t` and then for time `s` is following it for time `s + t`. -/
theorem simplexFlowCoord_simplexFlowCoord (s t : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    simplexFlowCoord s (simplexFlowCoord t y) = simplexFlowCoord (s + t) y := by
  rcases eq_or_ne y 1 with rfl | h1
  · simp
  rw [simplexFlowCoord_of_ne_one s
      (simplexFlowCoord_mem_Ico t ⟨hy.1, lt_of_le_of_ne hy.2 h1⟩).2.ne,
    tan_pi_mul_simplexFlowCoord_div_two t h1, simplexFlowCoord_of_ne_one _ h1, ← mul_assoc,
    ← exp_add]
  ring_nf

/-- At each time, the flow is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_simplexFlowCoord (s : ℝ) :
    StrictMonoOn (simplexFlowCoord s) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have ha' : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1, hab.trans_le hb.2⟩
  rcases eq_or_ne b 1 with rfl | hb1
  · rw [simplexFlowCoord_one_right]
    exact (simplexFlowCoord_mem_Ico s ha').2
  rw [simplexFlowCoord_of_ne_one s ha'.2.ne, simplexFlowCoord_of_ne_one s hb1]
  refine mul_lt_mul_of_pos_left (arctan_strictMono (mul_lt_mul_of_pos_left ?_ (exp_pos _)))
    (by positivity)
  exact strictMonoOn_tan
    (pi_mul_div_two_mem_Ioo_of_mem_Ioo (Ico_subset_Ioo_left neg_one_lt_zero ha'))
    (pi_mul_div_two_mem_Ioo_of_mem_Ioo ⟨neg_one_lt_zero.trans_le hb.1, lt_of_le_of_ne hb.2 hb1⟩)
    (by gcongr)

theorem simplexFlowCoord_eq_zero_iff (s : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    simplexFlowCoord s y = 0 ↔ y = 0 := by
  simpa using (strictMonoOn_simplexFlowCoord s).injOn.eq_iff hy
    (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)

theorem simplexFlowCoord_eq_one_iff (s : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    simplexFlowCoord s y = 1 ↔ y = 1 := by
  simpa using (strictMonoOn_simplexFlowCoord s).injOn.eq_iff hy
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)

/-- The flow of an initial value in `[0, 1]` solves `ẏ = -π sin (π y)`. -/
theorem hasDerivAt_simplexFlowCoord {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun s ↦ simplexFlowCoord s y) (-π * sin (π * simplexFlowCoord s y)) s := by
  rcases eq_or_ne y 1 with rfl | h1
  · simpa using hasDerivAt_const s (1 : ℝ)
  simp only [simplexFlowCoord_of_ne_one _ h1]
  set T := tan (π * y / 2)
  set w := exp (-π ^ 2 * s) * T
  have hd := ((((hasDerivAt_id s).const_mul (-π ^ 2)).exp.mul_const T).arctan).const_mul (2 / π)
  simp only [id] at hd
  convert hd using 1
  have h2 : π * (2 / π * arctan w) = 2 * arctan w := by field_simp
  rw [h2, sin_two_mul_arctan]
  field_simp
  simp only [w, neg_mul]
  ring

/-- The **flow on the simplex**: the flow of `simplexFlowField n` for time `s`, which acts on each
coordinate by `simplexFlowCoord s`. It is the flow at the points of `orderPolytope (Fin n)`
(`hasDerivAt_simplexFlow`, `simplexFlow_zero`, `simplexFlow_simplexFlow`), which it preserves
(`simplexFlow_mem_orderPolytope`) together with each of its faces, where some coordinates are
`0`, `1` or equal to each other (`simplexFlow_apply_eq_zero_iff`,
`simplexFlow_apply_eq_one_iff`, `simplexFlow_apply_eq_apply_iff`). -/
noncomputable def simplexFlow (n : ℕ) (s : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ simplexFlowCoord s (x i)

@[simp]
theorem simplexFlow_apply (n : ℕ) (s : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    simplexFlow n s x i = simplexFlowCoord s (x i) :=
  (rfl)

theorem simplexFlow_zero {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    simplexFlow n 0 x = x :=
  funext fun i ↦ simplexFlowCoord_zero_left (apply_mem_Icc_of_mem_orderPolytope hx i)

theorem simplexFlow_simplexFlow (s t : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    simplexFlow n s (simplexFlow n t x) = simplexFlow n (s + t) x :=
  funext fun i ↦ simplexFlowCoord_simplexFlowCoord s t (apply_mem_Icc_of_mem_orderPolytope hx i)

/-- The flow line of a point of the simplex solves the equation of `simplexFlowField n`. -/
theorem hasDerivAt_simplexFlow {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) (s : ℝ) :
    HasDerivAt (fun s ↦ simplexFlow n s x) (simplexFlowField n (simplexFlow n s x)) s :=
  hasDerivAt_pi.2 fun i ↦ hasDerivAt_simplexFlowCoord (apply_mem_Icc_of_mem_orderPolytope hx i) s

/-- The flow on the simplex preserves the order of the coordinates of a point of the simplex. -/
theorem simplexFlow_apply_le_apply_iff (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i j : Fin n) : simplexFlow n s x i ≤ simplexFlow n s x j ↔ x i ≤ x j :=
  (strictMonoOn_simplexFlowCoord s).le_iff_le (apply_mem_Icc_of_mem_orderPolytope hx i)
    (apply_mem_Icc_of_mem_orderPolytope hx j)

theorem simplexFlow_apply_lt_apply_iff (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i j : Fin n) : simplexFlow n s x i < simplexFlow n s x j ↔ x i < x j :=
  (strictMonoOn_simplexFlowCoord s).lt_iff_lt (apply_mem_Icc_of_mem_orderPolytope hx i)
    (apply_mem_Icc_of_mem_orderPolytope hx j)

theorem simplexFlow_apply_eq_apply_iff (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i j : Fin n) : simplexFlow n s x i = simplexFlow n s x j ↔ x i = x j :=
  (strictMonoOn_simplexFlowCoord s).injOn.eq_iff (apply_mem_Icc_of_mem_orderPolytope hx i)
    (apply_mem_Icc_of_mem_orderPolytope hx j)

theorem simplexFlow_apply_eq_zero_iff (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i : Fin n) : simplexFlow n s x i = 0 ↔ x i = 0 :=
  simplexFlowCoord_eq_zero_iff s (apply_mem_Icc_of_mem_orderPolytope hx i)

theorem simplexFlow_apply_eq_one_iff (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i : Fin n) : simplexFlow n s x i = 1 ↔ x i = 1 :=
  simplexFlowCoord_eq_one_iff s (apply_mem_Icc_of_mem_orderPolytope hx i)

/-- The flow on the simplex preserves the simplex `orderPolytope (Fin n)`. -/
theorem simplexFlow_mem_orderPolytope (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    simplexFlow n s x ∈ orderPolytope (Fin n) :=
  mem_orderPolytope.2
    ⟨fun i ↦ simplexFlowCoord_mem_Icc s (apply_mem_Icc_of_mem_orderPolytope hx i),
      fun i j hij ↦
        (simplexFlow_apply_le_apply_iff s hx i j).2 (monotone_of_mem_orderPolytope hx hij)⟩

theorem mapsTo_simplexFlow (n : ℕ) (s : ℝ) :
    MapsTo (simplexFlow n s) (orderPolytope (Fin n)) (orderPolytope (Fin n)) :=
  fun _ hx ↦ simplexFlow_mem_orderPolytope s hx

/-- The vertices of the simplex are fixed by the flow. -/
@[simp]
theorem simplexFlow_simplexVertex (n : ℕ) (s : ℝ) (i : Fin (n + 1)) :
    simplexFlow n s (simplexVertex n i) = simplexVertex n i := by
  ext k
  simp [simplexVertex_apply, apply_ite]

/-- As the time goes to `∞`, the flow of an initial value in `[0, 1)` tends to `0`. -/
theorem tendsto_simplexFlowCoord_atTop {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun s ↦ simplexFlowCoord s y) atTop (𝓝 0) := by
  simp only [simplexFlowCoord_of_ne_one _ hy.2.ne]
  have hexp : Tendsto (fun s : ℝ ↦ exp (-π ^ 2 * s)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [pi_pos]))
  have h := ((continuous_arctan.tendsto _).comp (hexp.mul_const (tan (π * y / 2)))).const_mul
    (2 / π)
  rwa [zero_mul, arctan_zero, mul_zero] at h

/-- As the time goes to `-∞`, the flow of an initial value in `(0, 1]` tends to `1`. -/
theorem tendsto_simplexFlowCoord_atBot {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun s ↦ simplexFlowCoord s y) atBot (𝓝 1) := by
  rcases eq_or_ne y 1 with rfl | h1
  · simp
  simp only [simplexFlowCoord_of_ne_one _ h1]
  have hpi := pi_pos
  have := hy.1
  have hT : 0 < tan (π * y / 2) := tan_pos_of_pos_of_lt_pi_div_two (by positivity)
    (pi_mul_div_two_mem_Ioo_of_mem_Ioo ⟨neg_one_lt_zero.trans hy.1, lt_of_le_of_ne hy.2 h1⟩).2
  have hexp : Tendsto (fun s : ℝ ↦ exp (-π ^ 2 * s) * tan (π * y / 2)) atBot atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (by nlinarith))).atTop_mul_const hT
  have h := (tendsto_nhds_of_tendsto_nhdsWithin (tendsto_arctan_atTop.comp hexp)).const_mul (2 / π)
  rwa [div_mul_div_comm, mul_comm 2 π, div_self (by positivity)] at h

/-! #### The derivative of the flow in the initial value -/

/-- The derivative of the flow on a coordinate, `simplexFlowCoord s`, at an initial value
`y ∈ (-1, 1)`: it is `e / (cos² (π y / 2) + e² sin² (π y / 2))` for `e = exp (-π² s)`. -/
theorem hasDerivAt_simplexFlowCoord_right (s : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (simplexFlowCoord s)
      (exp (-π ^ 2 * s) / (cos (π * y / 2) ^ 2 + exp (-π ^ 2 * s) ^ 2 * sin (π * y / 2) ^ 2))
      y := by
  have hc : cos (π * y / 2) ≠ 0 := (cos_pos_of_mem_Ioo (pi_mul_div_two_mem_Ioo_of_mem_Ioo hy)).ne'
  have ht := (hasDerivAt_tan hc).comp y (((hasDerivAt_id y).const_mul π).div_const 2)
  have hd := ((ht.const_mul (exp (-π ^ 2 * s))).arctan).const_mul (2 / π)
  -- on the open set `(-1, 1)` the flow is given by the formula for initial values other than `1`
  have heq : simplexFlowCoord s =ᶠ[𝓝 y]
      fun y ↦ 2 / π * arctan (exp (-π ^ 2 * s) * tan (π * y / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact simplexFlowCoord_of_ne_one s hz.2.ne
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [Function.comp_def, id, tan_eq_sin_div_cos]
  have := pi_pos.ne'
  field_simp

theorem deriv_simplexFlowCoord_right (s : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    deriv (simplexFlowCoord s) y =
      exp (-π ^ 2 * s) / (cos (π * y / 2) ^ 2 + exp (-π ^ 2 * s) ^ 2 * sin (π * y / 2) ^ 2) :=
  (hasDerivAt_simplexFlowCoord_right s hy).deriv

/-- As the time goes to `∞`, the derivative of the flow on a coordinate at an initial value in
`(-1, 1)` tends to `0`. -/
theorem tendsto_deriv_simplexFlowCoord_atTop {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun s ↦ deriv (simplexFlowCoord s) y) atTop (𝓝 0) := by
  have hc : 0 < cos (π * y / 2) := cos_pos_of_mem_Ioo (pi_mul_div_two_mem_Ioo_of_mem_Ioo hy)
  have hexp : Tendsto (fun s : ℝ ↦ exp (-π ^ 2 * s)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [pi_pos]))
  have h := hexp.div (((hexp.pow 2).mul_const (sin (π * y / 2) ^ 2)).const_add
    (cos (π * y / 2) ^ 2)) (by positivity)
  simp only [zero_div] at h
  exact h.congr fun s ↦ (deriv_simplexFlowCoord_right s hy).symm

/-- As the time goes to `-∞`, the derivative of the flow on a coordinate at an initial value in
`(0, 1)` tends to `0`. At the initial value `0` it is `exp (-π² s)`, which does not. -/
theorem tendsto_deriv_simplexFlowCoord_atBot {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun s ↦ deriv (simplexFlowCoord s) y) atBot (𝓝 0) := by
  have hy' : y ∈ Ioo (-1 : ℝ) 1 := ⟨neg_one_lt_zero.trans hy.1, hy.2⟩
  have hS : 0 < sin (π * y / 2) ^ 2 := by
    have := hy.1
    have : 0 < sin (π * y / 2) := sin_pos_of_pos_of_lt_pi (by positivity)
      ((pi_mul_div_two_mem_Ioo_of_mem_Ioo hy').2.trans (by linarith [pi_pos]))
    positivity
  have hexp : Tendsto (fun s : ℝ ↦ exp (-π ^ 2 * s)) atBot atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (by nlinarith [pi_pos]))
  have hup : Tendsto (fun s : ℝ ↦ (exp (-π ^ 2 * s) * sin (π * y / 2) ^ 2)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hexp.atTop_mul_const hS)
  -- the derivative lies between `0` and `(e sin² (π y / 2))⁻¹`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun s ↦ ?_)
    fun s ↦ ?_
  · rw [deriv_simplexFlowCoord_right s hy']
    positivity
  · rw [deriv_simplexFlowCoord_right s hy']
    have := exp_pos (-π ^ 2 * s)
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (cos (π * y / 2))]

/-! #### The flow on the simplex as a maximal flow -/

/-- The flow field on the simplex is smooth. -/
theorem contDiff_simplexFlowField (n : ℕ) (k : WithTop ℕ∞) : ContDiff ℝ k (simplexFlowField n) :=
  contDiff_pi.2 fun i ↦ contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) i)))

/-- The flow field on the simplex is a smooth section of the tangent bundle of `Fin n → ℝ`. -/
theorem contMDiff_simplexFlowField (n : ℕ) (k : WithTop ℕ∞) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent k
      (fun x ↦ (⟨x, simplexFlowField n x⟩ : TangentBundle 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ))) :=
  contMDiff_vectorSpace_iff_contDiff.2 (contDiff_simplexFlowField n k)

/-- The flow line of a point of the simplex is an integral curve of `simplexFlowField n`. -/
theorem isMIntegralCurve_simplexFlow {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    IsMIntegralCurve (I := 𝓘(ℝ, Fin n → ℝ)) (fun s ↦ simplexFlow n s x)
      (simplexFlowField n) :=
  fun s ↦ (hasDerivAt_simplexFlow hx s).hasFDerivAt.hasMFDerivAt

/-- At the points of the simplex, Tau Ceti's maximal flow `flowOf` of `simplexFlowField n` is the
explicit flow `simplexFlow n`, at every time. -/
theorem flowOf_simplexFlowField (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    flowOf (I := 𝓘(ℝ, Fin n → ℝ)) (simplexFlowField n) s x = simplexFlow n s x := by
  simpa only [simplexFlow_zero hx] using
    flowOf_eq_of_isMIntegralCurve (contMDiff_simplexFlowField n 1)
      (isMIntegralCurve_simplexFlow hx) s

/-- The flow on the simplex is jointly smooth in the time and the point of the simplex. It agrees
there with Tau Ceti's maximal flow, which is smooth on its domain (`TauCeti.contMDiffOn_flowOf`),
an open set that contains `ℝ` times the simplex. -/
theorem contDiffOn_simplexFlow (n : ℕ) (k : ℕ∞) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin n → ℝ) ↦ simplexFlow n p.1 p.2)
      (univ ×ˢ orderPolytope (Fin n)) := by
  have h := (contMDiffOn_flowOf (n := ⊤) le_top
    (contMDiff_simplexFlowField n ((⊤ : ℕ∞) : WithTop ℕ∞))).mono
    fun p (hp : p ∈ univ ×ˢ orderPolytope (Fin n)) ↦ mem_flowDomain.2 (by
      rw [(isMIntegralCurve_simplexFlow hp.2).maximalIntegralCurveInterval_eq_univ
        (simplexFlow_zero hp.2)]
      exact mem_univ _)
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (h.of_le (by exact_mod_cast le_top)).congr
    fun p hp ↦ (flowOf_simplexFlowField p.1 hp.2).symm

/-- At a fixed time `s`, the flow on the simplex is smooth in the point of the simplex. -/
theorem contDiffOn_simplexFlow_apply (n : ℕ) (k : ℕ∞) (s : ℝ) :
    ContDiffOn ℝ k (simplexFlow n s) (orderPolytope (Fin n)) :=
  (contDiffOn_simplexFlow n k).comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hx ↦ ⟨mem_univ s, hx⟩

/-- The flow on the simplex is jointly continuous in the time and the point of the simplex. -/
theorem continuousOn_simplexFlow (n : ℕ) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ simplexFlow n p.1 p.2)
      (univ ×ˢ orderPolytope (Fin n)) :=
  (contDiffOn_simplexFlow n 0).continuousOn

/-- Flowing a `Cᵏ` family of points of the simplex for a `Cᵏ` family of times is `Cᵏ`. -/
theorem contDiffOn_simplexFlow_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ : X → ℝ} {f : X → Fin n → ℝ} {s : Set X} {k : ℕ∞} (hτ : ContDiffOn ℝ k τ s)
    (hf : ContDiffOn ℝ k f s) (hs : MapsTo f s (orderPolytope (Fin n))) :
    ContDiffOn ℝ k (fun x ↦ simplexFlow n (τ x) (f x)) s :=
  (contDiffOn_simplexFlow n k).comp (hτ.prodMk hf) fun _ hx ↦ ⟨mem_univ _, hs hx⟩

end Flow

end Floer

end SymplecticGeometry

end
