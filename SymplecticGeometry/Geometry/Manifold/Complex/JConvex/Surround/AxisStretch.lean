/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Analysis.Calculus.Deriv.Inverse
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Struwe's shape read over the height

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

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemma 4.31.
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
        (continuousOn_log.mono fun u (hu : u ∈ Ici (1 : ℝ)) ↦
          show u ≠ 0 from (zero_lt_one.trans_le (mem_Ici.1 hu)).ne').sqrt))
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
        (continuousOn_log.mono fun u (hu : u ∈ Ici (1 : ℝ)) ↦
          show u ≠ 0 from (zero_lt_one.trans_le (mem_Ici.1 hu)).ne').sqrt).sub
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
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  by_contra h
  have := (strictMonoOn_struweShape one_pos le_rfl 0).monotoneOn
    (mem_Ici.2 (one_lt_struweOverR hb).le) (mem_Ici.2 (one_lt_struweOverR ha).le) (not_lt.1 h)
  rw [struweShape_struweOverR ha, struweShape_struweOverR hb] at this
  exact hab.not_ge this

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

end SymplecticGeometry

end
