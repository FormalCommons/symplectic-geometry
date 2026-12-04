/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.AlmostHolomorphic
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Almost holomorphic extensions along a totally real map

For a finite type `ι'`, write a point `z` of `EuclideanSpace ℂ ι'` as `x + i y`, with `x` and
`y` the two components of Tau Ceti's `TauCeti.complexEuclideanEquivRealProd ι' z`, and call `z`
real when `y = 0`. This file compares a nonnegative function with the square of the imaginary
coordinate near the real points where it vanishes.

## Main results

* `SymplecticGeometry.exists_le_mul_norm_sq_of_nonneg_of_eq_zero`: a real function `r` that is
  `C²` and nonnegative on an open set `S`, and zero at the real points of `S`, satisfies
  `r (x + i y) ≤ C * ‖y‖ ^ 2` on a neighbourhood of any compact set of real points of `S`.
  The real points of `S` are local minima of `r`, so the derivative of `r` vanishes there as
  well (`IsLocalMin.fderiv_eq_zero`), and the bound is the case of order one of
  `SymplecticGeometry.exists_norm_iteratedFDeriv_le_of_iteratedFDeriv_eq_zero`, the Taylor
  estimate in the imaginary direction.
* `SymplecticGeometry.exists_mul_norm_sq_le_of_nonneg_of_eq_zero`: the matching lower bound
  `c * ‖y‖ ^ 2 ≤ r (x + i y)`, with `c > 0`, near a real point `z₀` of `S` at which the second
  derivative of `r` is positive on the nonzero imaginary vectors. Positivity on the unit sphere
  gives a coercivity constant (`IsCompact.exists_pos_forall_mul_norm_sq_le`), and the second
  derivative stays close to its value at `z₀` nearby. Taylor's theorem of order two at the real
  part `x` of `z`, where `r` and its derivative vanish, in the form of Tau Ceti's
  `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le`, then gives the bound.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

namespace SymplecticGeometry

open TauCeti Topology

variable {ι' : Type*} [Fintype ι']

/-- **Quadratic upper bound in the imaginary coordinate.** Let `r : ℂⁿ → ℝ` be `C²` and
nonnegative on an open set `S`, and zero at the real points `x + i 0` of `S`. For every compact
set `L` of real points contained in `S`, there are a neighbourhood `U` of `L` and a constant `C`
with `r (x + i y) ≤ C * ‖y‖ ^ 2` for `x + i y ∈ U`. -/
theorem exists_le_mul_norm_sq_of_nonneg_of_eq_zero {r : EuclideanSpace ℂ ι' → ℝ}
    {S L : Set (EuclideanSpace ℂ ι')} (hS : IsOpen S) (hr : ContDiffOn ℝ 2 r S)
    (hr0 : ∀ z ∈ S, 0 ≤ r z)
    (hre : ∀ z ∈ S, (complexEuclideanEquivRealProd ι' z).2 = 0 → r z = 0)
    (hL : IsCompact L) (hLS : L ⊆ S) (hLre : ∀ z ∈ L, (complexEuclideanEquivRealProd ι' z).2 = 0) :
    ∃ U ∈ 𝓝ˢ L, ∃ C, ∀ z ∈ U, r z ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ 2 := by
  obtain ⟨U, hU, C, hC⟩ := exists_norm_iteratedFDeriv_le_of_iteratedFDeriv_eq_zero (N := 1)
    hS hr hL hLS hLre fun x hx hxre j hj ↦ by
      have hx0 := hre x hx hxre
      interval_cases j
      · ext; simp [hx0]
      · have hmin : IsLocalMin r x :=
          Filter.mem_of_superset (hS.mem_nhds hx) fun z hz ↦ hx0 ▸ hr0 z hz
        ext; simp [iteratedFDeriv_one_apply, hmin.fderiv_eq_zero]
  refine ⟨U, hU, C, fun z hz ↦ (le_abs_self _).trans ?_⟩
  simpa using hC z hz 0 (Nat.zero_le _)

/-- **Quadratic lower bound in the imaginary coordinate.** Let `r : ℂⁿ → ℝ` be `C²` and
nonnegative on an open set `S`, and zero at the real points `x + i 0` of `S`. If at a real point
`z₀ ∈ S` the second derivative of `r` is positive on every nonzero imaginary vector `i v`, then
there are a neighbourhood `U` of `z₀` and a constant `c > 0` with `c * ‖y‖ ^ 2 ≤ r (x + i y)` for
`x + i y ∈ U`. -/
theorem exists_mul_norm_sq_le_of_nonneg_of_eq_zero {r : EuclideanSpace ℂ ι' → ℝ}
    {S : Set (EuclideanSpace ℂ ι')} {z₀ : EuclideanSpace ℂ ι'} (hS : IsOpen S)
    (hr : ContDiffOn ℝ 2 r S) (hr0 : ∀ z ∈ S, 0 ≤ r z)
    (hre : ∀ z ∈ S, (complexEuclideanEquivRealProd ι' z).2 = 0 → r z = 0) (hz₀ : z₀ ∈ S)
    (hz₀re : (complexEuclideanEquivRealProd ι' z₀).2 = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ r) z₀
      ((complexEuclideanEquivRealProd ι').symm (0, v))
      ((complexEuclideanEquivRealProd ι').symm (0, v))) :
    ∃ U ∈ 𝓝 z₀, ∃ c > 0, ∀ z ∈ U, c * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ 2 ≤ r z := by
  let e := complexEuclideanEquivRealProd ι'
  set B := fderiv ℝ (fderiv ℝ r) z₀
  -- The second derivative at `z₀` is coercive on the imaginary vectors.
  set P : EuclideanSpace ℝ ι' →L[ℝ] EuclideanSpace ℂ ι' :=
    e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ _ _
  have hP (v : EuclideanSpace ℝ ι') : P v = e.symm (0, v) := by simp [P]
  obtain ⟨c, hc, hcB⟩ := (isCompact_singleton (x := z₀)).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ B.bilinearComp P P) continuousOn_const fun _ _ v hv ↦ by
      simpa [hP] using hpos v hv
  have hcB' (v : EuclideanSpace ℝ ι') : c * ‖v‖ ^ 2 ≤ B (e.symm (0, v)) (e.symm (0, v)) := by
    simpa [hP] using hcB z₀ rfl v
  -- Near `z₀`, the second derivative stays within `c / 4` of `B`.
  have hF : ContDiffOn ℝ 1 (fderiv ℝ r) S := hr.fderiv_of_isOpen hS (by norm_num)
  have hFc : ∀ᶠ w in 𝓝 z₀, w ∈ S ∧ ‖fderiv ℝ (fderiv ℝ r) w - B‖ ≤ c / 4 := by
    refine (hS.eventually_mem hz₀).and ?_
    have := (hF.continuousOn_fderiv_of_isOpen hS le_rfl).continuousAt (hS.mem_nhds hz₀)
    exact (tendsto_iff_norm_sub_tendsto_zero.1 this).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < c / 4))
  obtain ⟨δ, hδ, hδS⟩ := Metric.eventually_nhds_iff_ball.1 hFc
  refine ⟨Metric.ball z₀ δ, Metric.ball_mem_nhds _ hδ, c / 8, by positivity, fun z hz ↦ ?_⟩
  -- Write `z = x + i y` with `x` real; `x` lies in the ball too, and `r` and `Dr` vanish there.
  set y := (e z).2
  set x := e.symm ((e z).1, 0)
  have hzx : z - x = e.symm (0, y) := by
    conv_lhs => rw [← e.symm_apply_apply z]
    rw [← map_sub]
    exact congrArg e.symm (Prod.ext (sub_self _) (sub_zero _))
  have hzxn : ‖z - x‖ = ‖y‖ := by rw [hzx, norm_complexEuclideanEquivRealProd_symm_zero_mk]
  have hx : x ∈ Metric.ball z₀ δ := by
    have h : x - z₀ = e.symm ((e (z - z₀)).1, 0) := by
      conv_lhs => rw [← complexEuclideanEquivRealProd_symm_fst_zero_of_snd_eq_zero hz₀re]
      rw [← map_sub, Prod.mk_sub_mk, sub_zero, map_sub, Prod.fst_sub]
    rw [Metric.mem_ball, dist_eq_norm, h, norm_complexEuclideanEquivRealProd_symm_mk_zero]
    exact (norm_complexEuclideanEquivRealProd_fst_le _).trans_lt (dist_eq_norm z z₀ ▸ hz)
  have hxS : x ∈ S := (hδS x hx).1
  have hrx : r x = 0 := hre x hxS (by simp [x, e])
  have hFx : fderiv ℝ r x = 0 :=
    IsLocalMin.fderiv_eq_zero (Filter.mem_of_superset (hS.mem_nhds hxS) fun w hw ↦
      hrx ▸ hr0 w hw)
  -- Along the segment from `x` to `z` the second derivative stays within `c / 2` of its value
  -- at `x`, so Taylor's theorem of order two at `x` bounds `|r z - D²r(x)(i y, i y) / 2|`
  -- by `c ‖y‖² / 4`; and `D²r(x)(i y, i y)` is within `c ‖y‖² / 4` of `B (i y, i y)`.
  have hD (w) (hw : w ∈ Metric.ball z₀ δ) :
      ‖fderiv ℝ (fderiv ℝ r) w - fderiv ℝ (fderiv ℝ r) x‖ ≤ c / 2 := by
    have h := norm_sub_le (fderiv ℝ (fderiv ℝ r) w - B) (fderiv ℝ (fderiv ℝ r) x - B)
    rw [sub_sub_sub_cancel_right] at h
    linarith [(hδS w hw).2, (hδS x hx).2]
  have hseg (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • (z - x) ∈ Metric.ball z₀ δ :=
    (convex_ball z₀ δ).add_smul_sub_mem hx hz ht
  have h := norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le (m := 1) (x := x) (y := z - x)
    (fun t ht ↦ hr.contDiffAt (hS.mem_nhds (hδS _ (hseg t ht)).1)) (B := c / 2 * ‖y‖ ^ 2)
    fun t ht ↦ by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, ← sub_apply, ← sub_apply]
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      rw [← hzxn, mul_assoc, ← sq]
      gcongr
      exact hD _ (hseg t ht)
  rw [add_sub_cancel, hzx] at h
  norm_num [Finset.sum_range_succ, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, hrx, hFx]
    at h
  have hx2 := (ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ r) x - B) (e.symm (0, y))
    (e.symm (0, y))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hδS x hx).2 (norm_nonneg _))
      (norm_nonneg _))
  rw [sub_apply, sub_apply, norm_complexEuclideanEquivRealProd_symm_zero_mk, Real.norm_eq_abs]
    at hx2
  nlinarith [abs_le.1 h, abs_le.1 hx2, hcB' y]

end SymplecticGeometry

end
