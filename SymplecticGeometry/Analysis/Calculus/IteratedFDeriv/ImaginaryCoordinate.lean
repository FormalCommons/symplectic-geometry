/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Thickening
import SymplecticGeometry.Analysis.Calculus.SliceLowerBound
import SymplecticGeometry.Analysis.InnerProductSpace.Euclidean.ComplexExtension
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat

/-!
# Vanishing order in the imaginary coordinate

For a finite type `ι'`, write a point `z` of `EuclideanSpace ℂ ι'` as `x + i y`, with `x` and
`y` in `EuclideanSpace ℝ ι'` the two components of Tau Ceti's
`TauCeti.complexEuclideanEquivRealProd ι' z`, and call `z` real when `y = 0`. This file bounds a
map whose derivatives of low order vanish at the real points by a power of `‖y‖`, the distance
of `z` to the real points, and bounds from below by a multiple of `‖y‖ ^ 2` a function whose
second derivative is positive in the imaginary directions.

## Main results

* `SymplecticGeometry.exists_norm_iteratedFDeriv_le_of_iteratedFDeriv_eq_zero`: a map into a real
  normed space that is `C^(N + 1)` on an open set `U`, with derivatives of order at most `N` zero
  at the real points of `U`, has `‖D^j D (x + i y)‖ ≤ C * ‖y‖ ^ (N + 1 - j)` for `j ≤ N + 1` on a
  neighbourhood of any compact set of real points in `U`. It follows from Tau Ceti's
  `TauCeti.norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero` on a ball about a point of the
  compact set, between `x` and `x + i y`.
* `SymplecticGeometry.exists_le_mul_norm_sq_of_nonneg_of_eq_zero`: a real function `r` that is
  `C²` and nonnegative on an open set `S`, and zero at the real points of `S`, satisfies
  `r (x + i y) ≤ C * ‖y‖ ^ 2` on a neighbourhood of any compact set of real points of `S`.
  The real points of `S` are local minima of `r`, so the derivative of `r` vanishes there as
  well (`IsLocalMin.fderiv_eq_zero`), and the bound is the case of order one of the previous
  result.
* `SymplecticGeometry.exists_mul_norm_sq_le_of_nonneg_of_eq_zero`: the matching lower bound
  `c * ‖y‖ ^ 2 ≤ r (x + i y)`, with `c > 0`, near a real point `z₀` of `S` at which the second
  derivative of `r` is positive on the nonzero imaginary vectors. In the coordinates `(x, y)`
  the real points of `S` are local minima of `r`, so `r` is critical along the slice `y = 0`,
  and the bound is the slice lemma
  `ContDiffAt.exists_pos_eventually_mul_norm_snd_sq_le_sub`, with the second derivative moved
  across the change of coordinates by Tau Ceti's
  `ContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]:
  the proof of Proposition 5.55 uses such estimates.
-/

public section

namespace SymplecticGeometry

open TauCeti Topology

variable {ι' : Type*} [Fintype ι']

/-- A map `D` that is `C^(N + 1)` over `ℝ` on an open set `U`, and whose derivatives of order at
most `N` vanish at the real points of `U`, vanishes to order `N + 1` near a compact set `K ⊆ U` of
real points: there are a neighbourhood `U'` of `K` and a constant `C` with
`‖D^j D (x + i y)‖ ≤ C * ‖y‖ ^ (N + 1 - j)` for all `x + i y ∈ U'` and `j ≤ N + 1`. -/
theorem exists_norm_iteratedFDeriv_le_of_iteratedFDeriv_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ} {D : EuclideanSpace ℂ ι' → F}
    {U K : Set (EuclideanSpace ℂ ι')} (hU : IsOpen U) (hD : ContDiffOn ℝ (N + 1) D U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hKre : ∀ z ∈ K, (complexEuclideanEquivRealProd ι' z).2 = 0)
    (h0 : ∀ x ∈ U, (complexEuclideanEquivRealProd ι' x).2 = 0 →
      ∀ j ≤ N, iteratedFDeriv ℝ j D x = 0) :
    ∃ U' ∈ 𝓝ˢ K, ∃ C, ∀ z ∈ U', ∀ j ≤ N + 1,
      ‖iteratedFDeriv ℝ j D z‖ ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ (N + 1 - j) := by
  set e := complexEuclideanEquivRealProd ι'
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨M, hM⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn
    fun w hw ↦ ((hD.contDiffAt (hU.mem_nhds (hδU hw))).continuousAt_iteratedFDeriv
      le_rfl).continuousWithinAt
  refine ⟨Metric.thickening δ K, Metric.thickening_mem_nhdsSet K hδ, M, fun z hz j hj ↦ ?_⟩
  obtain ⟨k, hk, hzk⟩ := Metric.mem_thickening_iff.1 hz
  have hball : Metric.ball k δ ⊆ Metric.cthickening δ K :=
    (Metric.ball_subset_thickening hk δ).trans (Metric.thickening_subset_cthickening _ _)
  -- `x` is the real part of `z`, as a point of `ℂⁿ`.
  set x := e.symm ((e z).1, 0)
  have hzx : ‖z - x‖ = ‖(e z).2‖ := by
    rw [← e.symm_apply_apply z, ← map_sub, e.symm_apply_apply, Prod.mk_sub_mk, sub_self,
      sub_zero, norm_complexEuclideanEquivRealProd_symm_zero_mk]
  have hx : x ∈ Metric.ball k δ := by
    have hk' : k = e.symm ((e k).1, 0) :=
      (complexEuclideanEquivRealProd_symm_fst_zero_of_snd_eq_zero (hKre k hk)).symm
    rw [Metric.mem_ball, dist_eq_norm, hk', ← map_sub, Prod.mk_sub_mk, sub_zero,
      norm_complexEuclideanEquivRealProd_symm_mk_zero]
    refine lt_of_le_of_lt ?_ (dist_eq_norm z k ▸ hzk)
    simpa using norm_complexEuclideanEquivRealProd_fst_le (z - k)
  rcases hj.eq_or_lt with rfl | hj
  · simpa using hM z (hball hzk)
  have hx0 := h0 x (hδU (hball hx)) (by simp [x])
  have h := norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero (s := Metric.ball k δ) (k := N)
    (fun w hw ↦ hD.contDiffAt (hU.mem_nhds (hδU (hball hw)))) (convex_ball k δ) hx
    (fun w hw ↦ hM w (hball hw)) (fun i _ hi ↦ hx0 i hi) (N - j) (by omega) z hzk
  rwa [Nat.sub_sub_self (by omega), hx0 j (by omega), sub_zero, hzx,
    show N - j + 1 = N + 1 - j by omega] at h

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
  set e := complexEuclideanEquivRealProd ι'
  -- Work with `f = r ∘ e.symm` on `ℝⁿ × ℝⁿ`, near the point `(a₀, 0) = e z₀`.
  set a₀ := (e z₀).1
  have he₀ : e.symm (a₀, 0) = z₀ := by rw [← hz₀re]; exact e.symm_apply_apply z₀
  have hf : ContDiffAt ℝ 2 (r ∘ e.symm) (a₀, 0) :=
    (hr.contDiffAt (he₀ ▸ hS.mem_nhds hz₀)).comp _ e.symm.contDiff.contDiffAt
  -- The real points of `S` are local minima of `r`, so `f` is critical along the slice.
  have hcrit : ∀ᶠ a in 𝓝 a₀, fderiv ℝ (r ∘ e.symm) (a, 0) = 0 := by
    have hmk : Filter.Tendsto (fun a ↦ e.symm (a, 0)) (𝓝 a₀) (𝓝 z₀) :=
      he₀ ▸ (e.symm.continuous.comp (Continuous.prodMk_left 0)).tendsto a₀
    filter_upwards [hmk.eventually (hS.eventually_mem hz₀)] with a ha
    have hra : r (e.symm (a, 0)) = 0 := hre _ ha (by simp)
    have hmin : IsLocalMin r (e.symm (a, 0)) :=
      Filter.mem_of_superset (hS.mem_nhds ha) fun z hz ↦ hra ▸ hr0 z hz
    rw [e.symm.comp_right_fderiv, hmin.fderiv_eq_zero, ContinuousLinearMap.zero_comp]
  obtain ⟨c, hc, hcb⟩ := hf.exists_pos_eventually_mul_norm_snd_sq_le_sub hcrit fun w hw ↦ by
    rw [e.symm.fderiv_fderiv_comp_right_apply_apply, he₀]
    exact hpos w hw
  -- Pull the bound back along `e`; there `r z₀ = 0`.
  have hez₀ : e z₀ = (a₀, 0) := Prod.ext rfl hz₀re
  refine ⟨_, (hez₀ ▸ e.continuous.tendsto z₀) hcb, c, hc, fun z hz ↦ ?_⟩
  have hrz₀ : r z₀ = 0 := hre z₀ hz₀ hz₀re
  simpa [he₀, hrz₀] using hz

end SymplecticGeometry

end
