/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import SymplecticGeometry.Analysis.Calculus.SliceLowerBound
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.AlmostHolomorphic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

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
  derivative of `r` is positive on the nonzero imaginary vectors. In the coordinates `(x, y)`
  the real points of `S` are local minima of `r`, so `r` is critical along the slice `y = 0`,
  and the bound is the slice lemma
  `ContDiffAt.exists_pos_eventually_mul_norm_snd_sq_le_sub`, with the second derivative moved
  across the change of coordinates by Tau Ceti's
  `ContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply`.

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
