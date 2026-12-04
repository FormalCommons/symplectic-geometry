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

end SymplecticGeometry

end
