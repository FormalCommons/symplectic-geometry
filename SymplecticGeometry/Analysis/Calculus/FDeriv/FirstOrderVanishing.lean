/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.VanishingOnSet

/-!
# Functions vanishing to first order on a set

Let `D : E → G` be `C²` on an open set `U` of a finite-dimensional real normed space, and let
`D` and its derivative vanish at the points of a set `Z` that lie in `U`. Near a compact set
`K ⊆ Z` with `K ⊆ U`, the function is then quadratically small and its derivative linearly
small in the distance to `Z`: there is `A` with
`‖D x‖ ≤ A * infDist x Z ^ 2` and `‖fderiv ℝ D x‖ ≤ A * infDist x Z` for `x` near `K`
(`IsCompact.exists_eventually_norm_le_mul_infDist_sq_and_norm_fderiv_le_mul_infDist`).
The zero-order version: if `D` is only `C¹` on `U` and vanishes at the points of `Z` in `U`,
then `‖D x‖ ≤ A * infDist x Z` for `x` near `K` (`IsCompact.exists_eventually_norm_le_mul_infDist`).

Both are the cases `N = 1` and `N = 0` of the bound for functions vanishing to a given order,
`IsCompact.exists_eventually_norm_iteratedFDeriv_le_mul_infDist_pow`, written with `D` and
`fderiv ℝ D` in place of the iterated derivatives of order `0` and `1`.

This is the calculus behind the Taylor bounds near a totally real submanifold in the proof of
Proposition 3.26 of Cieliebak–Eliashberg, where `Z` is the image of the submanifold in a chart.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.26
-/

public section

open Filter Metric Set
open scoped Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **A `C¹` function vanishing on a set is linearly small near it.** Let `D` be `C¹` on an
open set `U` of a finite-dimensional real normed space, with `D z = 0` at every `z ∈ Z ∩ U`. If
`K ⊆ Z` is compact and `K ⊆ U`, there is `A` such that `‖D x‖ ≤ A * infDist x Z` for all `x`
near `K`. -/
theorem IsCompact.exists_eventually_norm_le_mul_infDist
    {D : E → G} {Z K U : Set E} (hK : IsCompact K) (hKZ : K ⊆ Z) (hU : IsOpen U) (hKU : K ⊆ U)
    (hD : ContDiffOn ℝ 1 D U) (hD0 : ∀ z ∈ Z ∩ U, D z = 0) :
    ∃ A, ∀ᶠ x in 𝓝ˢ K, ‖D x‖ ≤ A * infDist x Z := by
  obtain ⟨C, hC⟩ := hK.exists_eventually_norm_iteratedFDeriv_le_mul_infDist_pow (N := 0) hKZ hU
    hKU (by simpa using hD) fun z hz j hj ↦ by
      obtain rfl := Nat.le_zero.1 hj
      ext; simp [hD0 z hz]
  exact ⟨C, hC.mono fun x hx ↦ by simpa using hx 0 (by omega)⟩

/-- **A function vanishing to first order on a set is quadratically small near it.** Let `D` be
`C²` on an open set `U` of a finite-dimensional real normed space, with `D z = 0` and
`fderiv ℝ D z = 0` at every `z ∈ Z ∩ U`. If `K ⊆ Z` is compact and `K ⊆ U`, there is `A` such
that `‖D x‖ ≤ A * infDist x Z ^ 2` and `‖fderiv ℝ D x‖ ≤ A * infDist x Z` for all `x` near
`K`. -/
theorem IsCompact.exists_eventually_norm_le_mul_infDist_sq_and_norm_fderiv_le_mul_infDist
    {D : E → G} {Z K U : Set E} (hK : IsCompact K) (hKZ : K ⊆ Z) (hU : IsOpen U) (hKU : K ⊆ U)
    (hD : ContDiffOn ℝ 2 D U) (hD0 : ∀ z ∈ Z ∩ U, D z = 0)
    (hD1 : ∀ z ∈ Z ∩ U, fderiv ℝ D z = 0) :
    ∃ A, ∀ᶠ x in 𝓝ˢ K,
      ‖D x‖ ≤ A * infDist x Z ^ 2 ∧ ‖fderiv ℝ D x‖ ≤ A * infDist x Z := by
  obtain ⟨C, hC⟩ := hK.exists_eventually_norm_iteratedFDeriv_le_mul_infDist_pow (N := 1) hKZ hU
    hKU hD fun z hz j hj ↦ by
      interval_cases j
      · ext; simp [hD0 z hz]
      · ext; simp [iteratedFDeriv_one_apply, hD1 z hz]
  exact ⟨C, hC.mono fun x hx ↦ ⟨by simpa using hx 0 (by omega), by
    simpa [norm_iteratedFDeriv_one] using hx 1 (by omega)⟩⟩
