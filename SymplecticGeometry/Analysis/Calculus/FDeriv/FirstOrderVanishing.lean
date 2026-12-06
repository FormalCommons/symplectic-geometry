/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Thickening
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

A consequence for a real function `f ≥ 0` that is `C²` on an open set `s` and vanishes on a
compact set `P ⊆ s`: its derivative vanishes on `P`, since each point of `P` is a minimum, so
there are `r > 0` and `C > 0` with `f z ≤ C * ‖z - p‖ ^ 2` whenever `p ∈ P` and
`‖z - p‖ < r` (`IsCompact.exists_pos_le_mul_norm_sub_sq_of_nonneg`). This is a uniform
version, over `p ∈ P`, of Tau Ceti's `ContDiffAt.exists_abs_sub_le_mul_norm_sub_sq`
at a critical point.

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

/-- **A nonnegative `C²` function is quadratically small near a compact set of its zeros,
uniformly.** Let `f` be `C²` and nonnegative on an open set `s` of a finite-dimensional real
normed space, and let `P ⊆ s` be a compact set on which `f` vanishes. There are `r > 0` and
`C > 0` such that `f z ≤ C * ‖z - p‖ ^ 2` for every `p ∈ P` and every `z` with `‖z - p‖ < r`. -/
theorem IsCompact.exists_pos_le_mul_norm_sub_sq_of_nonneg
    {f : E → ℝ} {P s : Set E} (hP : IsCompact P) (hs : IsOpen s) (hPs : P ⊆ s)
    (hf : ContDiffOn ℝ 2 f s) (hf0 : ∀ x ∈ s, 0 ≤ f x) (hfP : ∀ p ∈ P, f p = 0) :
    ∃ r > 0, ∃ C > 0, ∀ p ∈ P, ∀ z, ‖z - p‖ < r → f z ≤ C * ‖z - p‖ ^ 2 := by
  have hf1 : ∀ p ∈ P ∩ s, fderiv ℝ f p = 0 := fun p hp ↦
    IsLocalMin.fderiv_eq_zero <| Filter.mem_of_superset (hs.mem_nhds hp.2) fun y hy ↦ by
      simpa [hfP p hp.1] using hf0 y hy
  obtain ⟨A, hA⟩ :=
    hP.exists_eventually_norm_le_mul_infDist_sq_and_norm_fderiv_le_mul_infDist subset_rfl hs hPs
      hf (fun p hp ↦ hfP p hp.1) hf1
  obtain ⟨r, hr, hrA⟩ := (hasBasis_nhdsSet_thickening hP).eventually_iff.1 hA
  refine ⟨r, hr, max A 1, by positivity, fun p hp z hz ↦ ?_⟩
  have hzP : z ∈ thickening r P :=
    ball_subset_thickening hp r (by rwa [mem_ball, dist_eq_norm])
  calc f z ≤ ‖f z‖ := Real.le_norm_self _
    _ ≤ A * infDist z P ^ 2 := (hrA hzP).1
    _ ≤ max A 1 * infDist z P ^ 2 := by gcongr; exact le_max_left _ _
    _ ≤ max A 1 * ‖z - p‖ ^ 2 := by
      gcongr
      · exact infDist_nonneg
      · rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hp
