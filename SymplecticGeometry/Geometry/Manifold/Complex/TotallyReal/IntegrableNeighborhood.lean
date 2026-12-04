/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Thickening
public import SymplecticGeometry.Analysis.Complex.Pi
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.UniformSpace.HeineCantor
import SymplecticGeometry.Analysis.Calculus.FDeriv.LineMap
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.RealPoints
import TauCeti.Analysis.Normed.Module.TotallyReal

/-!
# The integrable structure near a totally real disc, in a chart

This file works in `ι → ℂ`, whose real points are the image of the inclusion
`Complex.piOfRealCLM ι : (ι → ℝ) →L[ℝ] ι → ℂ`, `x ↦ (x i : ℂ)ᵢ`. It is the local part of
the construction, after [CieliebakEliashberg2012], Proposition 8.12, of an integrable complex
structure near a totally real disc that agrees with a given one where that one is integrable.

The first step interpolates, by a cutoff `c : (ι → ℝ) → ℝ` with values in `[0, 1]`, between the
inclusion of the real points and a map `φ` (a real analytic parametrization, in the
construction): the map `y ↦ AffineMap.lineMap (y i : ℂ)ᵢ (φ y) (c y)`, which is `φ` where
`c = 1` and the inclusion where `c = 0` (`AffineMap.lineMap_apply_one`,
`AffineMap.lineMap_apply_zero`). Where `φ` is `C¹`-close to the inclusion on the closed support
of `c`, so is the interpolated map, everywhere, with a loss of a factor `1 + L`, `L` a bound on
the derivative of `c`. Any map that is `C¹`-close enough to the inclusion on a neighbourhood of
a compact set `B` is injective on `B` and has maximal totally real tangent images for a field of
linear maps `J` that is continuous at the real points of `B` and for which those real points are
maximal totally real; how close depends only on `J` and `B`.

## Main results

* `SymplecticGeometry.differentiableAt_lineMap_piOfRealCLM`,
  `SymplecticGeometry.norm_lineMap_piOfRealCLM_sub_le`,
  `SymplecticGeometry.norm_fderiv_lineMap_piOfRealCLM_sub_le`: the interpolated map is
  differentiable, and `C¹`-close to the inclusion of the real points.
* `SymplecticGeometry.exists_pos_injOn_and_isMaximalTotallyReal_of_near_piOfRealCLM`: maps
  `C¹`-close to the inclusion of the real points are injective and maximal totally real. The
  injectivity is `SymplecticGeometry.injOn_of_hasFDerivAt_of_norm_sub_ofReal_le`, the total
  reality Tau Ceti's `TauCeti.exists_pos_isMaximalTotallyReal_range_of_continuousOn`, which
  perturbs the subspace and the linear structure together.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 8.
-/

public section

open Set Metric Function Filter Topology TauCeti
open AffineMap (lineMap)

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ι → ℂ} {c : (ι → ℝ) → ℝ} {x : ι → ℝ}

omit [Fintype ι] in
/-- The interpolation `y ↦ lineMap (y i : ℂ)ᵢ (φ y) (c y)` between the inclusion of the real
points and `φ` is differentiable at `x` if `c` is, and `φ` is wherever `x` lies in the closed
support of `c`. -/
theorem differentiableAt_lineMap_piOfRealCLM [Finite ι] (hc : DifferentiableAt ℝ c x)
    (hφ : x ∈ tsupport c → DifferentiableAt ℝ φ x) :
    DifferentiableAt ℝ (fun y ↦ lineMap (Complex.piOfRealCLM ι y) (φ y) (c y)) x := by
  have := Fintype.ofFinite ι
  by_cases hx : x ∈ tsupport c
  · exact (Complex.piOfRealCLM ι).differentiableAt.lineMap (hφ hx) hc
  · exact ((Complex.piOfRealCLM ι).hasFDerivAt.lineMap_of_eventuallyEq_zero
      (notMem_tsupport_iff_eventuallyEq.1 hx)).differentiableAt

/-- The interpolation `y ↦ lineMap (y i : ℂ)ᵢ (φ y) (c y)`, for `0 ≤ c x ≤ 1`, is within `ε` of
the inclusion of the real points at `x` if `φ` is wherever `x` lies in the closed support of
`c`. -/
theorem norm_lineMap_piOfRealCLM_sub_le {ε : ℝ} (hε : 0 ≤ ε) (hc₀ : 0 ≤ c x) (hc₁ : c x ≤ 1)
    (hφ : x ∈ tsupport c → ‖φ x - Complex.piOfRealCLM ι x‖ ≤ ε) :
    ‖lineMap (Complex.piOfRealCLM ι x) (φ x) (c x) - Complex.piOfRealCLM ι x‖ ≤ ε := by
  by_cases hx : x ∈ tsupport c
  · refine (norm_lineMap_sub_le_max _ _ _ hc₀ hc₁).trans ?_
    simpa [hε] using hφ hx
  · rw [image_eq_zero_of_notMem_tsupport hx, AffineMap.lineMap_apply_zero, sub_self, norm_zero]
    exact hε

/-- The derivative of the interpolation `y ↦ lineMap (y i : ℂ)ᵢ (φ y) (c y)` at `x` is within
`(1 + L) * ε` of the inclusion of the real points, if `0 ≤ c x ≤ 1`, `‖fderiv ℝ c x‖ ≤ L`, and
wherever `x` lies in the closed support of `c`, `φ` is differentiable at `x` with value and
derivative within `ε` of those of the inclusion. -/
theorem norm_fderiv_lineMap_piOfRealCLM_sub_le {ε L : ℝ} (hε : 0 ≤ ε)
    (hc : DifferentiableAt ℝ c x) (hc₀ : 0 ≤ c x) (hc₁ : c x ≤ 1) (hL : ‖fderiv ℝ c x‖ ≤ L)
    (hφ : x ∈ tsupport c → DifferentiableAt ℝ φ x ∧
      ‖fderiv ℝ φ x - Complex.piOfRealCLM ι‖ ≤ ε ∧ ‖φ x - Complex.piOfRealCLM ι x‖ ≤ ε) :
    ‖fderiv ℝ (fun y ↦ lineMap (Complex.piOfRealCLM ι y) (φ y) (c y)) x -
        Complex.piOfRealCLM ι‖ ≤ (1 + L) * ε := by
  set A := Complex.piOfRealCLM ι
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans hL
  by_cases hx : x ∈ tsupport c
  · obtain ⟨hφd, hφ', hφv⟩ := hφ hx
    refine (norm_fderiv_lineMap_sub_le A A.differentiableAt hφd hc hc₀ hc₁ hL).trans ?_
    rw [A.fderiv, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left hφv hL₀]
  · rw [(A.hasFDerivAt.lineMap_of_eventuallyEq_zero
      (notMem_tsupport_iff_eventuallyEq.1 hx)).fderiv, sub_self, norm_zero]
    exact mul_nonneg (add_nonneg zero_le_one hL₀) hε

/-- **Maps near the real points are injective and maximal totally real.** Let `B ⊆ ι → ℝ` be
compact and `U` an open neighbourhood of `B`, and let `J` be a field of real linear maps of
`ι → ℂ`, continuous and injective at the real points `(x i : ℂ)ᵢ` of `B`, for which the real
points `Complex.piOfRealCLM ι` span a maximal totally real subspace there. Then there is `ε > 0`
such that every map `ρ : (ι → ℝ) → ι → ℂ` with derivative `ρ'` on `U` within `ε` of the
inclusion of the real points, and with values on `B` within `ε` of it, is injective on `B` and
has at each `x ∈ B` a tangent image `ρ' x` that is maximal totally real for `J (ρ x)`. -/
theorem exists_pos_injOn_and_isMaximalTotallyReal_of_near_piOfRealCLM
    {J : (ι → ℂ) → (ι → ℂ) →L[ℝ] ι → ℂ} {B U : Set (ι → ℝ)} (hB : IsCompact B)
    (hU : IsOpen U) (hBU : B ⊆ U) (hJc : ∀ x ∈ B, ContinuousAt J (Complex.piOfRealCLM ι x))
    (hJi : ∀ x ∈ B, Injective (J (Complex.piOfRealCLM ι x)))
    (hJ : ∀ x ∈ B, IsMaximalTotallyReal (J (Complex.piOfRealCLM ι x)).toLinearMap
      (LinearMap.range (Complex.piOfRealCLM ι).toLinearMap)) :
    ∃ ε > 0, ∀ (ρ : (ι → ℝ) → ι → ℂ) (ρ' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℂ),
      (∀ x ∈ U, HasFDerivAt ρ (ρ' x) x) → (∀ x ∈ U, ‖ρ' x - Complex.piOfRealCLM ι‖ < ε) →
      (∀ x ∈ B, ‖ρ x - Complex.piOfRealCLM ι x‖ < ε) →
      InjOn ρ B ∧ ∀ x ∈ B, IsMaximalTotallyReal (J (ρ x)).toLinearMap
        (LinearMap.range (ρ' x).toLinearMap) := by
  set A := Complex.piOfRealCLM ι
  have hA : Injective A := fun y z h ↦ by
    simp only [A, Complex.piOfRealCLM_apply] at h
    exact funext fun i ↦ Complex.ofReal_injective (congrFun h i)
  -- The radius of the linear stability theorem along the real points of `B`.
  obtain ⟨ε₁, hε₁, hrad⟩ := exists_pos_isMaximalTotallyReal_range_of_continuousOn hB
    (continuousOn_const (c := A))
    (fun x hx ↦ ((hJc x hx).comp A.continuous.continuousAt).continuousWithinAt)
    (fun _ _ ↦ hA) (fun x hx ↦ (hJi x hx).comp hA) hJ
  -- A radius `η` on the values that keeps `J` within `ε₁` of its values at the real points.
  obtain ⟨η, hη, hJη⟩ := Metric.mem_uniformity_dist.1
    ((hB.image A.continuous).uniformContinuousAt_of_continuousAt J
      (by rintro _ ⟨x, hx, rfl⟩; exact hJc x hx) (Metric.dist_mem_uniformity hε₁))
  -- A thickening of `B` inside `U`, for the injectivity.
  obtain ⟨δ, hδ, hδU⟩ := hB.exists_thickening_subset_open hU hBU
  refine ⟨min (min (δ / 2) (1 / 2)) (min η ε₁), by positivity, fun ρ ρ' hρ hρ' hρB ↦ ⟨?_, ?_⟩⟩
  · refine injOn_of_hasFDerivAt_of_norm_sub_ofReal_le (fun x hx ↦ hρ x (hδU hx))
      (fun x hx ↦ ((hρ' x (hδU hx)).trans_le ?_).le) (fun x hx ↦ ?_)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [← Complex.piOfRealCLM_apply]
      exact (hρB x hx).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · intro x hx
    refine hrad x hx (ρ' x) (J (ρ x)) ((hρ' x (hBU hx)).trans_le ?_) ?_
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [← dist_eq_norm, dist_comm]
      refine hJη ?_ (mem_image_of_mem A hx)
      rw [dist_eq_norm, norm_sub_rev]
      exact (hρB x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))

end SymplecticGeometry

end
