/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import SymplecticGeometry.Analysis.Complex.Pi
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UniformSpace.HeineCantor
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
`AffineMap.lineMap_apply_zero`). Its differentiability and its `C¹` distance to the inclusion are
the case `f = Complex.piOfRealCLM ι` of the general results
`DifferentiableAt.lineMap_of_mem_tsupport`,
`SymplecticGeometry.norm_lineMap_sub_le_of_mem_tsupport` and
`SymplecticGeometry.norm_fderiv_lineMap_sub_le_of_mem_tsupport`: where `φ` is `C¹`-close to the
inclusion on the closed support of `c`, so is the interpolated map, everywhere, with a loss of a
factor `1 + L`, `L` a bound on the derivative of `c`.

This file proves the next step: any map that is `C¹`-close enough to the inclusion on a
neighbourhood of a compact set `B` is injective on `B` and has maximal totally real tangent
images for a field of linear maps `J` that is continuous at the real points of `B` and for which
those real points are maximal totally real; how close depends only on `J` and `B`.

## Main results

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

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

/-- **Maps near the real points are injective and maximal totally real.** Let `B ⊆ ι → ℝ` be
compact and `U` an open neighbourhood of `B`, and let `J` be a field of real linear maps of
`ι → ℂ`, continuous at the real points `(x i : ℂ)ᵢ` of `B`, for which the real points
`Complex.piOfRealCLM ι` span a maximal totally real subspace there. Then there is `ε > 0`
such that every map `ρ : (ι → ℝ) → ι → ℂ` with derivative `ρ'` on `U` within `ε` of the
inclusion of the real points, and with values on `B` within `ε` of it, is injective on `B` and
has at each `x ∈ B` a tangent image `ρ' x` that is maximal totally real for `J (ρ x)`. -/
theorem exists_pos_injOn_and_isMaximalTotallyReal_of_near_piOfRealCLM
    {J : (ι → ℂ) → (ι → ℂ) →L[ℝ] ι → ℂ} {B U : Set (ι → ℝ)} (hB : IsCompact B)
    (hU : IsOpen U) (hBU : B ⊆ U) (hJc : ∀ x ∈ B, ContinuousAt J (Complex.piOfRealCLM ι x))
    (hJ : ∀ x ∈ B, IsMaximalTotallyReal (J (Complex.piOfRealCLM ι x)).toLinearMap
      (LinearMap.range (Complex.piOfRealCLM ι).toLinearMap)) :
    ∃ ε > 0, ∀ (ρ : (ι → ℝ) → ι → ℂ) (ρ' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℂ),
      (∀ x ∈ U, HasFDerivAt ρ (ρ' x) x) → (∀ x ∈ U, ‖ρ' x - Complex.piOfRealCLM ι‖ < ε) →
      (∀ x ∈ B, ‖ρ x - Complex.piOfRealCLM ι x‖ < ε) →
      InjOn ρ B ∧ ∀ x ∈ B, IsMaximalTotallyReal (J (ρ x)).toLinearMap
        (LinearMap.range (ρ' x).toLinearMap) := by
  set A := Complex.piOfRealCLM ι
  have hA : Injective A := Complex.piOfRealCLM_injective
  -- `J` is injective on the real points: they have half the dimension, so their image under
  -- `J`, a complement of them, has their dimension too.
  have hJA : ∀ x ∈ B, Injective ((J (A x)).comp A) := by
    intro x hx
    have hsum := Submodule.finrank_add_eq_of_isCompl (hJ x hx).isCompl
    rw [← LinearMap.range_comp, LinearMap.finrank_range_of_inj hA] at hsum
    have hrank := ((J (A x)).toLinearMap ∘ₗ A.toLinearMap).finrank_range_add_finrank_ker
    have hdim : Module.finrank ℝ (ι → ℂ) = 2 * Module.finrank ℝ (ι → ℝ) := by
      rw [Module.finrank_pi_fintype, Module.finrank_pi, Complex.finrank_real_complex]
      simp [mul_comm]
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, ContinuousLinearMap.toLinearMap_comp]
    exact Submodule.finrank_eq_zero.1 (by omega)
  -- The radius of the linear stability theorem along the real points of `B`.
  obtain ⟨ε₁, hε₁, hrad⟩ := exists_pos_isMaximalTotallyReal_range_of_continuousOn hB
    (continuousOn_const (c := A))
    (fun x hx ↦ ((hJc x hx).comp A.continuous.continuousAt).continuousWithinAt)
    (fun _ _ ↦ hA) hJA hJ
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
