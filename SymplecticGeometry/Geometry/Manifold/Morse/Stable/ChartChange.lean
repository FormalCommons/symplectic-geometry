/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.ChartChange
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import SymplecticGeometry.Geometry.Manifold.Morse.Bott.Chart.Basic

/-!
# Changing the Morse chart: the transition map at the centre

This file is a part of Tau Ceti's file `TauCeti/Geometry/Manifold/Morse/Stable/ChartChange.lean`,
as of the commit `ee9a02b7a0` of Tau Ceti, from which it was copied. It contains
the following steps of that file, which Tau Ceti uses there to build the change of negative
coordinates `TauCeti.MorseChart.negativeChange` between two Morse charts `φ`, `φ'` at the same
point:

* `TauCeti.MorseChart.zero_mem_transition_source`: the centre `0` of `φ` lies in the source of the
  transition map `φ' ∘ φ⁻¹`;
* `TauCeti.MorseChart.quadratic_comp_transition`: near `0`, the transition map carries the
  quadratic normal form of `φ'` to that of `φ`;
* `TauCeti.MorseChart.sum_weight_mul_coord_fderiv_transition_sq`: the derivative at `0` of the
  transition map preserves the diagonal quadratic form of the weights;
* `TauCeti.MorseChart.mfderiv_eq_fderiv_comp`: on the source of `φ`, the derivative of `φ'` is
  that of the transition map after that of `φ`.

They are stated under their Tau Ceti names and namespace, with Tau Ceti's statements, proofs and
docstrings. The one change is that they are public, where Tau Ceti's are `private`, since
`SymplecticGeometry/Geometry/Manifold/Morse/ChartHessian.lean` and
`SymplecticGeometry/Geometry/Manifold/Morse/Gradient/Cochain/OrientationLine.lean` use them.
Because of it, a move of Tau Ceti past this commit keeps this file: it can be deleted only once
Tau Ceti makes these declarations public. The file imports Tau Ceti's file itself, for the
definitions that these steps are about.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (orientations of the unstable manifolds and the Morse complex with integer
  coefficients).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseChart

variable (φ φ' : MorseChart E f x)

omit [FiniteDimensional ℝ E] in
/-- The centre `0` of `φ` lies in the source of the transition map `φ' ∘ φ⁻¹`. -/
theorem zero_mem_transition_source :
    (0 : E) ∈ (φ.toChart.symm.trans φ'.toChart).source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  exact ⟨by simpa using φ.zero_mem_toChart_target, by simp⟩

omit [FiniteDimensional ℝ E] in
/-- Near `0`, the transition map `φ' ∘ φ⁻¹` carries the quadratic normal form of `φ'` to that
of `φ`: both read `f` in the charts. -/
theorem quadratic_comp_transition :
    φ'.quadratic ∘ (φ.toChart.symm.trans φ'.toChart) =ᶠ[𝓝 0] φ.quadratic := by
  filter_upwards [(φ.toChart.symm.trans φ'.toChart).open_source.mem_nhds
    (φ.zero_mem_transition_source φ')] with z hz
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
  have h₁ := φ'.eq_quadratic _ hz.2
  have h₂ := φ.eq_quadratic _ (φ.toChart.map_target hz.1)
  rw [φ.toChart.right_inv hz.1] at h₂
  simp only [comp_apply, OpenPartialHomeomorph.coe_trans, MorseBottChart.quadratic_apply]
  linarith

omit [FiniteDimensional ℝ E] in
/-- The derivative at `0` of the transition map `φ' ∘ φ⁻¹` preserves the Hessian of the quadratic
normal forms: `Σᵢ w'ᵢ (L' (D v))ᵢ² = Σᵢ wᵢ (L v)ᵢ²`. -/
theorem sum_weight_mul_coord_fderiv_transition_sq (v : E) :
    ∑ i, φ'.weight i * φ'.coord (fderiv ℝ (φ.toChart.symm.trans φ'.toChart) 0 v) i ^ 2 =
      ∑ i, φ.weight i * φ.coord v i ^ 2 := by
  set τ := φ.toChart.symm.trans φ'.toChart
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ : ContDiffAt ℝ 2 τ 0 := contDiffAt_symm_trans_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (by simp) φ.mem_maximalAtlas)
    (IsManifold.maximalAtlas_subset_of_le (by simp) φ'.mem_maximalAtlas)
    (φ.zero_mem_transition_source φ')
  have hcomp := hessianQuadraticForm_comp (φ'.contDiff_quadratic.contDiffAt.of_le (by simp)) hτ
    (by rw [hτ0, fderiv_quadratic_eq_zero_iff])
  have hH : hessianQuadraticForm (φ'.quadratic ∘ τ) 0 = hessianQuadraticForm φ.quadratic 0 := by
    rw [hessianQuadraticForm_def, hessianQuadraticForm_def,
      (quadratic_comp_transition φ φ').fderiv.fderiv_eq]
  have h := congrArg (fun Q : QuadraticForm ℝ E ↦ Q v) (hcomp.symm.trans hH)
  simpa only [QuadraticMap.comp_apply, ContinuousLinearMap.coe_coe, hτ0,
    hessianQuadraticForm_quadratic] using h

omit [FiniteDimensional ℝ E] in
/-- On the source of `φ`, the derivative of `φ'` is the derivative of the transition map
`φ' ∘ φ⁻¹` after the derivative of `φ`. -/
theorem mfderiv_eq_fderiv_comp {z : M} (hz : z ∈ φ.toChart.source)
    (v : TangentSpace 𝓘(ℝ, E) z) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ'.toChart z v =
      fderiv ℝ (φ.toChart.symm.trans φ'.toChart) (φ.toChart z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart z v) := by
  rw [mfderiv_eq_fderiv_comp_of_eqOn φ.mem_maximalAtlas_one
    (h := φ.toChart.symm.trans φ'.toChart) (fun w hw ↦ by simp [φ.toChart.left_inv hw]) hz]
  rfl

end MorseChart

end TauCeti
