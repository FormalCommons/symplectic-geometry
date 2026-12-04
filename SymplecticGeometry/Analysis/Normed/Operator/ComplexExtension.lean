/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import SymplecticGeometry.Analysis.Normed.Operator.Pi

/-!
# Complex-linear maps close to the inclusion of the real points

A real-linear map `S : (ι → ℝ) → ι → ℂ` has a complex-linear extension
`z ↦ S (re z) + i S (im z)`. If `S` is within `1 / 2` of the inclusion `x ↦ (x i : ℂ)ᵢ` of the
real points, the extension is within `1` of the identity, hence invertible. So a complex-linear
map `D` with `D ∘ T` within `1 / 2` of the inclusion, for some real-linear `T`, is surjective:
its image contains that of the extension of `D ∘ T`.

## Main results

* `ContinuousLinearMap.surjective_of_norm_restrictScalars_comp_sub_lt`: a complex-linear map
  `D : E → ι → ℂ` is surjective once, composed with some real-linear `T : (ι → ℝ) → E`, it is
  within `1 / 2` of the inclusion of the real points.
-/

public section

open Function

namespace ContinuousLinearMap

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A complex-linear map `D : E → ι → ℂ` is surjective if, for some real-linear
`T : (ι → ℝ) → E`, the composite `D ∘ T` is within `1 / 2` in operator norm of the inclusion
`x ↦ (x i : ℂ)ᵢ` of the real points. -/
theorem surjective_of_norm_restrictScalars_comp_sub_lt {D : E →L[ℂ] ι → ℂ}
    {T : (ι → ℝ) →L[ℝ] E}
    (h : ‖(D.restrictScalars ℝ).comp T - piMap fun _ : ι ↦ Complex.ofRealCLM‖ < 1 / 2) :
    Surjective D := by
  set A : (ι → ℝ) →L[ℝ] ι → ℂ := piMap fun _ : ι ↦ Complex.ofRealCLM
  set S := (D.restrictScalars ℝ).comp T
  let R : (ι → ℂ) →L[ℝ] ι → ℝ := piMap fun _ : ι ↦ Complex.reCLM
  let J : (ι → ℂ) →L[ℝ] ι → ℝ := piMap fun _ : ι ↦ Complex.imCLM
  have hR : ‖R‖ ≤ 1 := norm_piMap_le zero_le_one fun _ ↦ Complex.reCLM_norm.le
  have hJ : ‖J‖ ≤ 1 := norm_piMap_le zero_le_one fun _ ↦ Complex.imCLM_norm.le
  -- the complex-linear extension `Q` of `S`, which is within `1` of the identity
  let Q : (ι → ℂ) →L[ℝ] ι → ℂ := S.comp R + Complex.I • S.comp J
  have hQ : ‖1 - Q‖ < 1 := by
    have hid : (1 : (ι → ℂ) →L[ℝ] ι → ℂ) = A.comp R + Complex.I • A.comp J := by
      ext z i
      simp [A, R, J, mul_comm Complex.I, Complex.re_add_im]
    have : 1 - Q = (A - S).comp R + Complex.I • (A - S).comp J := by
      rw [hid]
      simp only [Q, sub_comp]
      module
    rw [this]
    calc ‖(A - S).comp R + Complex.I • (A - S).comp J‖
        ≤ ‖A - S‖ * ‖R‖ + ‖A - S‖ * ‖J‖ := by
          refine (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) ?_)
          rw [norm_smul, Complex.norm_I, one_mul]
          exact opNorm_comp_le _ _
      _ ≤ ‖A - S‖ * 1 + ‖A - S‖ * 1 := by gcongr
      _ < 1 := by rw [norm_sub_rev]; linarith
  have hQs : Surjective Q :=
    (isUnit_iff_bijective.1 (sub_sub_cancel 1 Q ▸ IsUnit.one_sub_of_norm_lt_one hQ)).2
  intro z
  obtain ⟨w, rfl⟩ := hQs z
  exact ⟨T (R w) + Complex.I • T (J w), by simp [Q, S]⟩

end ContinuousLinearMap

end
