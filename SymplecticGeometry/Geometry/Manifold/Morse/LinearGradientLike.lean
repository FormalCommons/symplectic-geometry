/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Calculus.FDeriv.QuadraticMap
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The linear field of a splitting is gradient-like for adapted quadratic forms

Let `E = U ⊕ W` be a splitting of a finite-dimensional real normed space, and let `A` be the
linear field that is the identity on `U` and minus the identity on `W`. For every quadratic form
`Q` that is positive definite on `U` and negative definite on `W`, the field `A` satisfies the
gradient-like inequality `c * (‖A z‖ ^ 2 + ‖dQ_z‖ ^ 2) ≤ dQ_z (A z)` at every point `z`, for some
`c > 0`. The field depends only on the splitting, so it serves every form adapted to it at once.

The inequality is the one of `SymplecticGeometry.IsGradientLikeAt.exists_pos_eventually_mul_le`,
here holding at every point rather than near one.

## Main results

* `SymplecticGeometry.exists_pos_mul_le_fderiv_apply_of_isCompl`: the gradient-like inequality for
  any continuous linear field that is the identity on `U` and minus the identity on `W`.
* `SymplecticGeometry.exists_pos_mul_le_fderiv_apply_projection_sub_projection`: the same for the
  field `U.projection W - W.projection U` itself.
* `SymplecticGeometry.exists_pos_mul_le_fderiv_apply_projection_sub_projection_pair`: the same
  field and one constant for two adapted forms at once.

## Implementation notes

The derivative of `Q` at `z` is `v ↦ polar Q z v` (Tau Ceti's `QuadraticMap.fderiv_apply`).
Writing `z = u + w` with `u ∈ U` and `w ∈ W`, the cross terms cancel and
`polar Q z (A z) = 2 * (Q u - Q w)`, which is positive for `z ≠ 0`. In finite dimension this
bounds it below by a positive multiple of `‖z‖ ^ 2` (Tau Ceti's
`IsCompact.exists_pos_forall_mul_norm_sq_le_compRight`, for the one field `A`); both `‖A z‖` and
`‖dQ_z‖` are bounded above by multiples of `‖z‖`.
-/

public section

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The field of a splitting is gradient-like for adapted forms.** Let `E = U ⊕ W` and let `A`
be a continuous linear field that is the identity on `U` and minus the identity on `W`. If the
quadratic form `Q` is positive definite on `U` and negative definite on `W`, then there is
`c > 0` with `c * (‖A z‖ ^ 2 + ‖dQ_z‖ ^ 2) ≤ dQ_z (A z)` at every point `z`. -/
theorem exists_pos_mul_le_fderiv_apply_of_isCompl {U W : Submodule ℝ E} (h : IsCompl U W)
    {Q : QuadraticForm ℝ E} (hU : (Q.restrict U).PosDef) (hW : ((-Q).restrict W).PosDef)
    {A : E →L[ℝ] E} (hAU : ∀ u ∈ U, A u = u) (hAW : ∀ w ∈ W, A w = -w) :
    ∃ c > 0, ∀ z, c * (‖A z‖ ^ 2 + ‖fderiv ℝ Q z‖ ^ 2) ≤ fderiv ℝ Q z (A z) := by
  -- The derivative of `Q`, as a continuous linear map of the point.
  set B : E →L[ℝ] E →L[ℝ] ℝ := (QuadraticMap.polarBilin Q).toContinuousBilinearMap
  have hB (z : E) : fderiv ℝ Q z = B z := by
    ext v
    rw [QuadraticMap.fderiv_apply, LinearMap.toContinuousBilinearMap_apply,
      QuadraticMap.polarBilin_apply_apply]
  -- Along `A`, the derivative is `2 * (Q p - Q q)`, where `z = p + q` with `p ∈ U`, `q ∈ W`.
  have hpol (z : E) : B z (A z) =
      2 * (Q (U.projection W h z) - Q (W.projection U h.symm z)) := by
    set p := U.projection W h z
    set q := W.projection U h.symm z
    have hz : p + q = z := Submodule.projection_add_projection_eq_self h z
    have hAz : A z = p - q := by
      rw [← hz, map_add, hAU p (Submodule.projection_apply_mem h z),
        hAW q (Submodule.projection_apply_mem h.symm z), sub_eq_add_neg]
    rw [← hB, QuadraticMap.fderiv_apply, hAz, ← hz, QuadraticMap.polar_add_left,
      QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right, QuadraticMap.polar_self,
      QuadraticMap.polar_self, QuadraticMap.polar_comm Q q p]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  -- This is positive for `z ≠ 0`, which gives the lower bound `m * ‖z‖ ^ 2 ≤ dQ_z (A z)`.
  obtain ⟨m, hm, hlow⟩ := (isCompact_singleton (x := A)).exists_pos_forall_mul_norm_sq_le_compRight
    B (by
      rintro _ rfl v hv
      rw [hpol]
      have hp := Submodule.projection_apply_mem h v
      have hq := Submodule.projection_apply_mem h.symm v
      have hp0 : 0 ≤ Q (U.projection W h v) := hU.nonneg ⟨_, hp⟩
      have hq0 : 0 ≤ -Q (W.projection U h.symm v) := hW.nonneg ⟨_, hq⟩
      by_cases hpv : U.projection W h v = 0
      · have hqv : W.projection U h.symm v ≠ 0 := fun hqv ↦ hv <| by
          rw [← Submodule.projection_add_projection_eq_self h v, hpv, hqv, add_zero]
        have : 0 < -Q (W.projection U h.symm v) :=
          hW ⟨_, hq⟩ (by simpa [Subtype.ext_iff] using hqv)
        linarith
      · have : 0 < Q (U.projection W h v) := hU ⟨_, hp⟩ (by simpa [Subtype.ext_iff] using hpv)
        linarith)
  set M := ‖A‖ ^ 2 + ‖B‖ ^ 2 + 1
  have hM : 0 < M := by positivity
  refine ⟨m / M, by positivity, fun z ↦ ?_⟩
  -- The upper bound `‖A z‖ ^ 2 + ‖dQ_z‖ ^ 2 ≤ M * ‖z‖ ^ 2`.
  have hup : ‖A z‖ ^ 2 + ‖fderiv ℝ Q z‖ ^ 2 ≤ M * ‖z‖ ^ 2 := by
    rw [hB]
    have h₁ := A.le_opNorm z
    have h₂ := B.le_opNorm z
    have h₁' : ‖A z‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h₂' : ‖B z‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    nlinarith [sq_nonneg ‖z‖]
  calc m / M * (‖A z‖ ^ 2 + ‖fderiv ℝ Q z‖ ^ 2) ≤ m / M * (M * ‖z‖ ^ 2) := by gcongr
    _ = m * ‖z‖ ^ 2 := by field_simp
    _ ≤ B z (A z) := hlow A rfl z
    _ = fderiv ℝ Q z (A z) := by rw [hB]

/-- **The field of a splitting is gradient-like for adapted forms.** For a splitting
`E = U ⊕ W`, the field `A = U.projection W - W.projection U`, which is the identity on `U` and
minus the identity on `W`, satisfies `c * (‖A z‖ ^ 2 + ‖dQ_z‖ ^ 2) ≤ dQ_z (A z)` at every point
`z`, for some `c > 0`, for every quadratic form `Q` that is positive definite on `U` and negative
definite on `W`. -/
theorem exists_pos_mul_le_fderiv_apply_projection_sub_projection {U W : Submodule ℝ E}
    (h : IsCompl U W) {Q : QuadraticForm ℝ E} (hU : (Q.restrict U).PosDef)
    (hW : ((-Q).restrict W).PosDef) :
    ∃ c > 0, ∀ z, c * (‖LinearMap.toContinuousLinearMap
        (U.projection W h - W.projection U h.symm) z‖ ^ 2 + ‖fderiv ℝ Q z‖ ^ 2) ≤
      fderiv ℝ Q z (LinearMap.toContinuousLinearMap (U.projection W h - W.projection U h.symm) z) :=
  exists_pos_mul_le_fderiv_apply_of_isCompl h hU hW
    (fun u hu ↦ by simp [Submodule.projection_apply_of_mem_left h hu,
      Submodule.projection_apply_eq_zero_iff, hu])
    (fun w hw ↦ by simp [Submodule.projection_apply_of_mem_left h.symm hw,
      Submodule.projection_apply_eq_zero_iff, hw])

/-- **One field and one constant for two adapted forms.** For a splitting `E = U ⊕ W`, let
`A = U.projection W - W.projection U`. If the quadratic forms `Q` and `Q'` are both positive
definite on `U` and negative definite on `W`, there is `c > 0` with
`c * (‖A z‖ ^ 2 + ‖dQ_z‖ ^ 2) ≤ dQ_z (A z)` and `c * (‖A z‖ ^ 2 + ‖dQ'_z‖ ^ 2) ≤ dQ'_z (A z)` at
every point `z`. -/
theorem exists_pos_mul_le_fderiv_apply_projection_sub_projection_pair {U W : Submodule ℝ E}
    (h : IsCompl U W) {Q Q' : QuadraticForm ℝ E} (hU : (Q.restrict U).PosDef)
    (hW : ((-Q).restrict W).PosDef) (hU' : (Q'.restrict U).PosDef)
    (hW' : ((-Q').restrict W).PosDef) :
    ∃ c > 0, ∀ z,
      c * (‖LinearMap.toContinuousLinearMap (U.projection W h - W.projection U h.symm) z‖ ^ 2 +
          ‖fderiv ℝ Q z‖ ^ 2) ≤
        fderiv ℝ Q z
          (LinearMap.toContinuousLinearMap (U.projection W h - W.projection U h.symm) z) ∧
      c * (‖LinearMap.toContinuousLinearMap (U.projection W h - W.projection U h.symm) z‖ ^ 2 +
          ‖fderiv ℝ Q' z‖ ^ 2) ≤
        fderiv ℝ Q' z
          (LinearMap.toContinuousLinearMap (U.projection W h - W.projection U h.symm) z) := by
  obtain ⟨c, hc, H⟩ := exists_pos_mul_le_fderiv_apply_projection_sub_projection h hU hW
  obtain ⟨c', hc', H'⟩ := exists_pos_mul_le_fderiv_apply_projection_sub_projection h hU' hW'
  refine ⟨min c c', lt_min hc hc', fun z ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left c c') (by positivity)).trans (H z)
  · exact (mul_le_mul_of_nonneg_right (min_le_right c c') (by positivity)).trans (H' z)

end SymplecticGeometry

end
