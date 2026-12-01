/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FlatDbar
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Basic
public import TauCeti.LinearAlgebra.Complex.LinearPart
import Mathlib.Analysis.Complex.OperatorNorm
import SymplecticGeometry.LinearAlgebra.Complex.DominantLinearPart.AlmostComplex
import SymplecticGeometry.Analysis.Calculus.FDeriv.Radial
import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.Gaussian
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space

/-!
# Cut-off Gaussians, their uniform jet bounds and their model `∂̄`

The flat model of the peak sections of Donaldson and Auroux. For `k : ℕ` and a point `z` of a
real normed space, `SymplecticGeometry.peakFunction k z` is the complex number
`χ (‖z‖ / k ^ (1 / 6)) * exp (-‖z‖ ^ 2 / 4)`, a Gaussian cut off by the fixed smooth function
`χ = SymplecticGeometry.peakCutoff`, which is `1` on `(-∞, 1]` and `0` on `[2, ∞)`. On the
standard space `StdSpace ι = ℂⁿ`, `SymplecticGeometry.peakFunction_mul k j` is the `j`-th complex
coordinate `z_j`, read through Tau Ceti's `TauCeti.complexToRealEuclidean` (complex linear for
`stdComplexStructure ι` by `stdComplexStructure_complexToRealEuclidean`), times `peakFunction k`.

The power `k ^ (1 / 6)` is the real power `(k : ℝ) ^ (1 / 6 : ℝ)`.

The model `∂̄` and `∂`, `SymplecticGeometry.modelDbar` and
`SymplecticGeometry.modelDel`, which the last sections apply to the Gaussians, are defined in
`SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FlatDbar`.

## Main definitions

* `SymplecticGeometry.peakCutoff`: the cut-off `t ↦ smoothTransition (2 - t)`.
* `SymplecticGeometry.peakFunction`: the cut-off Gaussian.
* `SymplecticGeometry.peakFunction_mul`: a complex coordinate times the cut-off Gaussian.
* `SymplecticGeometry.gaussianConnectionForm`: the form `v ↦ -(⟪z, v⟫ + i ω₀(z, v)) / 2`, which
  is the model connection of the Gaussian `exp (-‖z‖ ^ 2 / 4)` at `z` divided by its value
  (`SymplecticGeometry.modelConnection_gaussian`). It is complex linear for `J₀`
  (`SymplecticGeometry.isComplexLinear_gaussianConnectionForm`) and has operator norm at most
  `‖z‖ / 2` (`SymplecticGeometry.norm_gaussianConnectionForm_le`). Read through
  `TauCeti.complexToRealEuclideanIsometry`, it is `-⟪u, v⟫ / 2`, with the Hermitian product of
  `ℂⁿ` (`SymplecticGeometry.gaussianConnectionForm_complexToRealEuclideanIsometry`).

## Main results

* `SymplecticGeometry.contDiff_peakFunction`, `SymplecticGeometry.contDiff_peakFunction_mul`:
  both are smooth.
* `SymplecticGeometry.tsupport_peakFunction_subset`,
  `SymplecticGeometry.tsupport_peakFunction_mul_subset`: for `k ≠ 0`, their supports lie in the
  closed ball of radius `2 * k ^ (1 / 6)`, and so, for every `ε > 0` and large `k`, in the ball
  of radius `ε * √k` (`SymplecticGeometry.eventually_tsupport_peakFunction_subset_ball`,
  `SymplecticGeometry.eventually_tsupport_peakFunction_mul_subset_ball`).
* `SymplecticGeometry.contDiff_gaussian`, `SymplecticGeometry.contDiff_ofReal_gaussian`,
  `SymplecticGeometry.contDiff_ofReal_exp_norm_sq_div_four`:
  the Gaussian `exp (-‖z‖ ^ 2 / 4)` and its inverse `exp (‖z‖ ^ 2 / 4)` are smooth,
  so the complex Gaussian is differentiable (`SymplecticGeometry.differentiableAt_ofReal_gaussian`);
  `SymplecticGeometry.three_div_four_le_exp_neg_norm_sq_div_four`: the Gaussian is at least
  `3 / 4` on the closed unit ball, and at most `1` everywhere
  (`SymplecticGeometry.exp_neg_norm_sq_div_four_le_one`,
  `SymplecticGeometry.norm_ofReal_exp_neg_norm_sq_div_four_le_one`);
  `SymplecticGeometry.fderiv_ofReal_gaussian_apply`: its
  derivative at `z` in the direction `v` is `-⟪z, v⟫ / 2` times its value, so it vanishes at the
  origin (`SymplecticGeometry.fderiv_ofReal_gaussian_zero`), and multiplying a map by the Gaussian
  does not change its derivative there (`SymplecticGeometry.fderiv_ofReal_gaussian_smul_zero`).
* `SymplecticGeometry.peakFunction_eqOn_ball`: on the ball of radius `k ^ (1 / 6)` the cut-off
  Gaussian is the Gaussian `exp (-‖z‖ ^ 2 / 4)`; so near a point of that ball, `f / peakFunction k`
  is `f * exp (‖z‖ ^ 2 / 4)` (`SymplecticGeometry.div_peakFunction_eventuallyEq`).
* `SymplecticGeometry.exp_neg_one_div_four_le_norm_peakFunction`: its lower bound `exp (-1 / 4)`
  on the closed unit ball, for `k ≥ 1`; `SymplecticGeometry.norm_peakFunction_le_one`: its
  upper bound `1`.
* `SymplecticGeometry.exists_jetNormAt_peakCutoff_norm_div_le`: the jet norms of the cut-offs
  `z ↦ χ (‖z‖ / s)` are bounded uniformly in `s ≥ 1`.
* `SymplecticGeometry.exists_jetNormAt_peakFunction_le`,
  `SymplecticGeometry.exists_jetNormAt_peakFunction_mul_le`: the **uniform Gaussian jet bounds**,
  `jetNormAt ℝ r (peakFunction k) z ≤ C * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)` with `C`, `N` and
  `c > 0` independent of `k` and `z`, and the same for `peakFunction_mul k j`, uniformly in `j`.
* `SymplecticGeometry.exists_jetNormAt_peakFunction_le_const`: the jet norms of
  `peakFunction k` are bounded uniformly in `k` and `z`.
* `SymplecticGeometry.modelDbar_gaussian`: the Gaussian `exp (-‖z‖ ^ 2 / 4)` has model `∂̄`
  zero, and so does `ℓ` times it for `ℓ` complex linear for `J₀`, such as a complex coordinate
  (`SymplecticGeometry.modelDbar_mul_gaussian_eq_zero_of_isComplexLinear`);
  `SymplecticGeometry.modelDel_gaussian`: its model `∂` at `z` is its value times
  `gaussianConnectionForm z`.
* `SymplecticGeometry.norm_modelDbarWith_gaussian_le`: for a field `J` of structures, the model
  `∂̄` of the Gaussian for `J` at `z` has norm at most `‖z‖ / 4 * ‖J z - J₀‖`.
* `SymplecticGeometry.exists_jetNormAt_modelDbar_peakFunction_le`,
  `SymplecticGeometry.exists_jetNormAt_modelDbar_peakFunction_mul_le`: the **model `∂̄` bounds**,
  `jetNormAt ℝ r (modelDbar (peakFunction k)) z ≤ C * k ^ (-1 / 2) * (1 + ‖z‖) ^ N *
  exp (-c * ‖z‖ ^ 2)` for `k ≥ 1`, and the same for `peakFunction_mul k j`, uniformly in `j`.
* `SymplecticGeometry.jetNormAt_coord_smul_le`,
  `SymplecticGeometry.jetNormAt_modelDbar_coord_smul_le`: a complex coordinate factor `z_i`
  turns a bound `C * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)` on the jet norm of a function, or of
  its model `∂̄`, into `2 ^ r * C * (1 + ‖z‖) ^ (N + 1) * exp (-c * ‖z‖ ^ 2)`.

## Implementation notes

The radial cut-off `u ↦ χ ‖u‖` is smooth by `ContDiff.comp_norm_of_eventuallyEq_const`, since
`χ` is constant near `0`. The cut-off part `z ↦ χ (‖z‖ / s)` is that function precomposed with
the scaling `z ↦ s⁻¹ • z`. For `s = 0` or `s ≥ 1` the scalar has norm at most `1`, so
`jetNormAt_comp_const_smul_le` bounds its jet norms by those of `u ↦ χ ‖u‖`, uniformly in `s`.
The jet norms of the Gaussian are bounded by `exists_jetNormAt_exp_neg_mul_norm_sq_le`, and
products by `jetNormAt_fun_mul_le` and `jetNormAt_fun_smul_le`. The complex coordinates are
Tau Ceti's `complexToRealEuclidean` followed by a projection, `TauCeti.complexToRealEuclideanCoord`.

That the Gaussian has model `∂̄` zero rests on the sign convention `ω₀(z, v) = ⟪J₀ z, v⟫`
(`stdForm_apply_eq_inner`): the derivative `-½ ⟪z, ·⟫ g` of the Gaussian `g`, from Tau Ceti's
`hasFDerivAt_exp_neg_mul_norm_sub_sq`, and the connection
term `-½ i ω₀(z, ·) g` add up to a complex-linear form. By the Leibniz rule the model `∂̄` of the
cut-off Gaussian is the Gaussian times the flat `∂̄` of the cut-off, whose jets vanish off the
annulus `k ^ (1 / 6) ≤ ‖z‖ ≤ 2 * k ^ (1 / 6)`. On that annulus `k ^ (1 / 2) ≤ ‖z‖ ^ 3`, which
gives the factor `k ^ (-1 / 2)` at the cost of the power `(1 + ‖z‖) ^ 3`.

## References

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  Lemmas 1–2
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open Metric TauCeti
open scoped Topology

namespace SymplecticGeometry

/-! ### The cut-off -/

/-- The fixed smooth cut-off `χ t = smoothTransition (2 - t)` of the peak functions: it is `1` for
`t ≤ 1`, `0` for `t ≥ 2`, and takes values in `[0, 1]`. -/
noncomputable def peakCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t)

theorem peakCutoff_def (t : ℝ) : peakCutoff t = Real.smoothTransition (2 - t) :=
  (rfl)

theorem contDiff_peakCutoff {n : ℕ∞} : ContDiff ℝ n peakCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem peakCutoff_of_le_one {t : ℝ} (ht : t ≤ 1) : peakCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem peakCutoff_of_two_le {t : ℝ} (ht : 2 ≤ t) : peakCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem peakCutoff_nonneg (t : ℝ) : 0 ≤ peakCutoff t :=
  Real.smoothTransition.nonneg _

theorem peakCutoff_le_one (t : ℝ) : peakCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem peakCutoff_ne_zero_iff {t : ℝ} : peakCutoff t ≠ 0 ↔ t < 2 := by
  rw [peakCutoff_def, Ne, Real.smoothTransition.zero_iff_nonpos, not_le, sub_pos]

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial cut-off `u ↦ χ ‖u‖` is smooth, since `χ` is constant near `0`. -/
theorem contDiff_peakCutoff_norm {n : ℕ∞} : ContDiff ℝ n fun u : E ↦ peakCutoff ‖u‖ :=
  contDiff_peakCutoff.comp_norm_of_eventuallyEq_const <| by
    filter_upwards [Iio_mem_nhds one_pos] with t ht
    rw [peakCutoff_of_le_one ht.le, peakCutoff_of_le_one zero_le_one]

/-- The radial cut-off `u ↦ χ ‖u‖` vanishes outside the closed ball of radius `2`. -/
theorem hasCompactSupport_peakCutoff_norm [FiniteDimensional ℝ E] :
    HasCompactSupport fun u : E ↦ peakCutoff ‖u‖ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) fun u hu ↦
    peakCutoff_of_two_le (le_of_lt (by simpa using hu))

/-- The scaled cut-off `z ↦ χ (‖z‖ / s)` is the radial cut-off precomposed with `z ↦ s⁻¹ • z`. -/
theorem peakCutoff_norm_div {s : ℝ} (hs : 0 ≤ s) (z : E) :
    peakCutoff (‖z‖ / s) = peakCutoff ‖s⁻¹ • z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hs, div_eq_inv_mul]

/-- The scaled cut-off `z ↦ χ (‖z‖ / s)` is smooth, for `s ≥ 0`. -/
theorem contDiff_peakCutoff_norm_div {n : ℕ∞} {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ n fun z : E ↦ peakCutoff (‖z‖ / s) := by
  simp_rw [peakCutoff_norm_div hs]
  exact contDiff_peakCutoff_norm.comp (contDiff_const_smul _)

/-- The jet norms of the scaled cut-offs `z ↦ χ (‖z‖ / s)` are bounded by a constant `C ≥ 0`
uniformly in `s`, for `s` equal to `0` or at least `1`. -/
theorem exists_jetNormAt_peakCutoff_norm_div_le [FiniteDimensional ℝ E] (r : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, (s = 0 ∨ 1 ≤ s) → ∀ z : E,
      jetNormAt ℝ r (fun z : E ↦ peakCutoff (‖z‖ / s)) z ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    hasCompactSupport_peakCutoff_norm.exists_bound_iteratedFDeriv
      (contDiff_peakCutoff_norm (E := E)) r
  refine ⟨(r + 1) * C, by positivity, fun s hs z ↦ ?_⟩
  have hs0 : 0 ≤ s := by rcases hs with rfl | hs <;> linarith
  have hs1 : ‖s⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg hs0]
    rcases hs with rfl | hs
    · simp
    · exact inv_le_one_of_one_le₀ hs
  simp_rw [peakCutoff_norm_div hs0]
  refine (jetNormAt_comp_const_smul_le r (fun u : E ↦ peakCutoff ‖u‖) hs1 z).trans ?_
  rw [jetNormAt_def]
  calc ∑ j ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ j (fun u : E ↦ peakCutoff ‖u‖) (s⁻¹ • z)‖
      ≤ ∑ _j ∈ Finset.range (r + 1), C :=
        Finset.sum_le_sum fun j hj ↦ hC j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _
    _ = (r + 1) * C := by simp

/-- The derivatives of the scaled cut-offs `z ↦ χ (‖z‖ / s)` scale like powers of `s⁻¹`: for an
order `r` there is `C ≥ 0` such that for `j ≤ r`, `s > 0` and every `z`, the `j`-th derivative at
`z` has norm at most `C / s ^ j`. -/
theorem exists_norm_iteratedFDeriv_peakCutoff_norm_div_le [FiniteDimensional ℝ E] (r : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ j ≤ r, ∀ s : ℝ, 0 < s → ∀ z : E,
      ‖iteratedFDeriv ℝ j (fun z : E ↦ peakCutoff (‖z‖ / s)) z‖ ≤ C / s ^ j := by
  obtain ⟨C, hC0, hC⟩ :=
    hasCompactSupport_peakCutoff_norm.exists_bound_iteratedFDeriv
      (contDiff_peakCutoff_norm (E := E)) r
  refine ⟨C, hC0, fun j hj s hs z ↦ ?_⟩
  simp_rw [peakCutoff_norm_div hs.le]
  rw [TauCeti.norm_iteratedFDeriv_comp_const_smul (fun u : E ↦ peakCutoff ‖u‖), Real.norm_eq_abs,
    abs_inv, abs_of_pos hs, inv_pow, inv_mul_eq_div]
  gcongr
  exact hC j hj _

end Radial

/-! ### The cut-off Gaussians -/

variable {E : Type*} [NormedAddCommGroup E]

/-- The **cut-off Gaussian** `χ (‖z‖ / k ^ (1 / 6)) * exp (-‖z‖ ^ 2 / 4)`, as a complex number,
with `χ = peakCutoff` and the real power `k ^ (1 / 6)`. -/
noncomputable def peakFunction (k : ℕ) (z : E) : ℂ :=
  (peakCutoff (‖z‖ / (k : ℝ) ^ (1 / 6 : ℝ)) * Real.exp (-‖z‖ ^ 2 / 4) : ℝ)

theorem peakFunction_def (k : ℕ) (z : E) :
    peakFunction k z =
      (peakCutoff (‖z‖ / (k : ℝ) ^ (1 / 6 : ℝ)) * Real.exp (-‖z‖ ^ 2 / 4) : ℝ) :=
  (rfl)

/-- The cut-off Gaussian is the inclusion `ℝ → ℂ` of the product of the real functions
`z ↦ χ (‖z‖ / k ^ (1 / 6))` and `z ↦ exp (-‖z‖ ^ 2 / 4)`. -/
theorem peakFunction_eq_ofRealCLM_comp (k : ℕ) :
    peakFunction (E := E) k = Complex.ofRealCLM ∘
      fun z : E ↦ peakCutoff (‖z‖ / (k : ℝ) ^ (1 / 6 : ℝ)) * Real.exp (-‖z‖ ^ 2 / 4) := by
  ext z
  rw [peakFunction_def, Function.comp_apply, Complex.ofRealCLM_apply]

/-- The Gaussian `exp (-‖z‖ ^ 2 / 4)` of the cut-off Gaussians is smooth: Tau Ceti's
`TauCeti.contDiff_exp_mul_norm_sq` for `α = -1 / 4`. -/
theorem contDiff_gaussian [InnerProductSpace ℝ E] {n : WithTop ℕ∞} :
    ContDiff ℝ n fun z : E ↦ Real.exp (-‖z‖ ^ 2 / 4) := by
  convert (TauCeti.contDiff_exp_mul_norm_sq (E := E) (-1 / 4)).of_le le_top using 3
  ring

/-- The Gaussian `exp (-‖z‖ ^ 2 / 4)`, as a complex function, is smooth. -/
theorem contDiff_ofReal_gaussian [InnerProductSpace ℝ E] {n : WithTop ℕ∞} :
    ContDiff ℝ n fun z : E ↦ (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_gaussian (E := E))

/-- The Gaussian `exp (-‖z‖ ^ 2 / 4)`, as a complex function, is differentiable at every point. -/
theorem differentiableAt_ofReal_gaussian [InnerProductSpace ℝ E] (z : E) :
    DifferentiableAt ℝ (fun y : E ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z :=
  contDiff_ofReal_gaussian.differentiable one_ne_zero z

/-- The derivative of the Gaussian `exp (-‖z‖ ^ 2 / 4)`, as a complex function: at `z`, in the
direction `v`, it is `-⟪z, v⟫ / 2` times the value at `z`. -/
theorem fderiv_ofReal_gaussian_apply [InnerProductSpace ℝ E] (z v : E) :
    fderiv ℝ (fun y : E ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z v =
      (-(2⁻¹ * inner ℝ z v) : ℝ) * Real.exp (-‖z‖ ^ 2 / 4) := by
  have he (y : E) : -(1 / 4 : ℝ) * ‖y - 0‖ ^ 2 = -‖y‖ ^ 2 / 4 := by
    rw [sub_zero]
    ring
  have h := Complex.ofRealCLM.hasFDerivAt.comp z
    (hasFDerivAt_exp_neg_mul_norm_sub_sq (1 / 4) (0 : E) z)
  simp only [he, Function.comp_def, Complex.ofRealCLM_apply] at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, sub_zero,
    Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

/-- The Gaussian `exp (-‖z‖ ^ 2 / 4)`, as a complex function, has derivative `0` at the
origin. -/
theorem fderiv_ofReal_gaussian_zero [InnerProductSpace ℝ E] :
    fderiv ℝ (fun y : E ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) 0 = 0 := by
  ext v
  rw [fderiv_ofReal_gaussian_apply, zero_apply, inner_zero_left]
  simp

/-- Multiplying a map `F` into a complex normed space by the Gaussian `exp (-‖w‖ ^ 2 / 4)` does
not change its real derivative at the origin, where `F` is differentiable: the Gaussian is `1`
there and its derivative is `0` (`SymplecticGeometry.fderiv_ofReal_gaussian_zero`). -/
theorem fderiv_ofReal_gaussian_smul_zero [InnerProductSpace ℝ E] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {F : E → V} (hF : DifferentiableAt ℝ F 0) :
    fderiv ℝ (fun w ↦ (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) • F w) 0 = fderiv ℝ F 0 := by
  rw [fderiv_fun_smul (differentiableAt_ofReal_gaussian 0) hF, fderiv_ofReal_gaussian_zero]
  simp

/-- On the closed unit ball the Gaussian `exp (-‖z‖ ^ 2 / 4)` is at least `3 / 4`. -/
theorem three_div_four_le_exp_neg_norm_sq_div_four {z : E} (hz : ‖z‖ ≤ 1) :
    3 / 4 ≤ Real.exp (-‖z‖ ^ 2 / 4) := by
  have := Real.add_one_le_exp (-‖z‖ ^ 2 / 4)
  have := norm_nonneg z
  nlinarith

/-- The Gaussian `exp (-‖z‖ ^ 2 / 4)` is at most `1`. -/
theorem exp_neg_norm_sq_div_four_le_one (z : E) : Real.exp (-‖z‖ ^ 2 / 4) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖z‖])

/-- The Gaussian `exp (-‖z‖ ^ 2 / 4)`, cast to `ℂ`, has norm at most `1`. -/
theorem norm_ofReal_exp_neg_norm_sq_div_four_le_one (z : E) :
    ‖(Real.exp (-‖z‖ ^ 2 / 4) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_norm_sq_div_four_le_one z

/-- The inverse Gaussian `exp (‖z‖ ^ 2 / 4)` times the Gaussian `exp (-‖z‖ ^ 2 / 4)`, both cast
to `ℂ`, is `1`. -/
theorem ofReal_exp_norm_sq_div_four_mul_ofReal_exp_neg_norm_sq_div_four (z : E) :
    (Real.exp (‖z‖ ^ 2 / 4) : ℂ) * Real.exp (-‖z‖ ^ 2 / 4) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, show ‖z‖ ^ 2 / 4 + -‖z‖ ^ 2 / 4 = 0 by ring,
    Real.exp_zero, Complex.ofReal_one]

/-- The inverse Gaussian `exp (‖z‖ ^ 2 / 4)`, as a complex function, is smooth: Tau Ceti's
`TauCeti.contDiff_exp_mul_norm_sq` for `α = 1 / 4`. -/
theorem contDiff_ofReal_exp_norm_sq_div_four [InnerProductSpace ℝ E] {n : WithTop ℕ∞} :
    ContDiff ℝ n fun z : E ↦ (Real.exp (‖z‖ ^ 2 / 4) : ℂ) := by
  have h : ContDiff ℝ n fun z : E ↦ Real.exp (‖z‖ ^ 2 / 4) := by
    convert (TauCeti.contDiff_exp_mul_norm_sq (E := E) (1 / 4)).of_le le_top using 3
    ring
  exact Complex.ofRealCLM.contDiff.comp h

/-- The jet norms of the Gaussian `exp (-‖z‖ ^ 2 / 4)` are at most a nonnegative constant times
`exp (-‖z‖ ^ 2 / 8)`: `exists_jetNormAt_exp_neg_mul_norm_sq_le` for `a = 1 / 4`. -/
private theorem exists_jetNormAt_gaussian_le [InnerProductSpace ℝ E] (r : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ z : E,
      jetNormAt ℝ r (fun z : E ↦ Real.exp (-‖z‖ ^ 2 / 4)) z ≤ B * Real.exp (-‖z‖ ^ 2 / 8) := by
  obtain ⟨B, hB⟩ := exists_jetNormAt_exp_neg_mul_norm_sq_le (E := E) r (a := 1 / 4) (by norm_num)
  have hG : (fun z : E ↦ Real.exp (-(1 / 4 * ‖z‖ ^ 2))) = fun z ↦ Real.exp (-‖z‖ ^ 2 / 4) := by
    ext z
    ring_nf
  have hG' (z : E) : Real.exp (-(1 / 4 * ‖z‖ ^ 2) / 2) = Real.exp (-‖z‖ ^ 2 / 8) := by
    ring_nf
  simp_rw [hG, hG'] at hB
  refine ⟨B, ?_, hB⟩
  simpa using (jetNormAt_nonneg _ _ _).trans (hB 0)

theorem contDiff_peakFunction [InnerProductSpace ℝ E] {n : ℕ∞} (k : ℕ) :
    ContDiff ℝ n (peakFunction (E := E) k) := by
  rw [peakFunction_eq_ofRealCLM_comp]
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_peakCutoff_norm_div (by positivity)).mul
    contDiff_gaussian)

/-- The cut-off Gaussian is the Gaussian `exp (-‖z‖ ^ 2 / 4)` on the ball of radius
`k ^ (1 / 6)`. -/
theorem peakFunction_eqOn_ball (k : ℕ) :
    Set.EqOn (peakFunction (E := E) k) (fun z ↦ (Real.exp (-‖z‖ ^ 2 / 4) : ℂ))
      (ball 0 ((k : ℝ) ^ (1 / 6 : ℝ))) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hs : 0 < (k : ℝ) ^ (1 / 6 : ℝ) := (norm_nonneg z).trans_lt hz
  rw [peakFunction_def, peakCutoff_of_le_one ((div_le_one hs).2 hz.le), one_mul]

/-- Near a point of the ball of radius `k ^ (1 / 6)`, where the cut-off Gaussian is the Gaussian,
the quotient of `f` by `peakFunction k` is `f * exp (‖·‖ ^ 2 / 4)`. -/
theorem div_peakFunction_eventuallyEq (k : ℕ) (f : E → ℂ) {z : E}
    (hz : ‖z‖ < (k : ℝ) ^ (1 / 6 : ℝ)) :
    (fun y ↦ f y / peakFunction k y) =ᶠ[𝓝 z] fun y ↦ f y * Real.exp (‖y‖ ^ 2 / 4) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with y hy
  rw [peakFunction_eqOn_ball k hy, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, neg_div,
    neg_neg]

/-- For `k ≥ 1`, the cut-off Gaussian has modulus at least `exp (-1 / 4)` on the closed unit
ball. -/
theorem exp_neg_one_div_four_le_norm_peakFunction {k : ℕ} (hk : 1 ≤ k) {z : E} (hz : ‖z‖ ≤ 1) :
    Real.exp (-1 / 4) ≤ ‖peakFunction k z‖ := by
  have hs : 1 ≤ (k : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hs0 : 0 < (k : ℝ) ^ (1 / 6 : ℝ) := zero_lt_one.trans_le hs
  rw [peakFunction_def, peakCutoff_of_le_one ((div_le_one hs0).2 (hz.trans hs)), one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  gcongr
  nlinarith [norm_nonneg z]

/-- The cut-off Gaussian has modulus at most `1`: it is a product of two real functions with
values in `[0, 1]`. -/
theorem norm_peakFunction_le_one (k : ℕ) (z : E) : ‖peakFunction k z‖ ≤ 1 := by
  rw [peakFunction_def, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (peakCutoff_nonneg _) (Real.exp_pos _).le)]
  exact (mul_le_mul (peakCutoff_le_one _) (exp_neg_norm_sq_div_four_le_one z)
    (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)

/-- The cut-off Gaussian is `1` at the origin. -/
@[simp]
theorem peakFunction_zero (k : ℕ) : peakFunction k (0 : E) = 1 := by
  rw [peakFunction_def, norm_zero, zero_div, peakCutoff_of_le_one zero_le_one]
  simp

/-- The support of the cut-off Gaussian lies in the closed ball of radius `2 * k ^ (1 / 6)`, for
`k ≠ 0`. -/
theorem tsupport_peakFunction_subset {k : ℕ} (hk : k ≠ 0) :
    tsupport (peakFunction (E := E) k) ⊆ closedBall 0 (2 * (k : ℝ) ^ (1 / 6 : ℝ)) := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  have hs : 0 < (k : ℝ) ^ (1 / 6 : ℝ) := by positivity
  rw [Function.mem_support, peakFunction_def, Complex.ofReal_ne_zero] at hz
  have h := peakCutoff_ne_zero_iff.1 (left_ne_zero_of_mul hz)
  rw [mem_closedBall_zero_iff]
  exact ((div_lt_iff₀ hs).1 h).le

/-- For every `ε > 0` and all large `k`, the support of the cut-off Gaussian lies in the ball of
radius `ε * √k`. -/
theorem eventually_tsupport_peakFunction_subset_ball {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, tsupport (peakFunction (E := E) k) ⊆ ball 0 (ε * √k) := by
  filter_upwards [Real.eventually_mul_rpow_one_sixth_lt_mul_sqrt 2 hε,
    Filter.eventually_ge_atTop 1] with k hk hk1
  exact (tsupport_peakFunction_subset (by omega)).trans (closedBall_subset_ball hk)

/-- The **uniform Gaussian jet bound** for the cut-off Gaussians: for every order `r` there are
`C`, `N` and `c > 0` such that `jetNormAt ℝ r (peakFunction k) z ≤ C * (1 + ‖z‖) ^ N *
exp (-c * ‖z‖ ^ 2)` for all `k` and `z`. -/
theorem exists_jetNormAt_peakFunction_le [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (r : ℕ) :
    ∃ C N, ∃ c > 0, ∀ (k : ℕ) (z : E),
      jetNormAt ℝ r (peakFunction k) z ≤ C * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2) := by
  obtain ⟨A, hA0, hA⟩ := exists_jetNormAt_peakCutoff_norm_div_le (E := E) r
  obtain ⟨B, -, hB⟩ := exists_jetNormAt_gaussian_le (E := E) r
  refine ⟨2 ^ r * A * B, 0, 1 / 8, by norm_num, fun k z ↦ ?_⟩
  set s := (k : ℝ) ^ (1 / 6 : ℝ)
  have hs : s = 0 ∨ 1 ≤ s := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · left; simp [s]
    · right; exact Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hχ : ContDiff ℝ r fun z : E ↦ peakCutoff (‖z‖ / s) :=
    contDiff_peakCutoff_norm_div (by positivity)
  have hg : ContDiff ℝ r fun z : E ↦ Real.exp (-‖z‖ ^ 2 / 4) := contDiff_gaussian
  rw [peakFunction_eq_ofRealCLM_comp]
  refine (jetNormAt_comp_left_le _ (hχ.mul hg).contDiffAt).trans ?_
  rw [Complex.ofRealCLM_norm, one_mul]
  refine (jetNormAt_fun_mul_le hχ.contDiffAt hg.contDiffAt).trans ?_
  calc (2 : ℝ) ^ r * jetNormAt ℝ r (fun z : E ↦ peakCutoff (‖z‖ / s)) z *
        jetNormAt ℝ r (fun z : E ↦ Real.exp (-‖z‖ ^ 2 / 4)) z
      ≤ 2 ^ r * A * (B * Real.exp (-‖z‖ ^ 2 / 8)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hA s hs z) (by positivity)) (hB z)
          (jetNormAt_nonneg _ _ _) (by positivity)
    _ = _ := by ring_nf

/-- The jet norms of the cut-off Gaussians are bounded: for every order `r` there is `B` with
`jetNormAt ℝ r (peakFunction k) z ≤ B` for all `k` and `z`. -/
theorem exists_jetNormAt_peakFunction_le_const [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (r : ℕ) : ∃ B, ∀ (k : ℕ) (z : E), jetNormAt ℝ r (peakFunction k) z ≤ B := by
  obtain ⟨C, N, c, hc, h⟩ := exists_jetNormAt_peakFunction_le (E := E) r
  refine ⟨max C 0 * N.factorial * Real.exp (1 + 1 / (4 * c)), fun k z ↦ (h k z).trans ?_⟩
  have h1 : (1 + ‖z‖) ^ N ≤ N.factorial * Real.exp (1 + ‖z‖) := by
    have := Real.pow_div_factorial_le_exp (1 + ‖z‖) (by positivity) N
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : 1 + ‖z‖ + -c * ‖z‖ ^ 2 ≤ 1 + 1 / (4 * c) := by
    have hu : 4 * c * (1 / (4 * c)) = 1 := by field_simp
    have hu0 : 0 ≤ 1 / (4 * c) := by positivity
    nlinarith [mul_nonneg (sq_nonneg (2 * c * ‖z‖ - 1)) hu0]
  calc C * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)
      ≤ max C 0 * (N.factorial * Real.exp (1 + ‖z‖)) * Real.exp (-c * ‖z‖ ^ 2) := by
        gcongr
        exact le_max_left _ _
    _ = max C 0 * N.factorial * Real.exp (1 + ‖z‖ + -c * ‖z‖ ^ 2) := by
        rw [Real.exp_add (1 + ‖z‖)]; ring
    _ ≤ _ := by gcongr

/-! ### A complex coordinate times the cut-off Gaussian -/

variable {ι : Type*} [Fintype ι]

/-- The cut-off Gaussian times the `j`-th complex coordinate `z_j` of `StdSpace ι`, the
coordinate `j` of `(complexToRealEuclidean ι).symm z`, which is complex linear for
`stdComplexStructure ι`. -/
noncomputable def peakFunction_mul (k : ℕ) (j : ι) (z : StdSpace ι) : ℂ :=
  (TauCeti.complexToRealEuclidean ι).symm z j * peakFunction k z

theorem peakFunction_mul_def (k : ℕ) (j : ι) (z : StdSpace ι) :
    peakFunction_mul k j z = (TauCeti.complexToRealEuclidean ι).symm z j * peakFunction k z :=
  (rfl)

private theorem peakFunction_mul_eq (k : ℕ) (j : ι) :
    peakFunction_mul k j =
      fun z ↦ TauCeti.complexToRealEuclideanCoord ι j z • peakFunction k z := by
  ext z
  rw [peakFunction_mul_def, TauCeti.complexToRealEuclideanCoord_apply, smul_eq_mul]

theorem contDiff_peakFunction_mul {n : ℕ∞} (k : ℕ) (j : ι) :
    ContDiff ℝ n (peakFunction_mul k j) := by
  rw [peakFunction_mul_eq]
  exact (TauCeti.complexToRealEuclideanCoord ι j).contDiff.smul (contDiff_peakFunction k)

/-- The support of `peakFunction_mul k j` lies in the closed ball of radius `2 * k ^ (1 / 6)`, for
`k ≠ 0`. -/
theorem tsupport_peakFunction_mul_subset {k : ℕ} (hk : k ≠ 0) (j : ι) :
    tsupport (peakFunction_mul k j) ⊆ closedBall 0 (2 * (k : ℝ) ^ (1 / 6 : ℝ)) := by
  have : peakFunction_mul k j =
      (fun z ↦ (TauCeti.complexToRealEuclidean ι).symm z j) * peakFunction k := by
    ext z
    rw [peakFunction_mul_def, Pi.mul_apply]
  rw [this]
  exact tsupport_mul_subset_right.trans (tsupport_peakFunction_subset hk)

/-- For every `ε > 0` and all large `k`, the support of `peakFunction_mul k j` lies in the ball of
radius `ε * √k`, for every `j`. -/
theorem eventually_tsupport_peakFunction_mul_subset_ball {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ j : ι, tsupport (peakFunction_mul k j) ⊆ ball 0 (ε * √k) := by
  filter_upwards [Real.eventually_mul_rpow_one_sixth_lt_mul_sqrt 2 hε,
    Filter.eventually_ge_atTop 1] with k hk hk1 j
  exact (tsupport_peakFunction_mul_subset (by omega) j).trans (closedBall_subset_ball hk)

/-- **A coordinate factor in a Gaussian jet bound.** If `f` is `C^r` at `z` and its `r`-jet norm
at `z` is at most `C * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)`, then the `r`-jet norm at `z` of the
`i`-th complex coordinate `z_i` times `f` is at most
`2 ^ r * C * (1 + ‖z‖) ^ (N + 1) * exp (-c * ‖z‖ ^ 2)`. -/
theorem jetNormAt_coord_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {r : ℕ} {f : StdSpace ι → F} {z : StdSpace ι}
    (hf : ContDiffAt ℝ r f z) (i : ι) {C c : ℝ} {N : ℕ}
    (h : jetNormAt ℝ r f z ≤ C * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)) :
    jetNormAt ℝ r (fun y ↦ complexToRealEuclideanCoord ι i y • f y) z ≤
      2 ^ r * C * (1 + ‖z‖) ^ (N + 1) * Real.exp (-c * ‖z‖ ^ 2) := by
  set L := complexToRealEuclideanCoord ι i
  refine (jetNormAt_fun_smul_le L.contDiff.contDiffAt hf).trans ?_
  calc (2 : ℝ) ^ r * jetNormAt ℝ r L z * jetNormAt ℝ r f z
      ≤ 2 ^ r * (1 + ‖z‖) * (C * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (jetNormAt_continuousLinearMap_le_one_add_norm
          (norm_complexToRealEuclideanCoord_le i) r z) (by positivity)) h
          (jetNormAt_nonneg _ _ _) (by positivity)
    _ = _ := by ring

/-- The **uniform Gaussian jet bound** for the coordinates times the cut-off Gaussians: for every
order `r` there are `C`, `N` and `c > 0` such that
`jetNormAt ℝ r (peakFunction_mul k j) z ≤ C * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)` for all `k`,
`j` and `z`. -/
theorem exists_jetNormAt_peakFunction_mul_le (r : ℕ) :
    ∃ C N, ∃ c > 0, ∀ (k : ℕ) (j : ι) (z : StdSpace ι),
      jetNormAt ℝ r (peakFunction_mul k j) z ≤ C * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2) := by
  obtain ⟨C, N, c, hc, h⟩ := exists_jetNormAt_peakFunction_le (E := StdSpace ι) r
  refine ⟨2 ^ r * C, N + 1, c, hc, fun k j z ↦ ?_⟩
  rw [peakFunction_mul_eq]
  exact jetNormAt_coord_smul_le (contDiff_peakFunction k).contDiffAt j (h k z)

/-! ### The model `∂̄` and `∂` of the Gaussian -/

/-- **The Gaussian is model-holomorphic**: the model `∂̄` of `z ↦ exp (-‖z‖ ^ 2 / 4)` vanishes. -/
theorem modelDbar_gaussian :
    modelDbar (fun z : StdSpace ι ↦ (Real.exp (-‖z‖ ^ 2 / 4) : ℂ)) = 0 := by
  ext z v
  rw [modelDbar_apply, flatDbar_apply, fderiv_ofReal_gaussian_apply,
    fderiv_ofReal_gaussian_apply, stdForm_apply_eq_inner, inner_stdComplexStructure_right]
  simp only [Complex.real_smul, zero_apply, Pi.zero_apply]
  push_cast
  ring

/-- The **connection form of the Gaussian** at `z`: the real-linear form
`v ↦ -(⟪z, v⟫ + i ω₀(z, v)) / 2`, with `ω₀ = stdForm ι`. It is the model connection of the
Gaussian `G = exp (-‖·‖ ^ 2 / 4)` at `z` divided by `G z` (`modelConnection_gaussian`), and it
is complex linear for `J₀` and multiplication by `i`
(`gaussianConnectionForm_apply_stdComplexStructure`). -/
noncomputable def gaussianConnectionForm (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  -(2⁻¹ : ℝ) • ((innerSL ℝ z).smulRight (1 : ℂ) +
    (LinearMap.toContinuousLinearMap ((stdForm ι).toBilinForm z)).smulRight Complex.I)

theorem gaussianConnectionForm_def (z : StdSpace ι) :
    gaussianConnectionForm z = -(2⁻¹ : ℝ) • ((innerSL ℝ z).smulRight (1 : ℂ) +
      (LinearMap.toContinuousLinearMap ((stdForm ι).toBilinForm z)).smulRight Complex.I) :=
  (rfl)

theorem gaussianConnectionForm_apply (z v : StdSpace ι) :
    gaussianConnectionForm z v =
      -2⁻¹ * ((inner ℝ z v : ℝ) + Complex.I * (stdForm ι z v : ℝ)) := by
  rw [gaussianConnectionForm_def]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap',
    Complex.real_smul]
  push_cast
  ring

/-- The connection form of the Gaussian is complex linear for `J₀` and multiplication by `i`:
`μ z (J₀ v) = i μ z v`, for `μ = gaussianConnectionForm`. -/
theorem gaussianConnectionForm_apply_stdComplexStructure (z v : StdSpace ι) :
    gaussianConnectionForm z (stdComplexStructure ι v) =
      Complex.I * gaussianConnectionForm z v := by
  rw [gaussianConnectionForm_apply, gaussianConnectionForm_apply, stdForm_apply_eq_inner,
    stdForm_apply_eq_inner, inner_stdComplexStructure_right,
    inner_stdComplexStructure_stdComplexStructure]
  push_cast
  linear_combination (2⁻¹ * (inner ℝ (stdComplexStructure ι z) v : ℂ)) * Complex.I_sq

/-- Read through the isometry `e = complexToRealEuclideanIsometry ι`, the connection form of the
Gaussian is minus half the Hermitian product: `μ (e u) (e v) = -⟪u, v⟫ / 2`, for
`μ = gaussianConnectionForm`. -/
theorem gaussianConnectionForm_complexToRealEuclideanIsometry (u v : EuclideanSpace ℂ ι) :
    gaussianConnectionForm (complexToRealEuclideanIsometry ι u)
        (complexToRealEuclideanIsometry ι v) = -2⁻¹ * inner ℂ u v := by
  rw [gaussianConnectionForm_apply, stdForm_apply_eq_im_inner, LinearIsometryEquiv.inner_map_map,
    EuclideanSpace.real_inner_eq_re_inner, mul_comm Complex.I, Complex.re_add_im]

/-- The connection form of the Gaussian is complex linear for `J₀` and multiplication by `i`. -/
theorem isComplexLinear_gaussianConnectionForm (z : StdSpace ι) :
    IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
      (gaussianConnectionForm z : StdSpace ι →ₗ[ℝ] ℂ) :=
  isComplexLinear_of_apply fun v ↦ by
    simp [gaussianConnectionForm_apply_stdComplexStructure,
      AlmostComplexStructure.ofComplexModule_apply]

/-- The connection form of the Gaussian is its own complex-linear part, for `J₀` and
multiplication by `i`. -/
@[simp]
theorem complexLinearPartContinuousLinearMap_gaussianConnectionForm (z : StdSpace ι) :
    complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
        (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (gaussianConnectionForm z) =
      gaussianConnectionForm z := by
  have h := isComplexLinear_gaussianConnectionForm z
  rw [← coe_stdComplexStructureCLM] at h
  exact h.complexLinearPartContinuousLinearMap_smulIEquiv_eq

/-- The operator norm of the connection form of the Gaussian at `z` is at most `‖z‖ / 2`. -/
theorem norm_gaussianConnectionForm_le (z : StdSpace ι) :
    ‖gaussianConnectionForm z‖ ≤ ‖z‖ / 2 := by
  have h := AlmostComplexStructure.norm_le_of_re_apply_eq_inner (J := stdComplexStructure ι)
    inner_stdComplexStructure_stdComplexStructure (A := gaussianConnectionForm z)
    (a := -(2⁻¹ : ℝ) • z) (fun v ↦ by simp [gaussianConnectionForm_apply, inner_smul_left])
    (fun v ↦ by
      rw [map_smul, inner_smul_left, ← stdForm_apply_eq_inner]
      simp [gaussianConnectionForm_apply])
  rwa [norm_smul, norm_neg, norm_inv, Real.norm_ofNat, inv_mul_eq_div] at h

/-- **The model connection of the Gaussian**: at `z`, the model connection of
`G = exp (-‖·‖ ^ 2 / 4)` is `G z` times the connection form `gaussianConnectionForm z`. -/
theorem modelConnection_gaussian (z : StdSpace ι) :
    modelConnection (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z =
      Real.exp (-‖z‖ ^ 2 / 4) • gaussianConnectionForm z := by
  ext v
  rw [modelConnection_apply, fderiv_ofReal_gaussian_apply, smul_apply,
    gaussianConnectionForm_apply, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- **The model `∂` of the Gaussian**: at `z`, the model `∂` of `G = exp (-‖·‖ ^ 2 / 4)` is
`G z` times the connection form `gaussianConnectionForm z`, which is complex linear for `J₀`. -/
theorem modelDel_gaussian (z : StdSpace ι) :
    modelDel (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z =
      (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) • gaussianConnectionForm z := by
  rw [modelDel_def, modelDelWith_def, modelConnection_gaussian, map_smul,
    complexLinearPartContinuousLinearMap_gaussianConnectionForm, ← Complex.coe_smul]

/-- **A complex-linear map times the Gaussian is model-holomorphic.** For `ℓ` complex linear for
`J₀` and multiplication by `i`, the model `∂̄` of `z ↦ ℓ z * exp (-‖z‖ ^ 2 / 4)` vanishes at
every point. -/
theorem modelDbar_mul_gaussian_eq_zero_of_isComplexLinear {ℓ : StdSpace ι →L[ℝ] ℂ}
    (hℓ : IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap (ℓ : StdSpace ι →ₗ[ℝ] ℂ))
    (z : StdSpace ι) :
    modelDbar (fun y ↦ ℓ y * (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z = 0 := by
  have hG : DifferentiableAt ℝ (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z :=
    differentiableAt_ofReal_gaussian z
  rw [modelDbar_mul ℓ.differentiableAt hG, modelDbar_gaussian,
    flatDbar_eq_zero_of_isComplexLinear hℓ]
  ext v
  simp

/-- **The model `∂̄` of the Gaussian for a field of structures.** For a field `J` of real-linear
endomorphisms of `StdSpace ι`, the model `∂̄` at `z` of `G = exp (-‖·‖ ^ 2 / 4)` for `J` has norm
at most `‖z‖ / 4 * ‖J z - J₀‖`: it vanishes for the standard structure `J₀`
(`SymplecticGeometry.modelDbar_gaussian`), and changing the structure adds
`(i / 2) • (G z • gaussianConnectionForm z) ∘ (J z - J₀)`. -/
theorem norm_modelDbarWith_gaussian_le (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (z : StdSpace ι) :
    ‖modelDbarWith J (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z‖ ≤
      ‖z‖ / 4 * ‖J z - stdComplexStructureCLM ι‖ := by
  rw [modelDbarWith_eq_add J (fun _ ↦ stdComplexStructureCLM ι), ← modelDbar_def,
    modelDbar_gaussian, Pi.zero_apply, zero_add, modelConnection_gaussian]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hG := exp_neg_norm_sq_div_four_le_one z
  have hω := norm_gaussianConnectionForm_le z
  have : 0 ≤ ‖gaussianConnectionForm z‖ := norm_nonneg _
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  norm_num
  nlinarith [Real.exp_pos (-‖z‖ ^ 2 / 4)]

/-! ### The model `∂̄` of the cut-off Gaussians -/

/-- The flat `∂̄` of the scaled cut-off `z ↦ χ (‖z‖ / s)`, as a function of the point. -/
private noncomputable def cutoffDbar (s : ℝ) : StdSpace ι → StdSpace ι →L[ℝ] ℂ :=
  flatDbar fun y ↦ ((peakCutoff (‖y‖ / s) : ℝ) : ℂ)

private theorem contDiff_cutoffDbar {n : ℕ∞} {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ n (cutoffDbar (ι := ι) s) :=
  contDiff_flatDbar (Complex.ofRealCLM.contDiff.comp (contDiff_peakCutoff_norm_div hs))

/-- The jet norms of the flat `∂̄` of the scaled cut-offs are bounded by a constant `A ≥ 0`
uniformly in `s ≥ 1`. -/
private theorem exists_jetNormAt_cutoffDbar_le (r : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ s : ℝ, 1 ≤ s → ∀ z : StdSpace ι, jetNormAt ℝ r (cutoffDbar s) z ≤ A := by
  obtain ⟨A, hA0, hA⟩ := exists_jetNormAt_peakCutoff_norm_div_le (E := StdSpace ι) (r + 1)
  set P := complexAntilinearPartContinuousLinearMap
    (stdComplexStructureCLM ι)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
  refine ⟨‖P‖ * A, by positivity, fun s hs z ↦ ?_⟩
  have hχ : ContDiff ℝ (r + 1) fun y : StdSpace ι ↦ peakCutoff (‖y‖ / s) :=
    contDiff_peakCutoff_norm_div (by linarith)
  have hχC : ContDiff ℝ (r + 1) (Complex.ofRealCLM ∘ fun y : StdSpace ι ↦ peakCutoff (‖y‖ / s)) :=
    Complex.ofRealCLM.contDiff.comp hχ
  have h1 : jetNormAt ℝ r (cutoffDbar (ι := ι) s) z ≤
      ‖P‖ * jetNormAt ℝ r (fderiv ℝ (Complex.ofRealCLM ∘ fun y : StdSpace ι ↦
        peakCutoff (‖y‖ / s))) z := by
    rw [show cutoffDbar (ι := ι) s = P ∘ fderiv ℝ (Complex.ofRealCLM ∘ fun y : StdSpace ι ↦
      peakCutoff (‖y‖ / s)) from funext fun y ↦ flatDbar_eq _ y]
    exact jetNormAt_comp_left_le P (hχC.fderiv_right le_rfl).contDiffAt
  have h2 : jetNormAt ℝ r (fderiv ℝ (Complex.ofRealCLM ∘ fun y : StdSpace ι ↦
      peakCutoff (‖y‖ / s))) z ≤ A := by
    have h := jetNormAt_comp_left_le Complex.ofRealCLM hχ.contDiffAt (z := z)
    rw [Complex.ofRealCLM_norm, one_mul] at h
    exact (jetNormAt_fderiv_le r _ z).trans (h.trans (hA s (.inr hs) z))
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- The flat `∂̄` of the scaled cut-off has vanishing jets off the annulus `s ≤ ‖z‖ ≤ 2 s`. -/
private theorem jetNormAt_cutoffDbar_eq_zero (r : ℕ) {s : ℝ} (hs : 0 < s) {z : StdSpace ι}
    (hz : ‖z‖ < s ∨ 2 * s < ‖z‖) : jetNormAt ℝ r (cutoffDbar s) z = 0 := by
  -- On each of the two open sets, the cut-off is constant, so its derivative vanishes.
  have key : ∀ U : Set (StdSpace ι), IsOpen U → z ∈ U → (∃ c : ℝ, ∀ y ∈ U,
      peakCutoff (‖y‖ / s) = c) → jetNormAt ℝ r (cutoffDbar s) z = 0 := by
    rintro U hU hzU ⟨c, hc⟩
    have h : cutoffDbar (ι := ι) s =ᶠ[nhds z] fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds hzU] with y hy
      have hconst : (fun y : StdSpace ι ↦ ((peakCutoff (‖y‖ / s) : ℝ) : ℂ)) =ᶠ[nhds y]
          fun _ ↦ (c : ℂ) := by
        filter_upwards [hU.mem_nhds hy] with w hw
        rw [hc w hw]
      rw [cutoffDbar, flatDbar_congr_of_eventuallyEq hconst, flatDbar_const]
    rw [jetNormAt_congr_of_eventuallyEq r h, jetNormAt_const, norm_zero]
  rcases hz with hz | hz
  · refine key {y | ‖y‖ < s} (isOpen_lt continuous_norm continuous_const) hz ⟨1, fun y hy ↦ ?_⟩
    exact peakCutoff_of_le_one ((div_le_one hs).2 (le_of_lt hy))
  · refine key {y | 2 * s < ‖y‖} (isOpen_lt continuous_const continuous_norm) hz
      ⟨0, fun y hy ↦ ?_⟩
    exact peakCutoff_of_two_le ((le_div_iff₀ hs).2 (le_of_lt hy))

/-- The jets of the flat `∂̄` of the cut-off of `peakFunction k` are `O(k ^ (-1 / 2))`, at the
cost of a factor `(1 + ‖z‖) ^ 3`: they vanish off the annulus `k ^ (1 / 6) ≤ ‖z‖ ≤ 2 k ^ (1 / 6)`,
and on it `k ^ (1 / 2) ≤ ‖z‖ ^ 3`. -/
private theorem exists_jetNormAt_cutoffDbar_le_rpow (r : ℕ) :
    ∃ A, ∀ k : ℕ, 1 ≤ k → ∀ z : StdSpace ι,
      jetNormAt ℝ r (cutoffDbar ((k : ℝ) ^ (1 / 6 : ℝ))) z ≤
        A * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ 3 := by
  obtain ⟨A, hA0, hA⟩ := exists_jetNormAt_cutoffDbar_le (ι := ι) r
  refine ⟨A, fun k hk z ↦ ?_⟩
  set s := (k : ℝ) ^ (1 / 6 : ℝ)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs1 : 1 ≤ s := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  by_cases hz : ‖z‖ < s ∨ 2 * s < ‖z‖
  · rw [jetNormAt_cutoffDbar_eq_zero r (zero_lt_one.trans_le hs1) hz]
    positivity
  have hsz : s ≤ ‖z‖ := le_of_not_gt fun h ↦ hz (.inl h)
  have hs3 : (k : ℝ) ^ (1 / 2 : ℝ) = s ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    norm_num
  have h1 : 1 ≤ (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ 3 := by
    calc (1 : ℝ) = (k : ℝ) ^ (-1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hk0]
          norm_num
      _ ≤ (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ 3 := by
          rw [hs3]
          gcongr
          linarith
  calc jetNormAt ℝ r (cutoffDbar (ι := ι) s) z ≤ A * 1 := by
        rw [mul_one]
        exact hA s hs1 z
    _ ≤ A * ((k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ 3) := by gcongr
    _ = _ := by ring

/-- On the standard space, the model `∂̄` of the cut-off Gaussian is the Gaussian times the flat
`∂̄` of the cut-off. -/
private theorem modelDbar_peakFunction_eq (k : ℕ) :
    modelDbar (peakFunction (E := StdSpace ι) k) =
      fun z ↦ Real.exp (-‖z‖ ^ 2 / 4) • cutoffDbar ((k : ℝ) ^ (1 / 6 : ℝ)) z := by
  have hχ : ContDiff ℝ 1 fun y : StdSpace ι ↦
      ((peakCutoff (‖y‖ / (k : ℝ) ^ (1 / 6 : ℝ)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_peakCutoff_norm_div (by positivity))
  have hP : peakFunction (E := StdSpace ι) k = fun y ↦
      ((peakCutoff (‖y‖ / (k : ℝ) ^ (1 / 6 : ℝ)) : ℝ) : ℂ) * (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) := by
    ext y
    rw [peakFunction_def, Complex.ofReal_mul]
  ext z : 1
  rw [hP, modelDbar_mul (hχ.differentiable one_ne_zero z) (differentiableAt_ofReal_gaussian z),
    modelDbar_gaussian, cutoffDbar]
  ext v
  simp [Complex.real_smul]

/-- The model `∂̄` of the cut-off Gaussian is smooth. -/
theorem contDiff_modelDbar_peakFunction {n : ℕ∞} (k : ℕ) :
    ContDiff ℝ n (modelDbar (peakFunction (E := StdSpace ι) k)) :=
  contDiff_modelDbar (contDiff_peakFunction k)

/-- The model `∂̄` of `z_j` times the cut-off Gaussian is smooth. -/
theorem contDiff_modelDbar_peakFunction_mul {n : ℕ∞} (k : ℕ) (j : ι) :
    ContDiff ℝ n (modelDbar (peakFunction_mul k j)) :=
  contDiff_modelDbar (contDiff_peakFunction_mul k j)

/-- The **model `∂̄` bound** for the cut-off Gaussians: for every order `r` there are `C`, `N` and
`c > 0` such that `jetNormAt ℝ r (modelDbar (peakFunction k)) z` is at most
`C * k ^ (-1 / 2) * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)` for all `k ≥ 1` and all `z`. -/
theorem exists_jetNormAt_modelDbar_peakFunction_le (r : ℕ) :
    ∃ C N, ∃ c > 0, ∀ k : ℕ, 1 ≤ k → ∀ z : StdSpace ι,
      jetNormAt ℝ r (modelDbar (peakFunction k)) z ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2) := by
  obtain ⟨A, hA⟩ := exists_jetNormAt_cutoffDbar_le_rpow (ι := ι) r
  obtain ⟨B, hB0, hB⟩ := exists_jetNormAt_gaussian_le (E := StdSpace ι) r
  refine ⟨2 ^ r * B * A, 3, 1 / 8, by norm_num, fun k hk z ↦ ?_⟩
  rw [modelDbar_peakFunction_eq]
  refine (jetNormAt_fun_smul_le contDiff_gaussian.contDiffAt
    (contDiff_cutoffDbar (ι := ι) (n := r) (by positivity)).contDiffAt).trans ?_
  calc (2 : ℝ) ^ r * jetNormAt ℝ r (fun z : StdSpace ι ↦ Real.exp (-‖z‖ ^ 2 / 4)) z *
        jetNormAt ℝ r (cutoffDbar ((k : ℝ) ^ (1 / 6 : ℝ))) z
      ≤ 2 ^ r * (B * Real.exp (-‖z‖ ^ 2 / 8)) * (A * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB z) (by positivity)) (hA k hk z)
          (jetNormAt_nonneg _ _ _)
          (by positivity)
    _ = _ := by ring_nf

/-- **A coordinate factor in a Gaussian bound on the model `∂̄`.** If `g` is differentiable near
`z`, the model `∂̄` of `g` is `C^r` at `z`, and its `r`-jet norm at `z` is at most
`C * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)`, then the `r`-jet norm at `z` of the model `∂̄` of the
`i`-th complex coordinate `z_i` times `g` is at most
`2 ^ r * C * (1 + ‖z‖) ^ (N + 1) * exp (-c * ‖z‖ ^ 2)`. -/
theorem jetNormAt_modelDbar_coord_smul_le {r : ℕ} {g : StdSpace ι → ℂ} {z : StdSpace ι}
    (hg : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y) (hdg : ContDiffAt ℝ r (modelDbar g) z) (i : ι)
    {C c : ℝ} {N : ℕ}
    (h : jetNormAt ℝ r (modelDbar g) z ≤ C * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)) :
    jetNormAt ℝ r (modelDbar fun y ↦ complexToRealEuclideanCoord ι i y • g y) z ≤
      2 ^ r * C * (1 + ‖z‖) ^ (N + 1) * Real.exp (-c * ‖z‖ ^ 2) := by
  have hEq : modelDbar (fun y ↦ complexToRealEuclideanCoord ι i y • g y) =ᶠ[𝓝 z]
      fun y ↦ complexToRealEuclideanCoord ι i y • modelDbar g y := hg.mono fun y hy ↦ by
    simpa only [complexToRealEuclideanCoord_apply, smul_eq_mul] using modelDbar_coord_mul hy i
  rw [jetNormAt_congr_of_eventuallyEq r hEq]
  exact jetNormAt_coord_smul_le hdg i h

/-- The **model `∂̄` bound** for the coordinates times the cut-off Gaussians: for every order `r`
there are `C`, `N` and `c > 0` such that `jetNormAt ℝ r (modelDbar (peakFunction_mul k j)) z` is
at most `C * k ^ (-1 / 2) * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)` for all `k ≥ 1`, `j` and `z`. -/
theorem exists_jetNormAt_modelDbar_peakFunction_mul_le (r : ℕ) :
    ∃ C N, ∃ c > 0, ∀ k : ℕ, 1 ≤ k → ∀ (j : ι) (z : StdSpace ι),
      jetNormAt ℝ r (modelDbar (peakFunction_mul k j)) z ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2) := by
  obtain ⟨C, N, c, hc, h⟩ := exists_jetNormAt_modelDbar_peakFunction_le (ι := ι) r
  refine ⟨2 ^ r * C, N + 1, c, hc, fun k hk j z ↦ ?_⟩
  rw [peakFunction_mul_eq]
  exact (jetNormAt_modelDbar_coord_smul_le
    (.of_forall fun _ ↦
      ((contDiff_peakFunction (E := StdSpace ι) (n := 1) k).differentiable
        one_ne_zero).differentiableAt)
    (contDiff_modelDbar_peakFunction k).contDiffAt j (h k hk z)).trans_eq (by ring)

end SymplecticGeometry

end
