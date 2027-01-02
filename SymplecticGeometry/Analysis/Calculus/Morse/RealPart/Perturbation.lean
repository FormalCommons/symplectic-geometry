/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Basic
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.Morse.Generic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import SymplecticGeometry.Analysis.Calculus.Morse.RealPart.Basic

/-!
# Generic complex-linear perturbations of the real part of a holomorphic function

Let `G : E → ℂ` be holomorphic on an open subset `V` of a finite-dimensional complex normed
space `E`. This file shows that adding a generic complex-linear functional `ℓ : E →L[ℂ] ℂ` to
`G` makes every critical point of `Re (G + ℓ)` in `V` nondegenerate, where generic means: for
almost every `ℓ` with respect to an additive Haar measure on `E →L[ℂ] ℂ`.

The result is deduced from Tau Ceti's `TauCeti.ae_hasNondegenerateCriticalPointsOn_sub`, the
real statement that `f - a` has only nondegenerate critical points on `V` for almost every real
functional `a`, applied to `f = Re ∘ G`. Taking real parts is a real-linear isomorphism from
`E →L[ℂ] ℂ` onto `E →L[ℝ] ℝ` (the inverse of Mathlib's `StrongDual.extendRCLikeL`), so it
carries a Haar measure to a measure under which the same holds. The statement about the complex
Hessian of `G` then follows from `ContDiffAt.isNondegenerateCriticalPoint_re_iff`, since adding
`ℓ` does not change the Hessian. This is the genericity argument of [GuilleminPollack1974],
Chapter 1, Section 7, and of [Milnor1963], Section 6, where Sard's theorem shows that almost
every linear perturbation of a function is Morse.

## Main results

* `DifferentiableOn.ae_hasNondegenerateCriticalPointsOn_re_add`: for almost every `ℓ`, every
  critical point of `Re (G + ℓ)` in `V` is nondegenerate.
* `DifferentiableOn.ae_injective_fderiv_fderiv_of_fderiv_add_eq_zero`: for almost every `ℓ`,
  the complex Hessian of `G` is injective at every critical point of `G + ℓ` in `V`.

## References

* [V. Guillemin, A. Pollack, *Differential Topology*][GuilleminPollack1974], Prentice-Hall, 1974.
* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
-/

public section

open MeasureTheory TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace (E →L[ℂ] ℂ)] [BorelSpace (E →L[ℂ] ℂ)] (μ : Measure (E →L[ℂ] ℂ))
  [μ.IsAddHaarMeasure]
  {G : E → ℂ} {V : Set E}

/-- **Generic nondegeneracy of the real part.** Let `G` be holomorphic on an open subset `V` of a
finite-dimensional complex normed space `E`, and let `μ` be an additive Haar measure on
`E →L[ℂ] ℂ`. For `μ`-almost every complex-linear functional `ℓ`, every critical point in `V` of
the real function `w ↦ Re (G w + ℓ w)` is nondegenerate. -/
theorem DifferentiableOn.ae_hasNondegenerateCriticalPointsOn_re_add
    (hG : DifferentiableOn ℂ G V) (hV : IsOpen V) :
    ∀ᵐ ℓ ∂μ, HasNondegenerateCriticalPointsOn (fun w ↦ (G w + ℓ w).re) V := by
  borelize (E →L[ℝ] ℝ)
  -- `Φ ℓ = -Re ∘ ℓ`, so that `Re (G + ℓ) = Re G - Φ ℓ`.
  let Φ : (E →L[ℂ] ℂ) ≃L[ℝ] (E →L[ℝ] ℝ) :=
    (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := E)).symm.trans (ContinuousLinearEquiv.neg ℝ)
  have hf : ContDiffOn ℝ 2 (fun w ↦ (G w).re) V := fun z hz ↦
    (Complex.reCLM.contDiff.contDiffAt.comp z
      (((hG.analyticOnNhd_of_finiteDimensional hV) z hz).contDiffAt.restrict_scalars ℝ)
      ).contDiffWithinAt
  have h := ae_hasNondegenerateCriticalPointsOn_sub (μ.map Φ) hV hf
  replace h := (Φ.toHomeomorph.measurableEmbedding.ae_map_iff (μ := μ)).1 h
  filter_upwards [h] with ℓ hℓ
  convert hℓ using 2 with w
  simp [Φ, StrongDual.extendRCLikeL_symm_apply, sub_eq_add_neg]

/-- **Sard step for holomorphic functions.** Let `G` be holomorphic on an open subset `V` of a
finite-dimensional complex normed space `E`, and let `μ` be an additive Haar measure on
`E →L[ℂ] ℂ`. For `μ`-almost every complex-linear functional `ℓ`, the complex Hessian
`fderiv ℂ (fderiv ℂ G) z` is injective at every point `z ∈ V` where `G + ℓ` has vanishing
complex derivative. -/
theorem DifferentiableOn.ae_injective_fderiv_fderiv_of_fderiv_add_eq_zero
    (hG : DifferentiableOn ℂ G V) (hV : IsOpen V) :
    ∀ᵐ ℓ ∂μ, ∀ z ∈ V, fderiv ℂ G z + ℓ = 0 → Function.Injective (fderiv ℂ (fderiv ℂ G) z) := by
  filter_upwards [hG.ae_hasNondegenerateCriticalPointsOn_re_add μ hV] with ℓ hℓ z hz hcrit
  have hGa := hG.analyticOnNhd_of_finiteDimensional hV
  have hg : ContDiffAt ℂ 2 (fun w ↦ G w + ℓ w) z := ((hGa z hz).add (ℓ.analyticAt z)).contDiffAt
  have hd : fderiv ℂ (fun w ↦ G w + ℓ w) z = 0 := by
    rw [fderiv_fun_add (hGa z hz).differentiableAt ℓ.differentiableAt, ℓ.fderiv, hcrit]
  have hnd := hasNondegenerateCriticalPointsOn_iff.1 hℓ hz
    ((hg.differentiableAt two_ne_zero).fderiv_re_eq_zero_iff.2 hd)
  rw [hg.isNondegenerateCriticalPoint_re_iff hd] at hnd
  -- Adding the linear map `ℓ` does not change the Hessian.
  have hH := fderiv_fderiv_sub_clm (Filter.eventually_of_mem (hV.mem_nhds hz)
    fun w hw ↦ (hGa w hw).differentiableAt) (-ℓ)
  rw [show (fun w ↦ G w - (-ℓ) w) = fun w ↦ G w + ℓ w by ext; simp] at hH
  rwa [hH] at hnd
