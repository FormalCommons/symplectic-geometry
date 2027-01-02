/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Basic
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import SymplecticGeometry.Analysis.Calculus.Morse.RealPart

/-!
# Generic complex-linear perturbations of the real part of a holomorphic function

Let `G : E → ℂ` be holomorphic on an open subset `V` of a finite-dimensional complex normed
space `E`. This file shows that adding a generic complex-linear functional `ℓ : E →L[ℂ] ℂ` to
`G` makes every critical point of `Re (G + ℓ)` in `V` nondegenerate, where generic means: for
almost every `ℓ` with respect to an additive Haar measure on `E →L[ℂ] ℂ`.

The critical points of `G + ℓ` are the points `z` with `ℓ = -G'(z)`, so the bad `ℓ` are the
values of the map `z ↦ -G'(z)` at the points where its real derivative, the complex Hessian of
`G` with scalars restricted to `ℝ`, is not surjective. Since `E` and `E →L[ℂ] ℂ` have the same
real dimension, Tau Ceti's Sard lemma in equal dimensions,
`TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin`, shows that these values form a
null set. The passage from the complex Hessian to nondegeneracy of the real part is
`ContDiffAt.isNondegenerateCriticalPoint_re_iff`. The same use of Sard's theorem shows, in
[Milnor1963], Section 6, that for almost every point `p` of a Euclidean space the squared
distance from `p` has only nondegenerate critical points on a submanifold.

## Main results

* `DifferentiableOn.ae_injective_fderiv_fderiv_of_fderiv_add_eq_zero`: for almost every `ℓ`,
  the complex Hessian of `G` is injective at every critical point of `G + ℓ` in `V`.
* `DifferentiableOn.ae_isNondegenerateCriticalPoint_re_add`: for almost every `ℓ`, every
  critical point of `Re (G + ℓ)` in `V` is nondegenerate.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
-/

public section

open MeasureTheory Module TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace (E →L[ℂ] ℂ)] [BorelSpace (E →L[ℂ] ℂ)] (μ : Measure (E →L[ℂ] ℂ))
  [μ.IsAddHaarMeasure]
  {G : E → ℂ} {V : Set E}

/-- **Sard step for holomorphic functions.** Let `G` be holomorphic on an open subset `V` of a
finite-dimensional complex normed space `E`, and let `μ` be an additive Haar measure on
`E →L[ℂ] ℂ`. For `μ`-almost every complex-linear functional `ℓ`, the complex Hessian
`fderiv ℂ (fderiv ℂ G) z` is injective at every point `z ∈ V` where `G + ℓ` has vanishing
complex derivative. -/
theorem DifferentiableOn.ae_injective_fderiv_fderiv_of_fderiv_add_eq_zero
    (hG : DifferentiableOn ℂ G V) (hV : IsOpen V) :
    ∀ᵐ ℓ ∂μ, ∀ z ∈ V, fderiv ℂ G z + ℓ = 0 → Function.Injective (fderiv ℂ (fderiv ℂ G) z) := by
  borelize E
  have hG' := (hG.analyticOnNhd_of_finiteDimensional hV).fderiv
  have hdim : finrank ℝ E = finrank ℝ (E →L[ℂ] ℂ) := by
    rw [finrank_real_of_complex, finrank_real_of_complex, ContinuousLinearMap.dual_finrank_eq]
  -- The points of `V` where the real derivative of `z ↦ -G'(z)` is not surjective.
  set S := {z ∈ V | ¬ Function.Surjective ((fderiv ℂ (fderiv ℂ G) z).restrictScalars ℝ)}
  have hnull : μ ((fun z ↦ -fderiv ℂ G z) '' S) = 0 := by
    refine addHaar_image_eq_zero_of_not_surjective_fderivWithin μ hdim
      (f' := fun z ↦ -(fderiv ℂ (fderiv ℂ G) z).restrictScalars ℝ) (fun z hz ↦ ?_)
      (fun z hz hsurj ↦ hz.2 fun w ↦ ?_)
    · exact ((hG' z hz.1).differentiableAt.hasFDerivAt.restrictScalars ℝ).neg.hasFDerivWithinAt
    · obtain ⟨v, hv⟩ := hsurj (-w)
      exact ⟨v, by simpa using hv⟩
  refine measure_mono_null (fun ℓ hℓ ↦ ?_) hnull
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hℓ
  obtain ⟨z, hz, hcrit, hinj⟩ := hℓ
  refine ⟨z, ⟨hz, fun hsurj ↦ hinj ?_⟩, neg_eq_of_add_eq_zero_right hcrit⟩
  -- Restricting scalars does not change the underlying function.
  rw [ContinuousLinearMap.coe_restrictScalars'] at hsurj
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ContinuousLinearMap.dual_finrank_eq.symm
    (f := (fderiv ℂ (fderiv ℂ G) z : E →ₗ[ℂ] E →L[ℂ] ℂ))).2 hsurj

/-- **Generic nondegeneracy of the real part.** Let `G` be holomorphic on an open subset `V` of a
finite-dimensional complex normed space `E`, and let `μ` be an additive Haar measure on
`E →L[ℂ] ℂ`. For `μ`-almost every complex-linear functional `ℓ`, every critical point in `V` of
the real function `w ↦ Re (G w + ℓ w)` is nondegenerate. -/
theorem DifferentiableOn.ae_isNondegenerateCriticalPoint_re_add
    (hG : DifferentiableOn ℂ G V) (hV : IsOpen V) :
    ∀ᵐ ℓ ∂μ, ∀ z ∈ V, fderiv ℝ (fun w ↦ (G w + ℓ w).re) z = 0 →
      IsNondegenerateCriticalPoint (fun w ↦ (G w + ℓ w).re) z := by
  filter_upwards [hG.ae_injective_fderiv_fderiv_of_fderiv_add_eq_zero μ hV] with ℓ hℓ z hz hcrit
  have hGa := hG.analyticOnNhd_of_finiteDimensional hV
  have hg : ContDiffAt ℂ 2 (fun w ↦ G w + ℓ w) z :=
    ((hGa z hz).add (ℓ.analyticAt z)).contDiffAt
  -- Near `z`, the complex derivative of `G + ℓ` is that of `G` plus the constant `ℓ`.
  have hd : ∀ w ∈ V, fderiv ℂ (fun w ↦ G w + ℓ w) w = fderiv ℂ G w + ℓ := fun w hw ↦
    ((hGa w hw).differentiableAt.hasFDerivAt.add ℓ.hasFDerivAt).fderiv
  have hcrit' : fderiv ℂ (fun w ↦ G w + ℓ w) z = 0 := by
    -- The real derivative of `Re ∘ (G + ℓ)` is the real part of its complex derivative, and
    -- taking the real part of a complex-linear functional is injective.
    refine (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := E)).symm.injective ?_
    have h := (Complex.reCLM.hasFDerivAt.comp z
      ((hg.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ)).fderiv
    simp only [Function.comp_def, Complex.reCLM_apply] at h
    rw [map_zero, ← hcrit, h]
    ext v
    simp [StrongDual.extendRCLikeL_symm_apply]
  rw [hg.isNondegenerateCriticalPoint_re_iff hcrit']
  have hH : fderiv ℂ (fderiv ℂ fun w ↦ G w + ℓ w) z = fderiv ℂ (fderiv ℂ G) z := by
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hV.mem_nhds hz) hd),
      fderiv_add_const]
  rw [hH]
  exact hℓ z hz (by rwa [← hd z hz])
