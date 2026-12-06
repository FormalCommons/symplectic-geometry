/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import SymplecticGeometry.Analysis.Complex.Wirtinger.Pi.Weak

/-!
# Weyl's lemma for `∂̄` on a finite-dimensional complex space

This file shows that a locally integrable function on an open subset `U` of a finite-dimensional
complex normed space `E` whose `∂̄`, in the sense of distributions, vanishes in every direction
`v : E` agrees almost everywhere on `U` with a function complex differentiable on `U`.

## Main results

* `TauCeti.exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_apply_eq_zero`:
  Weyl's lemma for `∂̄` on an open subset of a finite-dimensional complex normed space, for any
  additive Haar measure.

## The argument

Reading `u` in the coordinates of a complex basis of `E`, a complex-linear equivalence
`e : E ≃L[ℂ] (Fin n → ℂ)`, reduces the statement to the coordinate case
`TauCeti.exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero`: the image of
the Haar measure is a Haar measure, and `∂̄(θ ∘ e)(v) = ∂̄θ(e v)`
(`TauCeti.conjWirtingerDeriv_comp_continuousLinearEquiv`).

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace TauCeti

/-- **Weyl's lemma for `∂̄` on a finite-dimensional complex space.** Let `U` be an open subset of a
finite-dimensional complex normed space `E` with an additive Haar measure `μ`, and `u` locally
integrable on `U` with `∫ u * ∂̄θ(v) = 0` for every vector `v` and every smooth complex-valued `θ`
with compact support in `U`. Then `u` agrees almost everywhere on `U` with a function complex
differentiable on `U`. -/
theorem exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_apply_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E}
    (hU : IsOpen U) {u : E → ℂ} (hu : LocallyIntegrableOn u U μ)
    (h : ∀ v (θ : E → ℂ), ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      ∫ z, u z * conjWirtingerDeriv θ z v ∂μ = 0) :
    ∃ H : E → ℂ, DifferentiableOn ℂ H U ∧ u =ᵐ[μ.restrict U] H := by
  -- Read `u` in the coordinates of a complex basis, where the coordinate case applies.
  set e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := (Module.finBasis ℂ E).equivFunL
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hpre : e ⁻¹' (e.symm ⁻¹' U) = U := by ext; simp
  obtain ⟨G, hG, hGu⟩ := exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero
    (μ := μ.map e) (U := e.symm ⁻¹' U) (u := u ∘ e.symm) (hU.preimage e.symm.continuous)
    (fun z hz ↦ by
      obtain ⟨s, hs, hus⟩ := hu (e.symm z) hz
      refine ⟨e.symm ⁻¹' s,
        e.symm.continuous.continuousWithinAt.tendsto_nhdsWithin (Set.mapsTo_preimage _ _) hs, ?_⟩
      rw [he.integrableOn_map_iff]
      convert hus using 1
      · ext; simp
      · ext; simp)
    (fun j θ hθ hθc hθU ↦ by
      have hθe : tsupport (θ ∘ e) ⊆ U := by
        rw [← e.coe_toHomeomorph, tsupport_comp_eq_preimage θ e.toHomeomorph]
        intro x hx
        simpa using hθU hx
      have := h (e.symm (Pi.single j 1)) (θ ∘ e) (hθ.comp (e.contDiff.restrict_scalars ℝ))
        (hθc.comp_homeomorph e.toHomeomorph) hθe
      rw [he.integral_map]
      simpa [conjWirtingerDeriv_comp_continuousLinearEquiv] using this)
  refine ⟨G ∘ e, hG.comp e.differentiableOn fun z hz ↦ by simpa using hz, ?_⟩
  rw [he.restrict_map, hpre, Filter.EventuallyEq, he.ae_map_iff] at hGu
  simpa [Filter.EventuallyEq] using hGu

end TauCeti

end
