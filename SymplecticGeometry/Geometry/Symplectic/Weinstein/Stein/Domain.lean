/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Completion
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Global
import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.FiniteType
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph

/-!
# A Weinstein domain in a Stein manifold

Let `(W, σ, Y, f)` be a compact Weinstein domain with top level `c`, modelled on the half-space
`𝓡∂ (n + 1)`, and `E` a finite-dimensional complex vector space of real dimension `n + 1`. This file
puts `W` inside a complex manifold `N` modelled on `E`, carrying a Stein function `φ`, so that the
form `ω_φ = d(-dφ ∘ i)` of `φ` restricts to `σ` on `W`, the embedding sends `Y` to the Liouville
field of `φ` near the boundary of `W`, and every critical point of `φ` is the image of an interior
point of `W`. This is the first half of Giroux's Corollary 18 [Giroux2017]; that `∂W` is moreover a
level of the Stein function needs more, and is not claimed here.

## Main results

* `SymplecticGeometry.IsWeinsteinDomain.exists_isSteinFunction_mpullback_eq`: the embedding of a
  compact Weinstein domain in a Stein manifold of finite type, with its form.

## Implementation notes

The completion `Ŵ` of `W` carries a Weinstein structure `(ω̂, Ŷ, F)`
(`SymplecticGeometry.IsWeinsteinDomain.exists_isWeinsteinStructure_completion`), with `F = c` on
`∂W` and `F ≥ c` on the end. `Ŵ` is modelled on `EuclideanSpace ℝ (Fin (n + 1))`; a real linear
equivalence of that space with `E` re-models it on `E` (`SymplecticGeometry.Remodel`), and the
Weinstein structure moves there along `(remodelDiffeomorph Φ Ŵ).symm`
(`SymplecticGeometry.IsWeinsteinStructure.pullback`). All critical points of `F` lie below `c`, so
`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_top_of_criticalPoints_subset`
gives a Stein structure on all of the re-modelled completion with the same form, whose field is
`Ŷ` above a level `c₁ < c`, and whose critical points lie below `c₁`. Its function is a Stein
function on the complex manifold `N` of the integrable structure
(`SymplecticGeometry.IsSteinStructureOn.exists_isSteinFunction_of_top`), and `W` maps to `N` by
the inclusion in `Ŵ` followed by the two diffeomorphisms. The form restricts to `σ` by
`SymplecticGeometry.IsStrongFilling.mpullback_toCompletion_completionForm`, the field is `Y` where
`F > c₁` by `SymplecticGeometry.IsStrongFilling.mfderiv_toCompletion_apply`, and a point below
the level `c` of `Ŵ` is the image of an interior point of `W`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Corollary 18
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Function Module TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

universe u

variable {n : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W]
  {σW : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}
  {f : W → ℝ} {c : ℝ}

namespace IsWeinsteinDomain

/-- **A Weinstein domain in a Stein manifold, with its form.** Let `(W, σW, Y, f)` be a compact
Weinstein domain with top level `c`, modelled on `𝓡∂ (n + 1)`, and `E` a finite-dimensional complex
normed space of real dimension `n + 1`. Then there are a complex manifold `N` modelled on `E`, a
smooth injective map `ι : W → N` and a Stein function `φ` on `N` such that, with
`ω_φ = d(-dφ ∘ i)` the form of `φ` and `X_φ` its Liouville field, `(ω_φ, X_φ, φ)` is a Weinstein
structure, `ι` pulls `ω_φ` back to `σW`, the differential of `ι` sends `Y` to `X_φ` near the
boundary of `W`, and every critical point of `φ` is the image under `ι` of an interior point
of `W`. -/
theorem exists_isSteinFunction_mpullback_eq
    (hW : IsWeinsteinDomain σW Y f c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hE : finrank ℝ E = n + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold 𝓘(ℂ, E) ∞ N) (ι : W → N)
      (hι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ ι) (φ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯),
      Injective ι ∧ IsSteinFunction E φ ∧
      IsWeinsteinStructure
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))
        (dCLiouvilleField φ) φ ∧
      SmoothForm.mpullback ι hι
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) = σW ∧
      (∀ᶠ p in 𝓝ˢ ((𝓡∂ (n + 1)).boundary W),
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) ι p (Y p) = dCLiouvilleField φ (ι p)) ∧
      criticalPoints 𝓘(ℝ, E) φ ⊆ ι '' (𝓡∂ (n + 1)).interior W := by
  set h := hW.isStrongFilling
  obtain ⟨ε, hε, δ, hδ0, hδ, F, hF, hFf, hFend, hFpos⟩ := hW.exists_isWeinsteinStructure_completion
  -- `F` is `c` on the boundary of `W` and at least `c` on the end.
  have hFc (s : ℝ) (hs : 0 ≤ s) (x : (𝓡∂ (n + 1)).boundary W) :
      c ≤ F (h.completionEnd (s, x)) := by
    rw [hFend s hs x, le_add_iff_nonneg_right]
    exact mul_nonneg hε.le (sub_nonneg.2 (Real.one_le_exp hs))
  -- A point of `Ŵ` where `F < c` is the image of an interior point of `W`.
  have hlt {z : h.Completion} (hz : F z < c) :
      ∃ p ∈ (𝓡∂ (n + 1)).interior W, h.toCompletion p = z := by
    rcases (h.range_toCompletion_union ▸ mem_univ z :
        z ∈ range h.toCompletion ∪ h.completionEnd '' (Ioi 0 ×ˢ univ)) with
      ⟨p, rfl⟩ | ⟨q, hq, rfl⟩
    · refine ⟨p, ?_, rfl⟩
      rw [← (𝓡∂ (n + 1)).compl_boundary]
      intro hb
      have := hFc 0 le_rfl ⟨p, hb⟩
      rw [h.completionEnd_zero] at this
      exact this.not_gt hz
    · exact absurd (hFc q.1 (le_of_lt hq.1) q.2) hz.not_ge
  -- The critical points of `F` lie below `c`.
  have hcritF : criticalPoints (𝓡 (n + 1)) F ⊆ F ⁻¹' Iio c := by
    intro z hz
    by_cases hzE : z ∈ h.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ)
    · have := hFpos z hzE
      rw [mem_criticalPoints.1 hz] at this
      exact absurd this (lt_irrefl _)
    obtain ⟨p, hp, rfl⟩ := h.exists_mem_interior_toCompletion_eq (by positivity) hzE
    have hpc : p ∉ h.collarFlow '' (Ioc (-δ) 0 ×ˢ univ) := by
      rintro ⟨q, ⟨hq, -⟩, rfl⟩
      refine hzE ⟨q, ⟨by simp only [mem_Ioi]; linarith [hq.1], trivial⟩, ?_⟩
      exact h.completionEnd_eq_toCompletion ⟨by linarith [hq.1], hq.2⟩ q.2
    rw [mem_preimage, hFf p hpc]
    exact hW.lt_of_mem_interior p hp
  -- Re-model the completion on `E`.
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] E :=
    (LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, hE])).toContinuousLinearEquiv
  let Ψ := (remodelDiffeomorph L.toDiffeomorph h.Completion).symm
  have hR := hF.pullback Ψ
  have hcrit : criticalPoints 𝓘(ℝ, E) (F ∘ Ψ) ⊆ (F ∘ Ψ) ⁻¹' Iio c := by
    rw [Ψ.isLocalDiffeomorph.criticalPoints_comp (by simp)]
    exact fun z hz ↦ hcritF hz
  obtain ⟨J, X', φ, c₁, hS, hWX, hc₁, hX', hφcrit, -⟩ :=
    hR.exists_isSteinStructureOn_top_of_criticalPoints_subset hcrit
  obtain ⟨N, _, _, _, e, φN, hφN, hSt, hω, hXN, hWN⟩ := hS.exists_isSteinFunction_of_top hWX
  have hι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ (e.symm ∘ Ψ.symm ∘ h.toCompletion) :=
    e.symm.contMDiff.comp (Ψ.symm.contMDiff.comp h.contMDiff_toCompletion)
  refine ⟨N, _, _, ‹_›, e.symm ∘ Ψ.symm ∘ h.toCompletion, hι, φN,
    e.symm.injective.comp (Ψ.symm.injective.comp h.injective_toCompletion), hSt, hWN, ?_, ?_, ?_⟩
  · -- The form.
    rw [← hω, ← SmoothForm.mpullback_mpullback _ _
        (Ψ.symm.contMDiff.comp h.contMDiff_toCompletion) e.symm.contMDiff,
      SmoothForm.mpullback_symm_mpullback, ← SmoothForm.mpullback_mpullback _ _
        h.contMDiff_toCompletion Ψ.symm.contMDiff, SmoothForm.mpullback_symm_mpullback,
      h.mpullback_toCompletion_completionForm]
  · -- The field, where `F > c₁`, which holds near the boundary, where `F = c`.
    have hU : IsOpen {p : W | c₁ < F (h.toCompletion p)} :=
      isOpen_lt continuous_const
        (hF.isProperMap.continuous.comp h.contMDiff_toCompletion.continuous)
    refine Filter.eventually_of_mem (hU.mem_nhdsSet.2 fun x hx ↦ ?_) fun p hp ↦ ?_
    · have hx' := hFend 0 le_rfl ⟨x, hx⟩
      rw [h.completionEnd_zero, Real.exp_zero, sub_self, mul_zero, add_zero] at hx'
      rw [mem_ofPred_eq, hx']
      exact hc₁
    -- The inclusion of `W` in the re-modelled completion sends `Y` to the pulled-back field.
    have hA : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Ψ.symm ∘ h.toCompletion) p (Y p) =
        VectorField.mpullback 𝓘(ℝ, E) (𝓡 (n + 1)) Ψ h.completionField
          (Ψ.symm (h.toCompletion p)) := by
      rw [eq_comm, VectorField.mpullback_apply_eq_iff (Ψ.isInvertible_mfderiv (by simp)),
        mfderiv_comp_apply p (Ψ.symm.mdifferentiable (by simp) _)
          (h.contMDiff_toCompletion.mdifferentiable (by simp) p),
        h.mfderiv_toCompletion_apply, Ψ.apply_symm_apply]
      exact Ψ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) _ _
    have hc : c₁ ≤ (F ∘ Ψ) (Ψ.symm (h.toCompletion p)) := by
      rw [comp_apply, Ψ.apply_symm_apply]
      exact hp.le
    rw [← hXN, eq_comm, VectorField.mpullback_apply_eq_iff (e.isInvertible_mfderiv (by simp)),
      mfderiv_comp_apply p (e.symm.mdifferentiable (by simp) _)
        ((Ψ.symm.contMDiff.comp h.contMDiff_toCompletion).mdifferentiable (by simp) p),
      hA, comp_apply, comp_apply, e.apply_symm_apply, hX' _ hc]
    exact e.symm.mfderiv_symm_apply_mfderiv_apply (by simp) _ _
  · -- The critical points.
    intro y hy
    rw [hφN, e.isLocalDiffeomorph.criticalPoints_comp (by simp)] at hy
    have hy' := hφcrit hy
    obtain ⟨p, hp, hpz⟩ := hlt (z := Ψ (e y)) (lt_trans hy' hc₁)
    refine ⟨p, hp, ?_⟩
    simp only [comp_apply, hpz, Diffeomorph.symm_apply_apply]
end IsWeinsteinDomain

end SymplecticGeometry

end
