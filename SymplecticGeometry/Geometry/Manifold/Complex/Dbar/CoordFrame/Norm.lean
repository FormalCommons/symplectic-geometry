/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexFormMetric
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CoordFrameReading
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import SymplecticGeometry.Topology.Algebra.Module.Alternating.AlmostComplexType

/-!
# The Gram norm of a `(0,k)`-covector against its readings on coordinate vectors

Let `M` be a complex manifold modelled on `E` with a continuous Riemannian metric,
`φ = extChartAt 𝓘(ℝ, E) p` the extended chart at a point `p`, `b` a complex basis of `E` and
`K` a compact subset of the target of `φ`. This file bounds, uniformly for `z ∈ K`, the
Hermitian Gram norm of a complex covector of type `(0,k)` at `φ.symm z` by a constant times its
values on the images of vectors of `b` under the differential of `φ.symm`, which for `1`- and
`2`-forms are the readings `TauCeti.RoughForm.coordFrameReading` and
`TauCeti.RoughForm.coordFrameReading₂` (`DifferentialForm/CoordFrameReading.lean`).

The reverse bound holds for every form, on any manifold and for any finite family `b`; it is
`SymplecticGeometry.exists_norm_coordFrameReading_le_norm_toWithHermitianGram` in
`Geometry/Manifold/WeightedL2/ChartReading.lean`.

Here the type `(0,k)` is needed. The differential of `φ.symm` is complex linear (Tau
Ceti's `mfderivWithin_extChartAt_symm_smul`), so the pullback of the form to `E` has type `(0,k)`
on `E`, and is bounded by its values on families of vectors of `b`
(`ContinuousAlternatingMap.IsOfType.exists_norm_apply_le_sum_norm_apply_basis`). The Gram norm
is in turn bounded by a constant times the operator norm of that pullback, by
`WithHermitianGram.exists_norm_le_of_norm_apply_mfderivWithin_extChartAt_symm_le`.

These are the pointwise comparisons behind the local `L²` estimates of Hörmander, §5.2.

## Main results

* `SymplecticGeometry.exists_norm_toWithHermitianGram_le_norm_coordFrameReading`,
  `SymplecticGeometry.exists_norm_toWithHermitianGram_le_norm_coordFrameReading₂`: the Gram norm
  of a form of type `(0,1)` (resp. `(0,2)`) is bounded by a constant times its readings, on `K`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti WithHermitianGram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}
  [Fintype ι] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (b : Module.Basis ι ℂ E) (p : M)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The Gram norm of a `(0,k)`-covector against its values on coordinate vectors.** Let `φ` be
the chart at `p` and `K` a compact subset of its target. There is a constant `C` such that, for
every `z ∈ K` and every complex `k`-form `α` at `φ.symm z` of type `(0,k)` for the complex
structure of `M`, the Hermitian Gram norm of `α` is at most `C` times the sum, over all families
`f` of indices, of `‖α (dφ⁻¹ (b (f 1)), …, dφ⁻¹ (b (f k)))‖`. -/
theorem exists_norm_toWithHermitianGram_le_sum_norm_apply_mfderivWithin (k : ℕ) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      ∀ α : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z) [⋀^Fin k]→L[ℝ] ℂ,
      α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
        ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 k →
      ‖toWithHermitianGram 𝓘(ℝ, E) M k ((extChartAt 𝓘(ℝ, E) p).symm z) α‖ ≤
        C * ∑ f : Fin k → ι, ‖α (fun a ↦
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (b (f a)))‖ := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_of_norm_apply_mfderivWithin_extChartAt_symm_le (k := k)
    (M := M) p hK hKt
  obtain ⟨C₂, hC₂, hb⟩ :=
    ContinuousAlternatingMap.IsOfType.exists_norm_apply_le_sum_norm_apply_basis (F := ℂ) (k := k) b
  refine ⟨C₁ * C₂, by positivity, fun z hz α hα ↦ ?_⟩
  set d : E →L[ℝ] E :=
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
  -- The pullback of `α` to `E` by the complex linear map `d` has type `(0,k)` on `E`.
  let β : E [⋀^Fin k]→L[ℝ] ℂ := α.compContinuousLinearMap d
  have hβ : β.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) 0 k :=
    hα.compContinuousLinearMap fun w ↦ by
      exact (SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply (E := E)
        (M := M) _ (d w)).trans (mfderivWithin_extChartAt_symm_smul ℝ (hKt hz) Complex.I w).symm
  have h := hC₁ z hz (toWithHermitianGram 𝓘(ℝ, E) M k _ α) (C₂ * ∑ f : Fin k → ι,
    ‖β (fun a ↦ b (f a))‖) (by positivity) fun v ↦ by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hb β hβ v
  calc _ ≤ (C₁ : ℝ) * (C₂ * ∑ f : Fin k → ι, ‖β (fun a ↦ b (f a))‖) := h
    _ = _ := by
      rw [mul_assoc]
      -- `β` is `α` composed with `d`, but `α` acts on `TangentSpace`, a synonym of `E`, so
      -- `compContinuousLinearMap_apply` does not match and the step is definitional.
      rfl

/-- **The Gram norm of a `(0,1)`-form against its readings.** Let `φ` be the chart at `p` and `K` a
compact subset of its target. There is a constant `C` such that, for every `z ∈ K` and every rough
`1`-form `f` whose value at `φ.symm z` has type `(0,1)` for the complex structure of `M`, the
Hermitian Gram norm of `f` at `φ.symm z` is at most `C` times the norm of its readings
`RoughForm.coordFrameReading b p f z`. -/
theorem exists_norm_toWithHermitianGram_le_norm_coordFrameReading {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ f : RoughForm 𝓘(ℝ, E) M ℂ 1,
      (f ((extChartAt 𝓘(ℝ, E) p).symm z)).IsOfType
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
          ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 1 →
      ‖toWithHermitianGram 𝓘(ℝ, E) M 1 ((extChartAt 𝓘(ℝ, E) p).symm z)
          (f ((extChartAt 𝓘(ℝ, E) p).symm z))‖ ≤
        C * ‖RoughForm.coordFrameReading b p f z‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_toWithHermitianGram_le_sum_norm_apply_mfderivWithin b p 1 hK hKt
  refine ⟨C * Fintype.card (Fin 1 → ι), fun z hz f hf ↦ (hC z hz _ hf).trans ?_⟩
  rw [mul_assoc]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ ‖RoughForm.coordFrameReading b p f z‖
    fun g _ ↦ ?_).trans (by simp)
  refine le_of_eq_of_le ?_ (norm_le_pi_norm (RoughForm.coordFrameReading b p f z) (g 0))
  rw [RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin]
  congr 2
  ext a
  fin_cases a
  rfl

/-- **The Gram norm of a `(0,2)`-form against its readings.** Let `φ` be the chart at `p` and `K` a
compact subset of its target. There is a constant `C` such that, for every `z ∈ K` and every rough
`2`-form `h` whose value at `φ.symm z` has type `(0,2)` for the complex structure of `M`, the
Hermitian Gram norm of `h` at `φ.symm z` is at most `C` times the norm of its readings
`RoughForm.coordFrameReading₂ b p h z`. -/
theorem exists_norm_toWithHermitianGram_le_norm_coordFrameReading₂ {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ h : RoughForm 𝓘(ℝ, E) M ℂ 2,
      (h ((extChartAt 𝓘(ℝ, E) p).symm z)).IsOfType
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
          ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 2 →
      ‖toWithHermitianGram 𝓘(ℝ, E) M 2 ((extChartAt 𝓘(ℝ, E) p).symm z)
          (h ((extChartAt 𝓘(ℝ, E) p).symm z))‖ ≤
        C * ‖RoughForm.coordFrameReading₂ b p h z‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_toWithHermitianGram_le_sum_norm_apply_mfderivWithin b p 2 hK hKt
  refine ⟨C * Fintype.card (Fin 2 → ι), fun z hz h hh ↦ (hC z hz _ hh).trans ?_⟩
  rw [mul_assoc]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ ‖RoughForm.coordFrameReading₂ b p h z‖
    fun g _ ↦ ?_).trans (by simp)
  refine le_of_eq_of_le ?_ ((norm_le_pi_norm (RoughForm.coordFrameReading₂ b p h z (g 0))
    (g 1)).trans (norm_le_pi_norm (RoughForm.coordFrameReading₂ b p h z) (g 0)))
  rw [RoughForm.coordFrameReading₂_apply_eq_apply_mfderivWithin]
  congr 2
  ext a
  fin_cases a <;> rfl

end SymplecticGeometry

end
