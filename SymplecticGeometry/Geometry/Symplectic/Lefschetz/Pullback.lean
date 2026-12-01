/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import SymplecticGeometry.LinearAlgebra.BilinearForm.Nondegenerate
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Pulling Lefschetz charts and Lefschetz fibrations back along a diffeomorphism

Let `φ : X → Y` be a smooth diffeomorphism of finite-dimensional real manifolds. A Lefschetz chart
`ψ` of `π : Y → ℂℙ¹` at `φ x`, for an almost complex structure `J`, gives the Lefschetz chart
`φ` followed by `ψ` of `π ∘ φ` at `x`, for Tau Ceti's pulled-back structure
`SmoothAlmostComplexStructure.pullback φ J`, with the same affine chart of `ℂℙ¹`
(`SymplecticGeometry.IsLefschetzChart.pullback`).

So a Lefschetz fibration `π` for a two-form `σ` and `J` gives the Lefschetz fibration `π ∘ φ`
for the pulled-back form `SmoothForm.mpullback φ _ σ` and `J.pullback φ`
(`SymplecticGeometry.IsLefschetzFibration.pullback`). The critical set of `π ∘ φ` is the preimage
of that of `π` (`IsLocalDiffeomorph.criticalSet_comp`), tameness is Tau Ceti's
`TauCeti.SmoothTwoForm.Tames.pullback`, and on kernels of derivatives the derivative of `φ`
carries the bilinear form of the pulled-back form to that of `σ`
(`LinearMap.BilinForm.nondegenerate_restrict_comap_iff`). Pulling back again along `φ⁻¹`
(Tau Ceti's `TauCeti.SmoothForm.mpullback_symm_mpullback` and the library's
`TauCeti.SmoothAlmostComplexStructure.pullback_symm_pullback`) gives the converse
(`SymplecticGeometry.isLefschetzFibration_pullback_iff`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Definition 7.4.10.
-/

public section

open TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {J : SmoothAlmostComplexStructure I' Y} {π : Y → ℙ ℂ (Fin 2 → ℂ)}

namespace IsLefschetzChart

/-- **Pulling a Lefschetz chart back along a diffeomorphism.** If `ψ` is a Lefschetz chart of
`π` at `φ x` for `J`, then `φ` followed by `ψ` is a Lefschetz chart of `π ∘ φ` at `x` for the
pulled-back structure `J.pullback φ`, with the same affine chart. -/
theorem pullback {x : X} {ψ : PartialDiffeomorph I' 𝓘(ℝ, Fin 2 → ℂ) Y (Fin 2 → ℂ) ∞} {i : Fin 2}
    (φ : X ≃ₘ⟮I, I'⟯ Y) (h : IsLefschetzChart J π (φ x) ψ i) :
    IsLefschetzChart (J.pullback φ) (π ∘ φ) x (φ.toPartialDiffeomorph.trans ψ) i := by
  have hsrc : (φ.toPartialDiffeomorph.trans ψ).source = φ ⁻¹' ψ.source := by
    simp
  have hcoe : ⇑(φ.toPartialDiffeomorph.trans ψ) = ψ ∘ φ := by
    rw [PartialDiffeomorph.coe_trans, Diffeomorph.coe_toPartialDiffeomorph]
  refine ⟨?_, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hsrc]
    exact h.mem_source
  · rw [hcoe, Function.comp_apply]
    exact h.apply_eq_zero
  · rw [hsrc] at hy
    exact h.source_subset hy
  · rw [hsrc] at hy
    rw [hcoe]
    exact (h.isPseudoholomorphicAt _ hy).comp
      (isPseudoholomorphic_iff.1 (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback φ J) y)
  · rw [hsrc] at hy
    rw [hcoe]
    exact h.affineChart_apply _ hy

end IsLefschetzChart

namespace IsLefschetzFibration

variable {σ : SmoothTwoForm I' Y}

/-- **Pulling a Lefschetz fibration back along a diffeomorphism.** If `π` is a Lefschetz fibration
on `Y` for `σ` and `J`, then `π ∘ φ` is one on `X` for the pulled-back form and almost complex
structure. -/
theorem pullback (h : IsLefschetzFibration σ J π) (φ : X ≃ₘ⟮I, I'⟯ Y) :
    IsLefschetzFibration (SmoothForm.mpullback φ φ.contMDiff σ) (J.pullback φ) (π ∘ φ) := by
  have hcrit : criticalSet I 𝓘(ℝ, Fin 1 → ℂ) (π ∘ φ) =
      φ ⁻¹' criticalSet I' 𝓘(ℝ, Fin 1 → ℂ) π :=
    φ.isLocalDiffeomorph.criticalSet_comp (by simp) π
  refine ⟨h.contMDiff.comp φ.contMDiff, h.tames.pullback φ, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [hcrit]
    exact fun x hx y hy hxy ↦ φ.injective (h.injOn_criticalPoints hx hy hxy)
  · rw [hcrit]
    intro p hp
    obtain ⟨ψ, i, hψ⟩ := h.exists_model (φ p) hp
    exact ⟨_, i, hψ.pullback φ⟩
  · have hx' := (φ.isRegularPoint_comp_iff (by simp)).1 hx
    have hφx := φ.mdifferentiable (by simp) x
    rw [mfderiv_comp x ((h.contMDiff (φ x)).mdifferentiableAt (by simp)) hφx,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.ker_comp]
    -- The derivative of `φ` at `x`, as a linear equivalence of tangent spaces.
    let e := (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    have he (v : TangentSpace I x) : e v = mfderiv I I' φ x v :=
      φ.mfderivToContinuousLinearEquiv_apply (by simp) x v
    rw [show (mfderiv I I' φ x : TangentSpace I x →ₗ[ℝ] TangentSpace I' (φ x)) = e.toLinearMap
      from LinearMap.ext fun v ↦ (he v).symm,
      LinearMap.BilinForm.nondegenerate_restrict_comap_iff e fun u v ↦ ?_]
    · exact h.isNondegenerate_ker (φ x) hx'
    · rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback,
        he, he]

end IsLefschetzFibration

/-- **Lefschetz fibrations along a diffeomorphism.** For a diffeomorphism `φ : X → Y`, the map
`π ∘ φ` is a Lefschetz fibration on `X` for the pulled-back form and almost complex structure if
and only if `π` is a Lefschetz fibration on `Y` for `σ` and `J`. -/
theorem isLefschetzFibration_pullback_iff {σ : SmoothTwoForm I' Y} (φ : X ≃ₘ⟮I, I'⟯ Y) :
    IsLefschetzFibration (SmoothForm.mpullback φ φ.contMDiff σ) (J.pullback φ) (π ∘ φ) ↔
      IsLefschetzFibration σ J π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback φ⟩
  have h' := h.pullback φ.symm
  rwa [SmoothForm.mpullback_symm_mpullback, SmoothAlmostComplexStructure.pullback_symm_pullback,
    Function.comp_assoc, show (φ : X → Y) ∘ φ.symm = id from funext φ.apply_symm_apply,
    Function.comp_id] at h'

end SymplecticGeometry

end
