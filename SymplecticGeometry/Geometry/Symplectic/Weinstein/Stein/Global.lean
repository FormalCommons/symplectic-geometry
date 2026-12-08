/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback

/-!
# A Stein structure on the whole manifold as a Stein function

Let `J` be an almost complex structure on a real manifold `M` modelled on a finite-dimensional
complex space `E`, and `(J, σ, X, f)` a Stein structure on all of `M`
(`SymplecticGeometry.IsSteinStructureOn J σ X f ⊤`). Then `J` is integrable, with complex manifold
`N = (J.restrictOpen ⊤).IntegrableModel _`, and the map `e : N → M` is a diffeomorphism
(`TauCeti.SmoothAlmostComplexStructure.IntegrableModel.valDiffeomorph`). Through `e`, the data
of the structure are those of the strictly plurisubharmonic function `φ = f ∘ e` on `N`: `e`
pulls `σ` back to `ω_φ = d(-dφ ∘ i)` and `X` back to the Liouville field of `φ`. If moreover `f`
is proper and bounded below, as the function of a Weinstein structure is, then `φ` is a Stein
function, and the pullback along `e` of a Weinstein structure `(σ, X, f)` is the Weinstein
structure `(ω_φ, X_φ, φ)` of `φ`. This is the passage from a Stein structure in the sense of
Cieliebak–Eliashberg, Definition 11.15, on a manifold with an almost complex structure, to a
Stein function on a complex manifold.

## Main declarations

* `SymplecticGeometry.IsSteinStructureOn.mpullback_valDiffeomorph` and
  `SymplecticGeometry.IsSteinStructureOn.vectorField_mpullback_valDiffeomorph`: `e` pulls `σ`
  back to `ω_φ`, and `X` back to the Liouville field of `φ`.
* `SymplecticGeometry.IsSteinStructureOn.isSteinFunction_compVal`: if `f` is proper and bounded
  below, then `φ` is a Stein function.
* `SymplecticGeometry.IsSteinStructureOn.exists_isSteinFunction_of_top`: a Stein structure on all
  of `M` whose data are a Weinstein structure is, through a diffeomorphism `e : N ≃ M` from a
  complex manifold, a Stein function `φ = f ∘ e` on `N` with its form, its Liouville field and
  its Weinstein structure.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TopologicalSpace TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsSteinStructureOn

open IntegrableModel

/-- The diffeomorphism `e : N ≃ M` of a Stein structure on all of `M` pulls its form back to the
form `ω_φ = d(-dφ ∘ i)` of `φ = f ∘ e` on the complex manifold `N`. -/
theorem mpullback_valDiffeomorph (h : IsSteinStructureOn J σ X f ⊤) :
    SmoothForm.mpullback (valDiffeomorph h.isIntegrable) (valDiffeomorph h.isIntegrable).contMDiff
        σ =
      mextDerivₗ 𝓘(ℝ, E) 1
        (covectorComplexStructure
          (ofComplexManifold E ((J.restrictOpen ⊤).IntegrableModel h.isIntegrable))
          (mextDerivₗ 𝓘(ℝ, E) 0
            (SmoothForm.ofFunction (compVal h.isIntegrable h.contMDiffOn)))) := by
  rw [SmoothForm.mpullback_congr _ (contMDiff_val h.isIntegrable)
    (coe_valDiffeomorph h.isIntegrable), h.mpullback_eq]

/-- The diffeomorphism `e : N ≃ M` of a Stein structure on all of `M` pulls its field back to the
Liouville field of `φ = f ∘ e` on the complex manifold `N`. -/
theorem vectorField_mpullback_valDiffeomorph (h : IsSteinStructureOn J σ X f ⊤) :
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (valDiffeomorph h.isIntegrable) X =
      dCLiouvilleField (compVal h.isIntegrable h.contMDiffOn) := by
  funext p
  rw [VectorField.mpullback_apply_eq_iff
    ((valDiffeomorph h.isIntegrable).isInvertible_mfderiv (by simp)), coe_valDiffeomorph]
  exact h.mfderiv_dCLiouvilleField p

/-- **The function of a Stein structure on all of `M` is a Stein function on its complex
manifold** when it is proper and bounded below: then `φ = f ∘ e`, for the diffeomorphism
`e : N ≃ M` from the complex manifold `N` of `J`, is a Stein function on `N`. -/
theorem isSteinFunction_compVal (h : IsSteinStructureOn J σ X f ⊤) (hp : IsProperMap f)
    (hb : BddBelow (Set.range f)) :
    IsSteinFunction E (compVal h.isIntegrable h.contMDiffOn) := by
  have hφ : ⇑(compVal h.isIntegrable h.contMDiffOn) = f ∘ valDiffeomorph h.isIntegrable := by
    rw [coe_compVal, coe_valDiffeomorph]
  refine ⟨(compVal h.isIntegrable h.contMDiffOn).contMDiff, ?_, ?_,
    h.isStrictlyPlurisubharmonic⟩
  · rw [hφ]
    exact hp.comp (valDiffeomorph h.isIntegrable).toHomeomorph.isProperMap
  · rw [hφ]
    exact hb.mono (Set.range_comp_subset_range _ _)

/-- **A Stein structure on the whole manifold is a Stein function.** Let `(J, σ, X, f)` be a Stein
structure on all of a real manifold `M` modelled on a finite-dimensional complex space `E`, and
let `(σ, X, f)` be a Weinstein structure. Then there are a complex manifold `N` modelled on `E`, a
diffeomorphism `e : N ≃ M` of real manifolds and a Stein function `φ = f ∘ e` on `N` such that
`e` pulls `σ` back to `ω_φ = d(-dφ ∘ i)` and `X` back to the Liouville field `X_φ` of `φ`, and
`(ω_φ, X_φ, φ)` is a Weinstein structure. -/
theorem exists_isSteinFunction_of_top
    (h : IsSteinStructureOn J σ X f ⊤) (hW : IsWeinsteinStructure σ X f) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold 𝓘(ℂ, E) ∞ N) (e : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
      (φ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯),
      ⇑φ = f ∘ e ∧ IsSteinFunction E φ ∧
      SmoothForm.mpullback e e.contMDiff σ =
        mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))) ∧
      VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e X = dCLiouvilleField φ ∧
      IsWeinsteinStructure
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))
        (dCLiouvilleField φ) φ := by
  have hφ : ⇑(compVal h.isIntegrable h.contMDiffOn) = f ∘ valDiffeomorph h.isIntegrable := by
    rw [coe_compVal, coe_valDiffeomorph]
  have hσ := h.mpullback_valDiffeomorph
  have hX := h.vectorField_mpullback_valDiffeomorph
  have hWN := hW.pullback (valDiffeomorph h.isIntegrable)
  rw [hσ, hX, ← hφ] at hWN
  exact ⟨_, _, _, inferInstance, valDiffeomorph h.isIntegrable,
    compVal h.isIntegrable h.contMDiffOn, hφ,
    h.isSteinFunction_compVal hW.isProperMap hW.bddBelow, hσ, hX, hWN⟩

end IsSteinStructureOn

end SymplecticGeometry

end
