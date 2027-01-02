/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Deformations of Stein domains: the tameness condition

Let `J` be a smooth almost complex structure on a manifold `M` and `φ` a smooth real function.
Write `ω_φ = d(-dφ ∘ J)` for the real two-form
`mextDerivₗ I 1 (J.covectorComplexStructure (mextDerivₗ I 0 (SmoothForm.ofFunction φ)))`,
four times `J.potentialForm (SmoothForm.ofFunction φ)`. A Stein deformation asks at every time
that `ω_φ` tame `J`, in the sense of Tau Ceti's `TauCeti.SmoothTwoForm.Tames`. This file gives
the API of that condition.

## Main results

* `SymplecticGeometry.tames_mextDerivₗ_covectorComplexStructure_ofComplexManifold_iff`: on a
  complex manifold, with `J` its complex structure, `ω_φ` tames `J` exactly when `φ` is strictly
  plurisubharmonic at every point, since `ω_φ(v, J v)` is the metric
  `SymplecticGeometry.leviMetric φ x v v`, four times the real part of the Levi form.
* `SymplecticGeometry.tames_mextDerivₗ_covectorComplexStructure_comp`: along a diffeomorphism
  `h`, if `ω_φ` tames `J`, then the form of `φ ∘ h` for `J.pullback h` tames `J.pullback h`. It
  is the pull-back of `ω_φ` (`TauCeti.SmoothAlmostComplexStructure.mpullback_potentialForm`), so
  Tau Ceti's `TauCeti.SmoothTwoForm.Tames.pullback` applies.
* `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_ofFunction_add_smul`: `ω_φ` is
  `ℝ`-linear in `φ`.
* `SymplecticGeometry.convex_setOf_tames_mextDerivₗ_covectorComplexStructure`: at a fixed `J`, the
  smooth functions `φ` whose form `ω_φ` tames `J` form a convex set, by the linearity, Tau Ceti's
  `TauCeti.SmoothTwoForm.Tames.smul` and `TauCeti.SmoothTwoForm.Tames.add`.

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Geom. Topol. 21 (2017), Definition 1.8.
* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2.
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti TauCeti.SmoothAlmostComplexStructure

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On a complex manifold, with its complex structure `J`, the form `ω_φ = d(-dφ ∘ J)` of a smooth
real function `φ` tames `J` exactly when `φ` is strictly plurisubharmonic at every point. -/
theorem tames_mextDerivₗ_covectorComplexStructure_ofComplexManifold_iff
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    SmoothTwoForm.Tames (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) (ofComplexManifold E M) ↔
      ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x := by
  refine ⟨fun h x ↦ isManifoldStrictlyPlurisubharmonicAt_iff.2 fun v hv ↦ ?_,
    fun h ↦ SmoothTwoForm.tames_iff.2 fun x v hv ↦
      leviMetric_apply φ x v v ▸ leviMetric_apply_self_pos (h x) hv⟩
  -- `ω_φ(v, J v)` is the metric `g_φ(v, v) = 4 Re L_φ(v, v)`.
  have h' : 0 < leviMetric φ x v v := by
    rw [leviMetric_apply]
    exact SmoothTwoForm.tames_iff.1 h x v hv
  rw [leviMetric_apply_eq] at h'
  linarith

end Complex

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- **Tameness by `ω_φ` under pull-back.** Let `h : M → N` be a diffeomorphism and `J` a smooth
almost complex structure on `N`. If `ω_φ = d(-dφ ∘ J)` tames `J`, then the form
`d(-d(φ ∘ h) ∘ h^* J)` of `φ ∘ h` for the pulled-back structure tames `h^* J`. -/
theorem tames_mextDerivₗ_covectorComplexStructure_comp [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (h : M ≃ₘ⟮I, I'⟯ N)
    {J : SmoothAlmostComplexStructure I' N} {φ : C^∞⟮I', N; ℝ⟯}
    (hφ : SmoothTwoForm.Tames (mextDerivₗ I' 1 (J.covectorComplexStructure
      (mextDerivₗ I' 0 (SmoothForm.ofFunction φ)))) J) :
    SmoothTwoForm.Tames (mextDerivₗ I 1 ((J.pullback h).covectorComplexStructure
      (mextDerivₗ I 0 (SmoothForm.ofFunction (φ.comp h.toContMDiffMap))))) (J.pullback h) := by
  have hof : SmoothForm.mpullback h h.contMDiff (SmoothForm.ofFunction φ) =
      SmoothForm.ofFunction (φ.comp h.toContMDiffMap) := by
    ext1
    simp [TauCeti.mpullback_ofFunction, Function.comp_def]
  have key := (hφ.pullback h)
  rwa [← four_smul_potentialForm, SmoothForm.mpullback_smul,
    mpullback_potentialForm h.contMDiff (isPseudoholomorphic_pullback h J), hof,
    four_smul_potentialForm] at key

/-- **`ω_φ` is linear in `φ`.** For a smooth almost complex structure `J` and smooth real
functions `φ` and `ψ`, the form `d(-d(a φ + b ψ) ∘ J)` is `a ω_φ + b ω_ψ`. -/
theorem mextDerivₗ_covectorComplexStructure_ofFunction_add_smul
    (J : SmoothAlmostComplexStructure I M) (φ ψ : C^∞⟮I, M; ℝ⟯) (a b : ℝ) :
    mextDerivₗ I 1 (J.covectorComplexStructure
        (mextDerivₗ I 0 (SmoothForm.ofFunction (a • φ + b • ψ)))) =
      a • mextDerivₗ I 1 (J.covectorComplexStructure
          (mextDerivₗ I 0 (SmoothForm.ofFunction φ))) +
        b • mextDerivₗ I 1 (J.covectorComplexStructure
          (mextDerivₗ I 0 (SmoothForm.ofFunction ψ))) := by
  rw [← four_smul_potentialForm, ← four_smul_potentialForm, ← four_smul_potentialForm,
    SmoothForm.ofFunction_add, SmoothForm.ofFunction_smul, SmoothForm.ofFunction_smul, map_add,
    map_smul, map_smul]
  module

/-- **Convexity of tameness by `ω_φ`.** For a smooth almost complex structure `J`, the set of
smooth real functions `φ` whose form `ω_φ = d(-dφ ∘ J)` tames `J` is convex: if the forms of `φ₀`
and `φ₁` tame `J`, so does that of `(1 - s) • φ₀ + s • φ₁` for `s ∈ [0, 1]`. -/
theorem convex_setOf_tames_mextDerivₗ_covectorComplexStructure
    (J : SmoothAlmostComplexStructure I M) :
    Convex ℝ {φ : C^∞⟮I, M; ℝ⟯ | SmoothTwoForm.Tames (mextDerivₗ I 1
      (J.covectorComplexStructure (mextDerivₗ I 0 (SmoothForm.ofFunction φ)))) J} := by
  intro φ hφ ψ hψ a b ha hb hab
  simp only [Set.mem_ofPred_eq, mextDerivₗ_covectorComplexStructure_ofFunction_add_smul] at hφ hψ ⊢
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    subst hab
    simpa using hψ
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    subst hab
    simpa using hφ
  exact (hφ.smul ha).add (hψ.smul hb)

end SymplecticGeometry

end
