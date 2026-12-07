/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pushforward
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Maximal total reality read in the source of a partial diffeomorphism

Let `Ψ` be a smooth partial diffeomorphism from a manifold `N` into a manifold `M`, and `J` a smooth
almost complex structure on `M`. Tau Ceti's field `Ψ⁻¹_* J`
(`PartialDiffeomorph.pushforwardEndomorphism` of `J` by `Ψ.symm`) reads `J` on the source of `Ψ`;
the differential of `Ψ` carries it to `J`
(`PartialDiffeomorph.mfderiv_apply_pushforwardEndomorphism_symm_apply`). This file shows that
maximal total reality moves through `Ψ` in the same way, in the forms that the construction of an
integrable structure near a totally real disc, after [CieliebakEliashberg2012], Proposition 8.12,
uses once everything has been moved into a chart `Ψ` from `ℂⁿ`.

* A subspace `L` of the tangent space at a point `z` of the source is maximal totally real for
  `Ψ⁻¹_* J` exactly when its image under the differential of `Ψ` is for `J` at `Ψ z`
  (`PartialDiffeomorph.isMaximalTotallyReal_pushforwardEndomorphism_symm_iff`, from Tau Ceti's
  `LinearEquiv.isMaximalTotallyReal_map_iff`).
* For a map `f` into `N`, differentiable at `x`, with `f x` in the source, the tangent image of
  `f` at `x` is maximal totally real for `Ψ⁻¹_* J` exactly when that of `Ψ ∘ f` is for `J`
  (`PartialDiffeomorph.isMaximalTotallyReal_pushforwardEndomorphism_symm_range_mfderiv_iff`), as
  `TauCeti.SmoothAlmostComplexStructure.isMaximalTotallyReal_pullback_range_mfderiv_iff` says for
  the pullback along a diffeomorphism. For `Ψ` from a normed space and a continuous linear map `R`
  into it, such as the real points `Complex.piOfRealCLM` of `ℂⁿ`, this compares the range of `R`
  with the tangent image of `Ψ ∘ R`
  (`PartialDiffeomorph.isMaximalTotallyReal_pushforwardEndomorphism_symm_range_iff`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 8.12 and its proof.
-/

public section

open TauCeti
open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

/-- **Maximal total reality moves through a partial diffeomorphism.** At a point `z` of the source
of `Ψ`, a subspace `L` of the tangent space is maximal totally real for `Ψ⁻¹_* J` exactly when
its image under the differential of `Ψ` is maximal totally real for `J` at `Ψ z`. -/
theorem isMaximalTotallyReal_pushforwardEndomorphism_symm_iff {EN HN N : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    (Ψ : PartialDiffeomorph IN I N M ∞) {z : N} (hz : z ∈ Ψ.source)
    (L : Submodule ℝ (TangentSpace IN z)) :
    IsMaximalTotallyReal (Ψ.symm.pushforwardEndomorphism J z).toLinearMap L ↔
      IsMaximalTotallyReal (J.toEndomorphism (Ψ z)).toLinearMap
        (L.map (mfderiv IN I Ψ z).toLinearMap) := by
  obtain ⟨e, he⟩ := Ψ.isInvertible_mfderiv (by simp) hz
  rw [← he]
  refine (e.toLinearEquiv.isMaximalTotallyReal_map_iff (LinearMap.ext fun v ↦ ?_)).symm
  have h := Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J hz v
  rw [← he] at h
  exact h.symm

/-- **Total reality of a tangent image, moved through a partial diffeomorphism.** Let `f : X → N`
be differentiable at `x`, with `f x` in the source of `Ψ`. The tangent image of `f` at `x` is
maximal totally real for `Ψ⁻¹_* J` at `f x` exactly when the tangent image of `Ψ ∘ f` at `x` is
maximal totally real for `J` at `Ψ (f x)`. -/
theorem isMaximalTotallyReal_pushforwardEndomorphism_symm_range_mfderiv_iff {EN HN N : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    (Ψ : PartialDiffeomorph IN I N M ∞) {f : X → N} {x : X} (hf : MDifferentiableAt IX IN f x)
    (hx : f x ∈ Ψ.source) :
    IsMaximalTotallyReal (Ψ.symm.pushforwardEndomorphism J (f x)).toLinearMap
        (LinearMap.range (mfderiv IX IN f x).toLinearMap) ↔
      IsMaximalTotallyReal (J.toEndomorphism (Ψ (f x))).toLinearMap
        (LinearMap.range (mfderiv IX I (Ψ ∘ f) x).toLinearMap) := by
  have h : LinearMap.range (mfderiv IX I (Ψ ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv IX IN f x).toLinearMap).map (mfderiv IN I Ψ (f x)).toLinearMap := by
    rw [mfderiv_comp x (Ψ.mdifferentiableAt (by simp) hx) hf]
    exact LinearMap.range_comp _ _
  rw [h]
  exact Ψ.isMaximalTotallyReal_pushforwardEndomorphism_symm_iff J hx _

/-- **Total reality of a linear slice, moved through a partial diffeomorphism.** Let `Ψ` be a
partial diffeomorphism from a normed space `G` into `M`, `R : F → G` a continuous linear map and
`y` a point with `R y` in the source of `Ψ`. The range of `R` is maximal totally real for
`Ψ⁻¹_* J` at `R y` exactly when the tangent image of `Ψ ∘ R` at `y` is maximal totally real for
`J` at `Ψ (R y)`. For `G = ℂⁿ` and the real points `R = Complex.piOfRealCLM`, this compares the
real subspace for the structure read in the chart with the image of the real points in `M`. -/
theorem isMaximalTotallyReal_pushforwardEndomorphism_symm_range_iff {G F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : PartialDiffeomorph 𝓘(ℝ, G) I G M ∞) (R : F →L[ℝ] G) {y : F} (hy : R y ∈ Ψ.source) :
    IsMaximalTotallyReal (Ψ.symm.pushforwardEndomorphism J (R y)).toLinearMap
        (LinearMap.range R.toLinearMap) ↔
      IsMaximalTotallyReal (J.toEndomorphism (Ψ (R y))).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) I (Ψ ∘ R) y).toLinearMap) := by
  have h := Ψ.isMaximalTotallyReal_pushforwardEndomorphism_symm_range_mfderiv_iff J
    R.mdifferentiableAt hy
  rwa [R.mfderiv_eq] at h

end PartialDiffeomorph

end
