/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.LinearAlgebra.TotallyReal.Finrank

/-!
# Totally real tangent images

This file gives `TauCeti.IsTotallyReal.range_mfderiv_comp`: if the tangent image of a map `f`
at `g y` is totally real for an endomorphism `J`, then so is the tangent image of `f ∘ g` at `y`,
for any `g` differentiable at `y`. The tangent image of `f ∘ g` lies in that of `f`, by the chain
rule `mfderiv_comp`, and total reality passes to subspaces by Tau Ceti's
`TauCeti.IsTotallyReal.mono`. For instance, the restriction of a totally real disc to its
boundary sphere is totally real.

It also gives `TauCeti.IsTotallyReal.two_mul_finrank_le_of_range_mfderiv`: if a map from a
manifold modelled on a real space `E'` to a manifold modelled on a finite-dimensional real space
`E` has an injective differential at a point, with tangent image there totally real for a smooth
almost complex structure, then `2 * dim_ℝ E' ≤ dim_ℝ E`. It is Tau Ceti's
`TauCeti.IsTotallyReal.two_mul_finrank_le` applied to the tangent image. For a complex model `E`,
`TauCeti.IsTotallyReal.finrank_le_finrank_complex_of_range_mfderiv` states this as
`dim_ℝ E' ≤ dim_ℂ E`.
-/

public section

open scoped ContDiff

namespace TauCeti.IsTotallyReal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ E₂ E₃ H₁ H₂ H₃ M₁ M₂ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
  [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {I₂ : ModelWithCorners 𝕜 E₂ H₂} {I₃ : ModelWithCorners 𝕜 E₃ H₃}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [TopologicalSpace M₃] [ChartedSpace H₃ M₃]

/-- **Total reality passes to precomposites.** If `g` is differentiable at `y`, `f` is
differentiable at `g y`, and the tangent image of `f` at `g y` is totally real for an endomorphism
`J` of the tangent space of `M₃` at `f (g y)`, then the tangent image of `f ∘ g` at `y` is totally
real for `J`: it lies in that of `f`. -/
theorem range_mfderiv_comp {g : M₁ → M₂} {f : M₂ → M₃} {y : M₁}
    {J : TangentSpace I₃ (f (g y)) →ₗ[𝕜] TangentSpace I₃ (f (g y))}
    (h : IsTotallyReal J (LinearMap.range (mfderiv I₂ I₃ f (g y)).toLinearMap))
    (hf : MDifferentiableAt I₂ I₃ f (g y)) (hg : MDifferentiableAt I₁ I₂ g y) :
    IsTotallyReal J (LinearMap.range (mfderiv I₁ I₃ (f ∘ g) y).toLinearMap) :=
  h.mono (by rw [mfderiv_comp y hf hg]; exact LinearMap.range_comp_le_range _ _)

/-- **Dimension bound for totally real immersions.** Let `V` be a manifold modelled on a
finite-dimensional real space `E`, with a smooth almost complex structure `J`, and let `f : M → V`
be a map from a manifold modelled on a real space `E'` whose differential at `x` is injective,
with image totally real for `J` at `f x`. Then `2 * dim_ℝ E' ≤ dim_ℝ E`. -/
theorem two_mul_finrank_le_of_range_mfderiv
    {E E' H H' M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V]
    [TopologicalSpace M] [ChartedSpace H' M]
    (J : SmoothAlmostComplexStructure I V) {f : M → V} {x : M}
    (hf : Function.Injective (mfderiv I' I f x))
    (h : IsTotallyReal (J.toEndomorphism (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap)) :
    2 * Module.finrank ℝ E' ≤ Module.finrank ℝ E := by
  simpa [LinearMap.finrank_range_of_inj hf, TauCeti.finrank_tangentSpace] using
    h.two_mul_finrank_le ((J.injective (f x)).comp Subtype.val_injective)

/-- **Dimension bound for totally real immersions, complex model.** Let `V` be a manifold
modelled on a finite-dimensional complex space `E`, with a smooth almost complex structure `J`,
and let `f : M → V` be a map from a manifold modelled on a real space `E'` whose differential at
`x` is injective, with image totally real for `J` at `f x`. Then `dim_ℝ E' ≤ dim_ℂ E`. -/
theorem finrank_le_finrank_complex_of_range_mfderiv
    {E E' H H' M V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V]
    [TopologicalSpace M] [ChartedSpace H' M]
    (J : SmoothAlmostComplexStructure I V) {f : M → V} {x : M}
    (hf : Function.Injective (mfderiv I' I f x))
    (h : IsTotallyReal (J.toEndomorphism (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap)) :
    Module.finrank ℝ E' ≤ Module.finrank ℂ E := by
  have h₂ := h.two_mul_finrank_le_of_range_mfderiv J hf
  rw [finrank_real_of_complex] at h₂
  omega

end TauCeti.IsTotallyReal

end
