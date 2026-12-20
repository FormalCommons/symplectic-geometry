/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Differentials of maps into the image of an immersion

Let `ι : N → M` be a map between manifolds that is `C¹` at an interior point `y₀` of `N` and whose
differential at `y₀` is injective, with finite-dimensional models. Then `ι` has a left inverse
near `y₀` that is differentiable at `ι y₀`
(`SymplecticGeometry.exists_mdifferentiableAt_eventually_leftInverse`): read in charts, a
continuous linear left inverse of the differential turns `ι` into a map with invertible
derivative, whose local inverse, given by the inverse function theorem, is the one wanted.

If `ι` is moreover inducing, a map `c : P → M` that is differentiable at `p₀`, with
`c p₀ = ι y₀` and `c p` in the image of `ι` for `p` near `p₀`, factors near `p₀` through this left
inverse, so the range of its differential at `p₀` lies in the range of the differential of `ι`
at `y₀` (`SymplecticGeometry.range_mfderiv_le_of_eventually_mem_range`).

## Main results

* `SymplecticGeometry.exists_mdifferentiableAt_eventually_leftInverse`: a local left inverse of an
  immersion at an interior point, differentiable at the image of that point.
* `SymplecticGeometry.range_mfderiv_le_of_eventually_mem_range`: the differential of a map whose
  values near a point lie in the image of an inducing immersion takes values in the range of the
  immersion's differential.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Chapter 4 (local immersion theorem)
  and Chapter 5.
-/

public section

open Filter Set Topology
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {IN : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN 1 N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J 1 M]

namespace SymplecticGeometry

/-- **A local left inverse of an immersion.** If `ι : N → M` is `C¹` at an interior point `y₀`
of `N` and its differential at `y₀` is injective, then there is a map `σ : M → N`, differentiable
at `ι y₀`, with `σ (ι y) = y` for every `y` near `y₀`. -/
theorem exists_mdifferentiableAt_eventually_leftInverse {ι : N → M} {y₀ : N}
    (hι : ContMDiffAt IN J 1 ι y₀) (hy₀ : IN.IsInteriorPoint y₀)
    (hinj : Function.Injective (mfderiv IN J ι y₀)) :
    ∃ σ : M → N, MDifferentiableAt J IN σ (ι y₀) ∧ ∀ᶠ y in 𝓝 y₀, σ (ι y) = y := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have : CompleteSpace E' := FiniteDimensional.completeSpace 𝕜 E'
  set χ := extChartAt IN y₀
  set φ := extChartAt J (ι y₀)
  set v₀ := χ y₀
  set ι' := writtenInExtChartAt IN J y₀ ι
  have hrange : range IN ∈ 𝓝 v₀ := range_mem_nhds_isInteriorPoint hy₀
  -- `ι` read in charts is strictly differentiable at `v₀`, with derivative `mfderiv ι y₀`.
  have hι' : ContDiffAt 𝕜 1 ι' v₀ := (contMDiffAt_iff.1 hι).2.contDiffAt hrange
  have hD : mfderiv IN J ι y₀ = fderiv 𝕜 ι' v₀ := by
    rw [(hι.mdifferentiableAt one_ne_zero).mfderiv_abuse]
    exact fderivWithin_of_mem_nhds hrange
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := fderiv 𝕜 ι' v₀) (hD ▸ hinj)
  -- `L ∘ ι'` has the identity as strict derivative at `v₀`.
  have hg : HasStrictFDerivAt (fun v ↦ L (ι' v))
      ((ContinuousLinearEquiv.refl 𝕜 E' : E' ≃L[𝕜] E') : E' →L[𝕜] E') v₀ := by
    have h := L.hasStrictFDerivAt.comp v₀ (hι'.hasStrictFDerivAt_fderiv one_ne_zero)
    convert h using 1
    ext x
    exact (hL x).symm
  set h := hg.localInverse _ _ v₀
  refine ⟨fun x ↦ χ.symm (h (L (φ x))), ?_, ?_⟩
  · have hχ : ι y₀ ∈ (chartAt G (ι y₀)).source := mem_chart_source G (ι y₀)
    have hφ : MDifferentiableAt J 𝓘(𝕜, F) φ (ι y₀) := mdifferentiableAt_extChartAt hχ
    have hv : L (φ (ι y₀)) = L (ι' v₀) :=
      congrArg L (writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source y₀)).symm
    have hh : MDifferentiableAt 𝓘(𝕜, E') 𝓘(𝕜, E') h (L (φ (ι y₀))) := by
      rw [hv]
      exact hg.to_localInverse.hasFDerivAt.differentiableAt.mdifferentiableAt
    have hhv : h (L (φ (ι y₀))) = v₀ := by
      rw [hv]
      exact hg.localInverse_apply_image
    have hχs : MDifferentiableAt 𝓘(𝕜, E') IN χ.symm v₀ :=
      (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target y₀)).mdifferentiableAt
        hrange
    exact MDifferentiableAt.comp_of_eq (ι y₀) hχs
      (hh.comp (ι y₀) (L.mdifferentiableAt.comp (ι y₀) hφ)) hhv
  · have hsrc : χ.source ∈ 𝓝 y₀ := extChartAt_source_mem_nhds y₀
    filter_upwards [hsrc, (continuousAt_extChartAt y₀).eventually hg.eventually_left_inverse]
      with y hy hyl
    have hιy : φ (ι y) = ι' (χ y) := (writtenInExtChartAt_apply_extChartAt hy).symm
    simp only [hιy]
    rw [show h (L (ι' (χ y))) = χ y from hyl, χ.left_inv hy]

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- **The differential of a map into the image of an immersion.** Let `ι : N → M` be an inducing
map that is `C¹` at an interior point `y₀` of `N`, with injective differential at `y₀`. If
`c : P → M` is differentiable at `p₀`, with `c p₀ = ι y₀` and `c p` in the image of `ι` for every
`p` near `p₀`, then the range of the differential of `c` at `p₀` lies in the range of the
differential of `ι` at `y₀`. -/
theorem range_mfderiv_le_of_eventually_mem_range {ι : N → M} {y₀ : N} (hιi : IsInducing ι)
    (hι : ContMDiffAt IN J 1 ι y₀) (hy₀ : IN.IsInteriorPoint y₀)
    (hinj : Function.Injective (mfderiv IN J ι y₀)) {c : P → M} {p₀ : P}
    (hc : MDifferentiableAt IP J c p₀) (hcy : c p₀ = ι y₀)
    (hmem : ∀ᶠ p in 𝓝 p₀, c p ∈ range ι) :
    LinearMap.range (mfderiv IP J c p₀ : EP →L[𝕜] F).toLinearMap ≤
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap := by
  obtain ⟨σ, hσ, hσι⟩ := exists_mdifferentiableAt_eventually_leftInverse hι hy₀ hinj
  -- Near `ι y₀`, the points of the image of `ι` are fixed by `ι ∘ σ`.
  rw [hιi.nhds_eq_comap] at hσι
  obtain ⟨O, hO, hOsub⟩ := hσι
  have hcO : ∀ᶠ p in 𝓝 p₀, c p ∈ O := hc.continuousAt.preimage_mem_nhds (hcy ▸ hO)
  have heq : c =ᶠ[𝓝 p₀] fun p ↦ ι (σ (c p)) := by
    filter_upwards [hmem, hcO] with p ⟨y, hy⟩ hpO
    rw [← hy] at hpO ⊢
    rw [show σ (ι y) = y from hOsub hpO]
  have hσy : σ (c p₀) = y₀ := by
    have h := hOsub (show ι y₀ ∈ O from mem_of_mem_nhds hO)
    rwa [hcy]
  have hσc : MDifferentiableAt IP IN (fun p ↦ σ (c p)) p₀ :=
    MDifferentiableAt.comp_of_eq p₀ hσ hc hcy
  have hιd := (hι.mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [← hσy] at hιd ⊢
  rw [((hιd.comp p₀ hσc.hasMFDerivAt).congr_of_eventuallyEq heq).mfderiv]
  exact LinearMap.range_comp_le_range (mfderiv IP IN (fun p ↦ σ (c p)) p₀ : EP →L[𝕜] E').toLinearMap
    (mfderiv IN J ι (σ (c p₀)) : E' →L[𝕜] F).toLinearMap

end SymplecticGeometry

end
