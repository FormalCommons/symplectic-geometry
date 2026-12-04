/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Implant

import Mathlib.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Basic
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.LinearAlgebra.TotallyReal.Complex

/-!
# The J-convex surrounding of an attached disc

Let `M` be a Hausdorff complex manifold, `φ : M → ℝ` smooth with `0` a regular value and strictly
plurisubharmonic on `W = {φ ≤ 0}`, and `ι : F → M` a disc `ι '' closedBall 0 1` with totally
real tangent images, attached J-orthogonally to `W` along its boundary sphere. For every open
`U ⊇ ι '' closedBall 0 1`, `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround` gives a
smooth `ψ` that is strictly plurisubharmonic on `{ψ ≤ 0}`, has `0` as a regular value and is
negative on the disc, and agrees near every point outside `U` with `h ∘ φ`, for a smooth convex
`h` with `h 0 = 0` and `h' > 0`. So `{ψ ≤ 0}` has J-convex boundary, contains the disc in its
interior, agrees with `W` outside `U` and lies in `W ∪ U`.

The proof is an assembly. The disc is first read on `ℝᵏ`, `k = dim F`, through a linear
isometry; total reality of its tangent spaces gives `k ≤ dim_ℂ E`. Then
`SymplecticGeometry.IsJOrthogonallyAttached.exists_modelSurround_implant` gives `f` and `h`, and
`ψ = h ∘ f`. As `h` is strictly increasing with `h 0 = 0`, the sets `{ψ ≤ 0}` and `{ψ < 0}` are
those of `f`, and `0` stays a regular value (`TauCeti.IsRegularValue.scalar_comp`).

This is the form of Cieliebak–Eliashberg's surrounding (their Theorem 8.4, proved through the
construction of Theorem 8.5) that this library proves. It is weaker on containment: Theorem 8.4
also has `W` inside the new domain, while here only `{ψ ≤ 0} ⊆ W ∪ U` and
`{ψ ≤ 0} \ U = W \ U` hold.

## Main results

* `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround`: the J-convex surrounding of a
  J-orthogonally attached totally real disc.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorems 8.4 and 8.5.
-/

public section

open Manifold Set Filter Metric TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace IsJOrthogonallyAttached

/-- **The J-convex surrounding of an attached disc.** Let `M` be a Hausdorff complex manifold,
`φ : M → ℝ` smooth, strictly plurisubharmonic at every point of `{φ ≤ 0}` and with `0` a regular
value, and `ι : F → M` a smooth embedding of a finite-dimensional real inner product space with
totally real tangent images, attached J-orthogonally to `{φ ≤ 0}`. For every open set `U`
containing the disc `ι '' closedBall 0 1` there are a smooth `h : ℝ → ℝ` with `h 0 = 0`,
`h' > 0` and `h'' ≥ 0`, and a smooth `ψ : M → ℝ` such that

* `ψ` agrees with `h ∘ φ` near every point outside `U`;
* `ψ` is strictly plurisubharmonic at every point of `{ψ ≤ 0}`;
* `0` is a regular value of `ψ`;
* `ψ < 0` on the disc.

So `{ψ ≤ 0}` has J-convex boundary, contains the disc in its interior, agrees with `{φ ≤ 0}`
outside `U`, and lies in `{φ ≤ 0} ∪ U`. Unlike Cieliebak–Eliashberg's Theorem 8.4, this does not
say that `{φ ≤ 0}` lies in `{ψ ≤ 0}`. -/
theorem exists_surround {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφs : ∀ x, φ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hφ0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) {ι : F → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    (hA : IsJOrthogonallyAttached E φ ι) {U : Set M} (hU : IsOpen U)
    (hιU : ι '' closedBall 0 1 ⊆ U) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ (∀ y, 0 < deriv h y) ∧
      (∀ y, 0 ≤ iteratedDeriv 2 h y) ∧
    ∃ ψ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ ∧ (∀ x ∉ U, ψ =ᶠ[𝓝 x] h ∘ φ) ∧
      (∀ x, ψ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E ψ x) ∧
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) ψ 0 ∧ ι '' closedBall 0 1 ⊆ {x | ψ x < 0} := by
  -- Step 1: the disc read on `ℝᵏ`, and `k ≤ dim_ℂ E`.
  have hk : Module.finrank ℝ F ≤ Module.finrank ℂ E := by
    -- The tangent space of `M` at `ι 0` is `E`, where the complex structure is `i • ·`.
    let D : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0
    have hJ : ((ofComplexManifold E M).toEndomorphism (ι 0)).toLinearMap =
        ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ : E →ₗ[ℝ] E) :=
      LinearMap.ext fun v : E ↦ ofComplexManifold_apply (ι 0) v
    have hR : IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
        (LinearMap.range D.toLinearMap) := hJ ▸ hιR 0
    have h0 := hR.finrank_span_complex
    rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap)
      (by exact hι.isImmersion.mfderiv_injective (by simp) 0)] at h0
    exact h0 ▸ Submodule.finrank_le _
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃ₗᵢ[ℝ] F :=
    (stdOrthonormalBasis ℝ F).repr.symm
  have hιL : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) 𝓘(ℝ, E) ∞
      (ι ∘ L) :=
    isSmoothEmbedding_comp_continuousLinearEquiv L.toContinuousLinearEquiv hι
  have hιLR (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) :
      IsTotallyReal ((ofComplexManifold E M).toEndomorphism ((ι ∘ L) x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) 𝓘(ℝ, E)
          (ι ∘ L) x).toLinearMap) :=
    (hιR (L x)).range_mfderiv_comp (hι.contMDiff.mdifferentiableAt (by simp))
      ((L.contDiff (n := 1)).contMDiff.mdifferentiableAt one_ne_zero)
  have hball : (ι ∘ L) '' closedBall 0 1 = ι '' closedBall 0 1 := by
    rw [image_comp, LinearIsometryEquiv.image_closedBall, map_zero]
  -- Step 2: the implanted model handle gives `f` and `h`.
  obtain ⟨-, -, Φ, -, -, -, -, -, -, -, -, -, -, V₀, W₀, -, -, -, -, hW₀U, θ, -, -, -, -, -, -,
      V₁, W₁, -, -, -, -, -, θ', -, -, -, -, -, -, γ, -, γ', -, -, hHU, Ψ, g, -, -, -, -, -,
      f, hf, hfφ, -, -, hreg, hdisc, h, -, h0, hd, hd2, hc, hs⟩ :=
    (hA.comp_linearIsometry L.toLinearIsometry).exists_modelSurround_implant hφ hφs hφ0 hιL
      hιLR hm hU (hball ▸ hιU)
  -- Step 3: `ψ = h ∘ f`, and the checks.
  have hmono : StrictMono h := strictMono_of_deriv_pos hd
  have hle (y : ℝ) : h y ≤ 0 ↔ y ≤ 0 := by
    simpa only [h0] using hmono.le_iff_le (a := y) (b := 0)
  have hlt (y : ℝ) : h y < 0 ↔ y < 0 := by
    simpa only [h0] using hmono.lt_iff_lt (a := y) (b := 0)
  refine ⟨h, hc, h0, hd, hd2, h ∘ f, hc.comp_contMDiff hf, fun x hx ↦ ?_,
    fun x hx ↦ hs x ((hle _).1 hx), ?_, ?_⟩
  · refine (hfφ x fun hx' ↦ hx ?_).fun_comp h
    rcases hx' with hx' | hx'
    · exact (hW₀U hx').1
    · exact hHU hx'
  · simpa [h0] using hreg.scalar_comp (hf.mdifferentiable (by simp)) hmono.injective
      fun x ↦ (hd _).ne'
  · rw [← hball]
    exact fun x hx ↦ (hlt _).2 (hdisc hx)

end IsJOrthogonallyAttached

end SymplecticGeometry

end
