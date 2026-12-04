/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Implant

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.NearDisc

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

The theorem keeps the first part of the conclusion of
`SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm`
(`Surround/NearDisc.lean`), which also describes `ψ` near the disc through a chart along it. That
proof does the assembly: the disc is read on `ℝᵏ`, `k = dim F`, through a linear isometry,
`SymplecticGeometry.IsJOrthogonallyAttached.exists_modelSurround_implant` gives `f` and `h`, and
`ψ = h ∘ f`.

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
  obtain ⟨-, -, h, ψ, hc, h0, hd, hd2, hψ, hψφ, hψs, hreg, hdisc, -⟩ :=
    hA.exists_surround_comp_modelChart_symm hφ hφs hφ0 hι hιR hU hιU
  exact ⟨h, hc, h0, hd, hd2, ψ, hψ, hψφ, hψs, hreg, hdisc⟩

end IsJOrthogonallyAttached

end SymplecticGeometry

end
