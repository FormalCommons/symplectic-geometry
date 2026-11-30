/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Distributions as families of subspaces of the tangent bundle with local frames

A distribution on a manifold is a family of subspaces of the tangent spaces, and the tangent
spaces are the fibres of the tangent bundle. Its `C^n` local frames as a distribution are
therefore the same as its `C^n` local frames as a family of subspaces of the tangent bundle.
Tau Ceti's `TauCeti.IsContMDiffDistribution.hasLocalContMDiffSubbundleFrames` passes from the
first to the second; this file proves the converse, so that results on subbundle frames, such as
orthogonal complements or kernels of bundle maps, give distributions. It also passes the vector
bundle structure of a distribution to its pull-backs along smooth maps.

## Main results

* `TauCeti.HasLocalContMDiffSubbundleFrames.isContMDiffDistribution`: a family of subspaces of
  the tangent spaces with `C^n` local frames of size `k` is a `C^n` distribution of rank `k`.
* `TauCeti.isContMDiffDistribution_iff_hasLocalContMDiffSubbundleFrames`: both notions agree.
* `TauCeti.IsContMDiffDistribution.contMDiffVectorBundle_pullback`: the pull-back of a `C^n`
  distribution along a `C^n` map is a `C^n` vector bundle, with the bundle structure of the
  distribution.
* `TauCeti.IsContMDiffDistribution.contMDiff_pullback_totalSpace_mk`: a map into the pull-back of
  a `C^n` distribution along a continuous map is `C^n` when its base part and its composite into
  the tangent bundle are. It extends Tau Ceti's
  `TauCeti.IsContMDiffDistribution.contMDiffAt_pullback_mk`, which treats sections over the base
  and asks the map to be smooth, to maps from any manifold.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapters 10
  and 19, for local frames of subbundles and of distributions.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω} {k : ℕ}
  {D : Π x : M, Submodule 𝕜 (TangentSpace I x)}

/-- A family of subspaces of the tangent spaces with `C^n` local frames of size `k`, as a family
of subspaces of the tangent bundle, is a `C^n` distribution of rank `k`. -/
theorem HasLocalContMDiffSubbundleFrames.isContMDiffDistribution
    (hD : HasLocalContMDiffSubbundleFrames I n E (Fin k) D) :
    IsContMDiffDistribution I n k D :=
  isContMDiffDistribution_iff.mpr fun x ↦ by
    obtain ⟨U, hU, hx, X, hX, hXs⟩ := hasLocalContMDiffSubbundleFrames_iff.mp hD x
    exact ⟨U, hU, hx, X, ⟨hXs, hX.linearIndependent, hX.span_eq⟩⟩

/-- A family of subspaces of the tangent spaces is a `C^n` distribution of rank `k` exactly when
it has `C^n` local frames of size `k` as a family of subspaces of the tangent bundle. -/
theorem isContMDiffDistribution_iff_hasLocalContMDiffSubbundleFrames :
    IsContMDiffDistribution I n k D ↔ HasLocalContMDiffSubbundleFrames I n E (Fin k) D :=
  ⟨IsContMDiffDistribution.hasLocalContMDiffSubbundleFrames,
    HasLocalContMDiffSubbundleFrames.isContMDiffDistribution⟩

/-- **The pull-back of a distribution is a vector bundle.** On a `C^(n+1)` manifold, with the
bundle structure of `hD`, the pull-back of a `C^n` distribution `D` of rank `k` along a `C^n` map
`f : N → M` is a `C^n` vector bundle over `N` with fibre `Fin k → 𝕜`. -/
theorem IsContMDiffDistribution.contMDiffVectorBundle_pullback [IsRCLikeNormedField 𝕜]
    [IsManifold I (n + 1) M] (hD : IsContMDiffDistribution I n k D)
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] {HN : Type*} [TopologicalSpace HN]
    {J : ModelWithCorners 𝕜 EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    {K : Type*} [FunLike K N M] [ContinuousMapClass K N M] {f : K} (hf : ContMDiff J I n f) :
    letI := hD.fiberBundle
    letI := hD.vectorBundle
    ContMDiffVectorBundle n (Fin k → 𝕜) ((f : N → M) *ᵖ fun x ↦ D x) J :=
  letI := hD.fiberBundle
  letI := hD.vectorBundle
  letI := hD.contMDiffVectorBundle
  Bundle.Pullback.contMDiffVectorBundle hf

variable [IsRCLikeNormedField 𝕜] [IsManifold I (n + 1) M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] {HN : Type*} [TopologicalSpace HN]
  {J : ModelWithCorners 𝕜 EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {K : Type*} [FunLike K N M] [ContinuousMapClass K N M]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ] {HZ : Type*} [TopologicalSpace HZ]
  {IZ : ModelWithCorners 𝕜 EZ HZ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]

/-- **Maps into a pulled-back distribution.** On a `C^(n+1)` manifold, let `D` be a `C^n`
distribution of rank `k` and `f : N → M` a continuous map. A map `z ↦ (p z, w z)` into the total
space of the pull-back `f *ᵖ D` is `C^n` at `z₀` when its base part `p` is, and its composite
`z ↦ (f (p z), w z)` into the tangent bundle of `M` is. -/
theorem IsContMDiffDistribution.contMDiffAt_pullback_totalSpace_mk
    (hD : IsContMDiffDistribution I n k D) (f : K) {p : Z → N}
    {w : Π z, ((f : N → M) *ᵖ fun x ↦ D x) (p z)} {z₀ : Z} (hp : ContMDiffAt IZ J n p z₀)
    (hw : ContMDiffAt IZ (I.prod 𝓘(𝕜, E)) n
      (fun z ↦ (⟨f (p z), Subtype.val (w z)⟩ : TangentBundle I M)) z₀) :
    letI := hD.fiberBundle
    ContMDiffAt IZ (J.prod 𝓘(𝕜, Fin k → 𝕜)) n
      (fun z ↦ Bundle.TotalSpace.mk' (Fin k → 𝕜) (E := (f : N → M) *ᵖ fun x ↦ D x) (p z)
        (w z)) z₀ := by
  let := hD.fiberBundle
  have h := hD.contMDiffAt_totalSpace_mk (b := fun z ↦ f (p z)) hw fun z ↦ (w z).property
  rw [Bundle.contMDiffAt_totalSpace_iff] at h ⊢
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Bundle.Trivialization.pullback_apply] at h ⊢
  exact ⟨hp, h.2⟩

/-- **Maps into a pulled-back distribution.** On a `C^(n+1)` manifold, let `D` be a `C^n`
distribution of rank `k` and `f : N → M` a continuous map. A map `z ↦ (p z, w z)` into the total
space of the pull-back `f *ᵖ D` is `C^n` when its base part `p` is, and its composite
`z ↦ (f (p z), w z)` into the tangent bundle of `M` is. -/
theorem IsContMDiffDistribution.contMDiff_pullback_totalSpace_mk
    (hD : IsContMDiffDistribution I n k D) (f : K) {p : Z → N}
    {w : Π z, ((f : N → M) *ᵖ fun x ↦ D x) (p z)} (hp : ContMDiff IZ J n p)
    (hw : ContMDiff IZ (I.prod 𝓘(𝕜, E)) n
      (fun z ↦ (⟨f (p z), Subtype.val (w z)⟩ : TangentBundle I M))) :
    letI := hD.fiberBundle
    ContMDiff IZ (J.prod 𝓘(𝕜, Fin k → 𝕜)) n
      (fun z ↦ Bundle.TotalSpace.mk' (Fin k → 𝕜) (E := (f : N → M) *ᵖ fun x ↦ D x) (p z)
        (w z)) :=
  fun z₀ ↦ hD.contMDiffAt_pullback_totalSpace_mk f (hp z₀) (hw z₀)

end TauCeti

end
