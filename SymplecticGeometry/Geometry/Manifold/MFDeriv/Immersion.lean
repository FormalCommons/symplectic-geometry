/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ImmersionDiff
import TauCeti.Geometry.Manifold.MFDeriv.OfCompLeft

/-!
# Differentials of maps into the image of an immersion

Let `ι : N → M` be an inducing map whose differential at `y₀` has a continuous linear left
inverse (`IsDiffImmersionAt`). If `c : P → M` is differentiable at `p₀`, with `c p₀ = ι y₀` and
`c p` in the image of `ι` for `p` near `p₀`, then the range of the differential of `c` at `p₀`
lies in the range of the differential of `ι` at `y₀`
(`IsDiffImmersionAt.range_mfderiv_le_of_eventually_mem_range`).

The proof lifts `c` near `p₀` to a map `γ : P → N` with `ι ∘ γ = c` and `γ p₀ = y₀`. Since `ι`
is inducing, `γ` is continuous at `p₀`, so Tau Ceti's `HasMFDerivWithinAt.of_comp_of_leftInverse`
makes `γ` differentiable at `p₀`, and the chain rule for `c = ι ∘ γ` gives the inclusion. The
hypothesis that `ι` is inducing cannot be dropped: a figure-eight immersion of a line, with a curve
through the crossing point along the other branch, is a counterexample.

## Main results

* `IsDiffImmersionAt.range_mfderiv_le_of_eventually_mem_range`: the differential of a map whose
  values near a point lie in the image of an inducing immersion takes values in the range of the
  immersion's differential.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Chapters 4 and 5.
-/

public section

open Filter Set Topology
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {IN : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

namespace IsDiffImmersionAt

/-- **The differential of a map into the image of an immersion.** Let `ι : N → M` be an inducing
map that is an immersion at `y₀` in the sense of differentials. If `c : P → M` is differentiable at
`p₀`, with `c p₀ = ι y₀` and `c p` in the image of `ι` for every `p` near `p₀`, then the range of
the differential of `c` at `p₀` lies in the range of the differential of `ι` at `y₀`. -/
theorem range_mfderiv_le_of_eventually_mem_range {ι : N → M} {y₀ : N}
    (hι : IsDiffImmersionAt IN J ι y₀) (hιi : IsInducing ι) {c : P → M} {p₀ : P}
    (hc : MDifferentiableAt IP J c p₀) (hcy : c p₀ = ι y₀)
    (hmem : ∀ᶠ p in 𝓝 p₀, c p ∈ range ι) :
    LinearMap.range (mfderiv IP J c p₀ : EP →L[𝕜] F).toLinearMap ≤
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap := by
  classical
  -- A lift `γ` of `c` through `ι` near `p₀`, with `γ p₀ = y₀`.
  obtain ⟨γ, hγ₀, hγ⟩ : ∃ γ : P → N, γ p₀ = y₀ ∧ ∀ᶠ p in 𝓝 p₀, ι (γ p) = c p := by
    refine ⟨Function.update (fun p ↦ if h : c p ∈ range ι then h.choose else y₀) p₀ y₀,
      Function.update_self .., ?_⟩
    filter_upwards [hmem] with p hp
    rcases eq_or_ne p p₀ with rfl | hne
    · rw [Function.update_self, hcy]
    · simp only [Function.update_of_ne hne, hp, ↓reduceDIte]
      exact hp.choose_spec
  subst hγ₀
  -- `γ` is continuous at `p₀`, since `ι` is inducing.
  have hγc : ContinuousAt γ p₀ := by
    have hct := hc.continuousAt.tendsto
    rw [hcy] at hct
    rw [ContinuousAt, hιi.nhds_eq_comap, tendsto_comap_iff]
    exact hct.congr' (hγ.mono fun _ h ↦ h.symm)
  -- So `γ` is differentiable at `p₀`, by Tau Ceti's lifting lemma, and `c = ι ∘ γ` near `p₀`.
  obtain ⟨L, hL⟩ := isDiffImmersionAt_iff.1 hι
  have hcd : HasMFDerivAt IP J (ι ∘ γ) p₀ (mfderiv IP J c p₀) :=
    hc.hasMFDerivAt.congr_of_eventuallyEq hγ
  have hγd := (HasMFDerivWithinAt.of_comp_of_leftInverse
    hι.mdifferentiableAt.hasMFDerivAt.hasMFDerivWithinAt hγc.continuousWithinAt
    (hcd.hasMFDerivWithinAt (s := univ)) hL).hasMFDerivAt univ_mem
  -- By the chain rule, `dc v = dι (dγ v)`, where `dγ v = L (dc v)`.
  rintro _ ⟨v, rfl⟩
  exact ⟨L (mfderiv IP J c p₀ v), congrArg (· v)
    ((hι.mdifferentiableAt.hasMFDerivAt.comp p₀ hγd).mfderiv.symm.trans hcd.mfderiv)⟩

end IsDiffImmersionAt

end
