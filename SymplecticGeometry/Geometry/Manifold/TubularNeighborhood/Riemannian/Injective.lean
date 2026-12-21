/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import SymplecticGeometry.Data.ENat.Basic

/-!
# A smooth injective map of the whole normal bundle

Let `f : M → N` be a smooth embedding between boundaryless manifolds, `N` Hausdorff and second
countable, with normal bundle `ν`. This file gives a smooth map `T : ν → N`, injective on all of
`ν`, equal to `f` on the zero section, whose normal derivative
`f.normalFiberDeriv ENat.coe_top_ne_zero hdim T x` (the normal class of its differential at `0_x`
on vertical vectors) is `c x` times the identity, for a function `c > 0`
(`TauCeti.SmoothEmbedding.exists_contMDiff_injective_normalBundle`).

The map is Tau Ceti's tubular diffeomorphism of `ν` onto an open subset of `N`
(`TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_subset`), followed by the inclusion of
that subset; Tau Ceti's theorem also gives its value on the zero section and its differential
there. This file restates that result in the library's form, through
`TauCeti.SmoothEmbedding.normalFiberDeriv`.

## Main results

* `TauCeti.SmoothEmbedding.exists_contMDiff_injective_normalBundle`: a smooth injective
  `T : ν → N` with `T (0_x) = f x`, whose normal derivative at each `x` is a positive multiple of
  the identity.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 4.
-/

public section

noncomputable section

open Bundle Function Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]
  {V G N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth embedding `f` extends to a smooth map `T` of its normal bundle into the target,
injective on the whole bundle and equal to `f` on the zero section, whose normal derivative
`f.normalFiberDeriv ENat.coe_top_ne_zero hdim T x` sends `v` to `c x • v`, where `c x > 0`. -/
theorem exists_contMDiff_injective_normalBundle (f : SmoothEmbedding I J ∞ M N)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) :
    letI := f.normalSpaceFiberBundle ENat.coe_top_ne_zero hdim
    letI := f.normalSpaceVectorBundle ENat.coe_top_ne_zero hdim
    ∃ T : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x
        ENat.coe_top_ne_zero) → N,
      ContMDiff (I.prod 𝓘(ℝ, P)) J ∞ T ∧ Injective T ∧
      (∀ x, T (zeroSection P _ x) = f x) ∧
      ∃ c : M → ℝ, (∀ x, 0 < c x) ∧
        ∀ x (v : f.isImmersion.NormalSpace x ENat.coe_top_ne_zero),
        f.normalFiberDeriv ENat.coe_top_ne_zero hdim T x v = c x • v := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := ENat.coe_top_ne_zero
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  obtain ⟨W, -, Φ, hΦ0, c, hc, hΦd⟩ :=
    f.exists_diffeomorph_normalBundle_subset (P := P) hdim isOpen_univ (subset_univ _)
  refine ⟨fun p ↦ (Φ p : N), contMDiff_subtypeVal.comp Φ.contMDiff,
    Subtype.val_injective.comp Φ.injective, hΦ0, c, hc, fun x v ↦ ?_⟩
  rw [normalFiberDeriv_apply]
  exact (Manifold.IsImmersion.normalClassL_apply _ _ _ _).trans (hΦd x v)

end TauCeti.SmoothEmbedding
