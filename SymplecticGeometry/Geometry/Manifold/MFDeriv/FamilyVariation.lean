/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Regularity of the variation field of a family of maps

For a family of maps `Φ t : M → N`, `t ∈ ℝ`, that is jointly `C^n` as a map `ℝ × M → N`, the
variation field `∂_t Φ(t₀, ·)` (Tau Ceti's `TauCeti.familyVariationField`) is a `C^m` section of
the tangent bundle of `N` along `Φ t₀` whenever `m + 1 ≤ n`. Tau Ceti's
`TauCeti.contMDiffAt_familyVariationField` gives the pointwise case `n = 2`, `m = 1`; this file
gives the global statement for every such pair, from Tau Ceti's
`ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_snd_apply`, the joint regularity of a partial
differential.

## Main results

* `TauCeti.contMDiff_familyVariationField`: the variation field of a jointly `C^n` family is `C^m`
  into the tangent bundle, for `m + 1 ≤ n`.
-/

public section

open Bundle Function TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {Φ : ℝ → M → N} {m n : WithTop ℕ∞}

/-- **The variation field of a `C^n` family is `C^m`.** If the family `Φ t : M → N` is jointly
`C^n` as a map `ℝ × M → N` and `m + 1 ≤ n`, then for every `t₀` its variation field
`∂_t Φ(t₀, ·)`, as a vector field along `Φ t₀`, is a `C^m` map into the tangent bundle of `N`. -/
theorem contMDiff_familyVariationField (hΦ : ContMDiff (𝓘(ℝ).prod I) J n (uncurry Φ))
    (hmn : m + 1 ≤ n) (t₀ : ℝ) :
    ContMDiff I J.tangent m
      (fun y ↦ (⟨Φ t₀ y, familyVariationField J Φ t₀ y⟩ : TangentBundle J N)) := by
  -- the partial derivative in the second factor of `(y, t) ↦ Φ t y` on the constant unit vector
  -- of `ℝ`, restricted to `t = t₀`
  have hf : ContMDiff (I.prod 𝓘(ℝ)) J n fun q : M × ℝ ↦ Φ q.2 q.1 :=
    hΦ.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hA : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ).tangent m
      (fun q : M × ℝ ↦ (TotalSpace.mk' ℝ q.2 (1 : ℝ) : TangentBundle 𝓘(ℝ) ℝ)) :=
    ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ ↦ (1 : ℝ))).2 contDiff_const).comp
      contMDiff_snd
  have h := (hf.contMDiffOn (s := Set.univ)).contMDiffOn_totalSpaceMk_mfderiv_snd_apply
    isOpen_univ hA.contMDiffOn hmn
  simp only [familyVariationField_apply, curveVelocity_apply]
  exact (contMDiffOn_univ.1 h).comp (contMDiff_id.prodMk contMDiff_const)

end TauCeti
