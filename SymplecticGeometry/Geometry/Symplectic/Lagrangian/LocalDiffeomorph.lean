/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.Opens
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Bundle
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.ThomPairMap
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Lagrangian.Opens

/-!
# Symplectic submanifolds under local symplectomorphisms

A local diffeomorphism `k : M → M₂` that pulls a nondegenerate two-form `σ₂` back to `σ` is a
symplectomorphism on every tangent space. So a differentiable map `f : N → M` has symplectic
tangent images for `σ` exactly when `k ∘ f` has them for `σ₂`. This extends Tau Ceti's
`hasSymplecticTangentImages_diffeomorph_comp_iff`, for a diffeomorphism `k`, to local
diffeomorphisms such as the inclusion of an open subset or of a piece of a glued manifold, and
follows its proof and that of `IsNondegenerate.symplecticFormAt_transport`. Unlike there, `f` must
be differentiable: a local diffeomorphism that is not injective can make a map that is not
differentiable smooth.

For embeddings `f' : Z → X'` and `f : Z → X` with symplectic tangent images and a map `v` with
`v ∘ f' = f` whose derivative is invertible along `f'` and carries one form to the other, the
identification `TauCeti.SmoothEmbedding.normalSpaceEquivOfTriangle` of their normal spaces carries one
normal symplectic form to the other: this is Tau Ceti's `symplecticNormalForm_normalMap` read
through `normalSpaceEquiv_toContinuousLinearMap`.

An embedding `f : N → M` followed by a diffeomorphism `ψ : M ≃ M'` onto a manifold on another
model (`TauCeti.SmoothEmbedding.transDiffeomorphOfBoundaryless`) has symplectic tangent images for
a nondegenerate two-form `σ'` on `M'` exactly when `f` has them for `σ = ψ^* σ'`. The same
holds, for one and the same two-form, when `f : M → X` is instead precomposed with a
diffeomorphism `e : M' ≃ M` from a manifold on another model
(`TauCeti.SmoothEmbedding.compDiffeomorphOfBoundaryless`).

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectomorphism_mfderiv_of_isLocalDiffeomorph`: the
  differential of such a `k` at a point is a linear symplectomorphism.
* `TauCeti.SmoothTwoForm.IsNondegenerate.hasSymplecticTangentImages_comp_iff_of_isLocalDiffeomorph`:
  the transport of symplectic tangent images, and
  `TauCeti.SmoothTwoForm.IsNondegenerate.hasSymplecticTangentImages_codRestrict_iff`, the case of
  an embedding into an open subset.
* `TauCeti.SmoothEmbedding.symplecticNormalForm_normalSpaceEquivOfTriangle`: the normal symplectic
  forms of a commuting triangle of embeddings.
* `TauCeti.SmoothEmbedding.hasSymplecticTangentImages_transDiffeomorphOfBoundaryless_iff`: the
  symplectic tangent images of an embedding moved along a diffeomorphism.
* `TauCeti.SmoothEmbedding.hasSymplecticTangentImages_compDiffeomorphOfBoundaryless_iff`: the
  symplectic tangent images of an embedding reparametrised by a diffeomorphism of its source.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.1
-/

public section

open Manifold TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂]
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {σ₂ : SmoothTwoForm I₂ M₂}
  (hσ₂ : σ₂.IsNondegenerate) {k : M → M₂}

/-- The differential at `y` of a local diffeomorphism `k` pulling `σ₂` back to `σ` is a linear
symplectomorphism from the tangent-space symplectic form of `σ` at `y` to that of `σ₂` at
`k y`. -/
theorem isSymplectomorphism_mfderiv_of_isLocalDiffeomorph (hk : IsLocalDiffeomorph I I₂ ∞ k)
    (hkσ : SmoothForm.mpullback k hk.contMDiff σ₂ = σ) (y : M) :
    SymplecticForm.IsSymplectomorphism (hσ.symplecticFormAt y) (hσ₂.symplecticFormAt (k y))
      (hk.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv := by
  rw [SymplecticForm.isSymplectomorphism_iff]
  intro v w
  rw [IsNondegenerate.symplecticFormAt_apply, IsNondegenerate.symplecticFormAt_apply, ← hkσ,
    SmoothForm.eval₂_mpullback, ContinuousLinearEquiv.coe_toLinearEquiv,
    ← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe]

variable {hσ hσ₂}

/-- **Transport by local symplectomorphisms.** If a local diffeomorphism `k` pulls `σ₂` back to
`σ`, a differentiable map `f` has symplectic tangent images for `σ` exactly when `k ∘ f` has
symplectic tangent images for `σ₂`. -/
theorem hasSymplecticTangentImages_comp_iff_of_isLocalDiffeomorph
    (hk : IsLocalDiffeomorph I I₂ ∞ k) (hkσ : SmoothForm.mpullback k hk.contMDiff σ₂ = σ)
    {f : N → M} (hf : MDifferentiable J I f) :
    hσ₂.HasSymplecticTangentImages J (k ∘ f) ↔ hσ.HasSymplecticTangentImages J f := by
  rw [hasSymplecticTangentImages_iff_forall, hasSymplecticTangentImages_iff_forall]
  refine forall_congr' fun x ↦ ?_
  have he := isSymplectomorphism_mfderiv_of_isLocalDiffeomorph hσ hσ₂ hk hkσ (f x)
  rw [SymplecticForm.isSymplectomorphism_iff_transport_eq] at he
  rw [Function.comp_apply, ← he, mfderiv_comp x ((hk (f x)).mdifferentiableAt (by simp)) (hf x),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    ← SymplecticForm.isSymplectic_map_transport_iff (e := (hk.mfderivToContinuousLinearEquiv
      (by simp) (f x)).toLinearEquiv)]
  congr!
  ext v
  rw [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe]

/-- An embedding whose image lies in an open subset `U` has symplectic tangent images, as an
embedding into `U`, for the restriction of `σ` to `U` exactly when it has them for `σ`. -/
theorem hasSymplecticTangentImages_codRestrict_iff (f : SmoothEmbedding J I ∞ N M)
    (U : Opens M) (h : ∀ x, f x ∈ U) :
    (hσ.mpullback_subtype_val U).HasSymplecticTangentImages J (f.codRestrict U h) ↔
      hσ.HasSymplecticTangentImages J f := by
  rw [← hasSymplecticTangentImages_subtype_val_comp_iff, SmoothEmbedding.val_comp_codRestrict]

end TauCeti.SmoothTwoForm.IsNondegenerate


namespace TauCeti.SmoothEmbedding

variable {E V V' H G G' Z X X' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ V G} {J' : ModelWithCorners ℝ V' G'}
  [TopologicalSpace Z] [ChartedSpace H Z] [TopologicalSpace X] [ChartedSpace G X]
  [IsManifold J ∞ X] [TopologicalSpace X'] [ChartedSpace G' X'] [IsManifold J' ∞ X']
  {n m : ℕ∞ω} {σ : SmoothTwoForm J X} {hσ : σ.IsNondegenerate} {σ' : SmoothTwoForm J' X'}
  {hσ' : σ'.IsNondegenerate} {v : X' → X}

/-- **Normal symplectic forms of a commuting triangle.** Let `f' : Z → X'` and `f : Z → X` be
embeddings with symplectic tangent images and `v : X' → X` a map with `v ∘ f' = f`, with
invertible derivative at each point `f' x`, whose derivative at `f' x` carries `σ` to `σ'`.
Then the identification `normalSpaceEquivOfTriangle` of the normal spaces of `f'` and `f` at `x`
carries the normal symplectic form of `f'` to that of `f`. -/
theorem symplecticNormalForm_normalSpaceEquivOfTriangle (f' : SmoothEmbedding I J' n Z X')
    (f : SmoothEmbedding I J m Z X) (hf' : hσ'.HasSymplecticTangentImages I f')
    (hf : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m ≠ 0)
    (hv : ∀ x, (mfderiv J' J v (f' x)).IsInvertible) (h : v ∘ f' = f) (x : Z)
    (hvσ : ∀ a b, SmoothBundleForm.eval₂ σ (v (f' x)) (mfderiv J' J v (f' x) a)
      (mfderiv J' J v (f' x) b) = SmoothBundleForm.eval₂ σ' (f' x) a b)
    (a b : f'.isImmersion.NormalSpace x hn) :
    f.symplecticNormalForm hf x hm (f'.normalSpaceEquivOfTriangle f hn hm hv h x a)
        (f'.normalSpaceEquivOfTriangle f hn hm hv h x b) =
      f'.symplecticNormalForm hf' x hn a b := by
  rw [normalSpaceEquivOfTriangle_def, ← ContinuousLinearEquiv.coe_coe,
    normalSpaceEquiv_toContinuousLinearMap]
  exact f'.symplecticNormalForm_normalMap f hf' hf hn hm _
    (mdifferentiableAt_of_isInvertible_mfderiv (hv x)) hvσ
    (by rw [mfderiv_id]; exact Function.surjective_id) a b

section TransDiffeomorphOfBoundaryless

variable {E E' E'' H H' H'' N M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {J : ModelWithCorners ℝ E H} {I : ModelWithCorners ℝ E' H'} {I' : ModelWithCorners ℝ E'' H''}
  [J.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H'' M'] [IsManifold I' ∞ M']

/-- An embedding `f` followed by a diffeomorphism `ψ` that pulls a nondegenerate two-form `σ'`
back to `σ` has symplectic tangent images for `σ'` exactly when `f` has them for `σ`: Tau Ceti's
`hasSymplecticTangentImages_diffeomorph_comp_iff`, for the bundled embedding. -/
theorem hasSymplecticTangentImages_transDiffeomorphOfBoundaryless_iff
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {σ' : SmoothTwoForm I' M'}
    {hσ' : σ'.IsNondegenerate} (f : SmoothEmbedding J I ∞ N M) (ψ : M ≃ₘ⟮I, I'⟯ M')
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ' = σ) :
    hσ'.HasSymplecticTangentImages J (f.transDiffeomorphOfBoundaryless ψ (by simp)) ↔
      hσ.HasSymplecticTangentImages J f := by
  rw [coe_transDiffeomorphOfBoundaryless]
  exact SmoothTwoForm.IsNondegenerate.hasSymplecticTangentImages_diffeomorph_comp_iff ψ hψ

end TransDiffeomorphOfBoundaryless

section CompDiffeomorphOfBoundaryless

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {E'' H'' M' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless]
  [TopologicalSpace M'] [ChartedSpace H'' M']
  {n : ℕ∞ω} [IsManifold I n X] [IsManifold I'' n M']
  {σ : SmoothTwoForm I X} {hσ : σ.IsNondegenerate}

/-- The reparametrised embedding `f.compDiffeomorphOfBoundaryless e h1` has symplectic tangent
images for a nondegenerate two-form `σ` on `X` exactly when `f` has: Tau Ceti's
`hasSymplecticTangentImages_comp_diffeomorph_iff`, for the bundled embedding. -/
theorem hasSymplecticTangentImages_compDiffeomorphOfBoundaryless_iff
    (f : SmoothEmbedding I' I n M X) (e : M' ≃ₘ^n⟮I'', I'⟯ M) (h1 : 1 ≤ n) :
    hσ.HasSymplecticTangentImages I'' (f.compDiffeomorphOfBoundaryless e h1) ↔
      hσ.HasSymplecticTangentImages I' f := by
  rw [coe_compDiffeomorphOfBoundaryless]
  exact hσ.hasSymplecticTangentImages_comp_diffeomorph_iff e
    (ENat.one_le_iff_ne_zero_withTop.1 h1)

end CompDiffeomorphOfBoundaryless

end TauCeti.SmoothEmbedding

end
