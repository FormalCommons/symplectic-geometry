/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.BalancedProduct
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Form
public import TauCeti.RepresentationTheory.InvariantForm

import SymplecticGeometry.Geometry.Lie.Subgroup.BalancedProduct
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq

/-!
# The induced form on `G ×_K N`, read on `G × N`

Let `G` be a real Lie group, `K` a closed subgroup acting on a manifold `N` with a two-form `σ`,
and `f : N → 𝔤*` a `K`-equivariant map whose restriction to the Lie algebra of `K` is a moment
map. Tau Ceti's `TauCeti.CotangentBundle.balancedProductInducedForm` is the descent of the induced
form `-d⟨f, θ⟩ + pr_N^* σ` to the balanced product `G ×_K N`, and Tau Ceti states its pullback
along the quotient map from `K.RightTranslation × N`. This file states it along the projection
`(g, n) ↦ [g, n]` from `G × N` itself, and the equivariance of Tau Ceti's moment map
`TauCeti.CotangentBundle.balancedProductInducedMomentMap`, which needs no smooth structure. For an
`Ad`-invariant nondegenerate form `B` on `𝔤`, this equivariance and the `G`-invariance of the norm
square of an equivariant map (`TauCeti.momentNormSq_smul`) make the norm square of the moment map
at `[g, n]` independent of `g`.

## Main results

* `TauCeti.CotangentBundle.balancedProductInducedMomentMap_smul`: the moment map
  `[g, n] ↦ Ad*_g (f n)` is equivariant for `k • [g, n] = [k g, n]` and the coadjoint action, for
  any action of `K` on a set `N`. Its proof is the equivariance step of the proof of Tau Ceti's
  `TauCeti.CotangentBundle.isEquivariantMomentMap_balancedProductInducedForm`, stated apart.
* `TauCeti.CotangentBundle.dualForm_balancedProductInducedMomentMap_mk`: for `Ad`-invariant `B`,
  `B^∨ (μ [g, n]) (μ [g, n]) = B^∨ (f n) (f n)`, with `B^∨ = B.dualForm hB`.
* `TauCeti.CotangentBundle.mpullback_mk_balancedProductInducedForm`: the induced form on
  `G ×_K N` pulls back to `TauCeti.CotangentBundle.inducedForm` along `G × N → G ×_K N`.
* `TauCeti.CotangentBundle.eval₂_balancedProductInducedForm_mfderiv_mk`: its values on images of
  tangent vectors of `G × N` are those of the induced form.

## References

* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
-/

public section

open TauCeti.Manifold
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {K : Subgroup G}

/-- **Equivariance of the moment map of `G ×_K N`.** For the action `k • [g, n] = [k g, n]` of `G`
on `G ×_K N` and the coadjoint action, `μ (k • y) = Ad*_k (μ y)` for the map
`μ [g, n] = Ad*_g (f n)`. Unlike
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_smul`, this needs no smooth structure on `N`. -/
theorem balancedProductInducedMomentMap_smul {N : Type*} [MulAction K N] {f : N → E →L[ℝ] ℝ}
    (hfK : ∀ (k : K) (n : N), f (k • n) = f n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
    (k : G) (y : BalancedProduct K K.RightTranslation N) :
    balancedProductInducedMomentMap G hfK (k • y) =
      Lie.coadjointRepresentation ℝ I G k (balancedProductInducedMomentMap G hfK y) := by
  induction y using BalancedProduct.induction_on_toRightTranslation with
  | h g n =>
    rw [BalancedProduct.smul_mk_toRightTranslation, balancedProductInducedMomentMap_mk,
      balancedProductInducedMomentMap_mk, map_mul]
    exact mul_apply_eq_comp _ _ _

/-- For an `Ad`-invariant nondegenerate form `B` on `𝔤`, the norm square of the moment map
`μ [g, n] = Ad*_g (f n)` of `G ×_K N` at `[g, n]` is that of `f n`:
`B^∨ (μ [g, n]) (μ [g, n]) = B^∨ (f n) (f n)`, with `B^∨ = B.dualForm hB`. -/
theorem dualForm_balancedProductInducedMomentMap_mk [FiniteDimensional ℝ E] {N : Type*}
    [MulAction K N] {f : N → E →L[ℝ] ℝ}
    (hfK : ∀ (k : K) (n : N), f (k • n) = f n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} (hB : B.Nondegenerate)
    (hBG : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ I G) B) (g : G) (n : N) :
    B.dualForm hB
        (balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) n))
        (balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) n)) =
      B.dualForm hB (f n : E →ₗ[ℝ] ℝ) (f n : E →ₗ[ℝ] ℝ) := by
  have h := momentNormSq_smul (ρ := Lie.adjointRepresentation ℝ I G)
    (by simpa only [Lie.coadjointRepresentation_def] using
      balancedProductInducedMomentMap_smul hfK)
    (hBG.toDual_symm_dual_apply hB) g (BalancedProduct.mk K (K.toRightTranslation 1) n)
  rw [BalancedProduct.smul_mk_toRightTranslation, mul_one,
    SymplecticGeometry.momentNormSq_toDual_symm_eq_dualForm,
    SymplecticGeometry.momentNormSq_toDual_symm_eq_dualForm,
    balancedProductInducedMomentMap_mk (g := 1), map_one] at h
  exact h

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsClosed (K : Set G)]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [MulAction K N] [ContMDiffSMul 𝓘(ℝ, F) IN ∞ K N]
  {σ : SmoothTwoForm IN N} {f : N → E →L[ℝ] ℝ} {hf : ContMDiff IN 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f}
  {hfK : ∀ (k : K) (n : N), f (k • n) = f n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun n : N ↦ k • n)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) σ = σ}
  {hμ : σ.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K IN N)
    fun n ↦ (f n : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}

/-- **The induced form on `G ×_K N` pulls back to the induced form on `G × N`** along the
projection `(g, n) ↦ [g, n]`: its pullback is `-d⟨f, θ⟩ + pr_N^* σ`. -/
@[simp]
theorem mpullback_mk_balancedProductInducedForm :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ∀ hπ : ContMDiff (I.prod IN) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN)) ∞
      (fun p : G × N ↦ BalancedProduct.mk K (K.toRightTranslation p.1) p.2),
    SmoothForm.mpullback _ hπ (balancedProductInducedForm I G σ hf hfK hσK hμ) =
      inducedForm I G σ hf := by
  let := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  rw [BalancedProduct.mk_toRightTranslation_eq_quotientMk_comp]
  intro _
  let T := (Subgroup.RightTranslation.toRightTranslationDiffeomorph I K ∞).prodCongr
    (Diffeomorph.refl IN N ∞)
  have h := SmoothForm.mpullback_mpullback_symm T (inducedForm I G σ hf)
  simp only [T, Diffeomorph.prodCongr_symm, Diffeomorph.coe_prodCongr, Diffeomorph.symm_refl,
    Subgroup.RightTranslation.coe_toRightTranslationDiffeomorph,
    Subgroup.RightTranslation.coe_toRightTranslationDiffeomorph_symm, Diffeomorph.coe_refl] at h
  rw [← SmoothForm.mpullback_mpullback _ _ _
    (BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := N) (I := I)
      (IZ := IN) (F := F)).contMDiff, mpullback_quotientMk_balancedProductInducedForm]
  exact h

/-- **The induced form on `G ×_K N` on images of tangent vectors of `G × N`.** For the projection
`π : G × N → G ×_K N`, `(g, n) ↦ [g, n]`, it takes the values of the induced form on `G × N`:
`ω_(π x)(dπ u, dπ w) = (-d⟨f, θ⟩ + pr_N^* σ)_x(u, w)`. -/
theorem eval₂_balancedProductInducedForm_mfderiv_mk (x : G × N)
    (u w : TangentSpace (I.prod IN) x) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    SmoothBundleForm.eval₂ (balancedProductInducedForm I G σ hf hfK hσK hμ)
        (BalancedProduct.mk K (K.toRightTranslation x.1) x.2)
        (mfderiv (I.prod IN) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
          (fun p : G × N ↦ BalancedProduct.mk K (K.toRightTranslation p.1) p.2) x u)
        (mfderiv (I.prod IN) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
          (fun p : G × N ↦ BalancedProduct.mk K (K.toRightTranslation p.1) p.2) x w) =
      SmoothBundleForm.eval₂ (inducedForm I G σ hf) x u w := by
  let := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have hπ := (BalancedProduct.isSubmersion_mk_toRightTranslation (K := K) (Z := N) (I := I)
    (IZ := IN) (F := F)).contMDiff
  rw [← SmoothForm.eval₂_mpullback _ hπ, mpullback_mk_balancedProductInducedForm hπ]

end TauCeti.CotangentBundle

end
