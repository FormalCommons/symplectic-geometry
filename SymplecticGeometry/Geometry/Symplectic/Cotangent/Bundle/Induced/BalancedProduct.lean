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
# The moment map of `G ×_K N`

Let `G` be a real Lie group, `K` a subgroup acting on a set `N`, and `f : N → 𝔤*` a
`K`-equivariant map. Tau Ceti's `TauCeti.CotangentBundle.balancedProductInducedMomentMap` is the
map `[g, n] ↦ Ad*_g (f n)` on the balanced product `G ×_K N`, the moment map of Tau Ceti's
descended form `TauCeti.CotangentBundle.balancedProductInducedForm`. This file states its
equivariance, which needs no smooth structure, and, for an `Ad`-invariant nondegenerate form `B`
on `𝔤`, derives from it and the `G`-invariance of the norm square of an equivariant map
(`TauCeti.momentNormSq_smul`) that the norm square of the moment map at `[g, n]` does not depend
on `g`.

## Main results

* `TauCeti.CotangentBundle.balancedProductInducedMomentMap_smul`: the moment map
  `[g, n] ↦ Ad*_g (f n)` is equivariant for `k • [g, n] = [k g, n]` and the coadjoint action, for
  any action of `K` on a set `N`. Its proof is the equivariance step of the proof of Tau Ceti's
  `TauCeti.CotangentBundle.isEquivariantMomentMap_balancedProductInducedForm`, stated apart.
* `TauCeti.CotangentBundle.dualForm_balancedProductInducedMomentMap_mk`: for `Ad`-invariant `B`,
  `B^∨ (μ [g, n]) (μ [g, n]) = B^∨ (f n) (f n)`, with `B^∨ = B.dualForm hB`.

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

end TauCeti.CotangentBundle

end
