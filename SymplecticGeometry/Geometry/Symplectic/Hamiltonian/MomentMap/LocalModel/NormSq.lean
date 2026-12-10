/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.LocalModel.MomentMap
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq
public import SymplecticGeometry.LinearAlgebra.Dual.PolynomialFunctions

import SymplecticGeometry.Geometry.Symplectic.Cotangent.Bundle.Induced.BalancedProduct

/-!
# The norm square of the local model's moment map

Let `D : SymplecticGeometry.LocalModelData K V A` be the data of the Marle–Guillemin–Sternberg
local model, with covectors `ν (η, v) = τ + ι𝔪 η + ι𝔥 (μ_V v)` on `A × V`
(`SymplecticGeometry.LocalModelData.covector`). Fix a nondegenerate bilinear form `B` on `𝔤` and
write `B^∨ = B.dualForm hB` for the form it induces on `𝔤*`.

For an `Ad`-invariant `B` and any induced space `G ×_K N` with moment map
`μ_Y [g, n] = Ad*_g (f n)` (`TauCeti.CotangentBundle.balancedProductInducedMomentMap`), the norm
square `B^∨ (μ_Y [g, n]) (μ_Y [g, n])` does not depend on `g`: it is `B^∨ (f n) (f n)`, by the
`G`-invariance of the norm square of an equivariant map (`TauCeti.momentNormSq_smul`). And for
any `B`, the function `p ↦ B^∨ (ν p) (ν p)` on `A × V` is a polynomial function
(`Module.polynomialFunctions`), and so a real polynomial in the coordinates of any finite basis
of `A × V`: `ν` is the sum of a constant, a linear map of `η` and the quadratic map `μ_V` of `v`,
and `B^∨` is bilinear. The same holds on Tau Ceti's fibre `𝔪* × V`, whose fibre moment map
`TauCeti.CotangentBundle.localModelMap` is `ν` read through `A ≃ 𝔪*`
(`SymplecticGeometry.LocalModelData.covectorCLM_eq_localModelMap`). Together, the norm square of
the moment map of Tau Ceti's local model `G ×_K (𝔪* × V)` is a polynomial in the fibre
coordinates.

## Main results

* `TauCeti.CotangentBundle.dualForm_balancedProductInducedMomentMap_mk`: for `Ad`-invariant `B`,
  `B^∨ (μ_Y [g, n]) (μ_Y [g, n]) = B^∨ (f n) (f n)`.
* `SymplecticGeometry.LocalModelData.dualForm_covector_mem_polynomialFunctions`: the function
  `p ↦ B^∨ (ν p) (ν p)` lies in `Module.polynomialFunctions ℝ (A × V)`.
* `SymplecticGeometry.LocalModelData.dualForm_localModelMap_mem_polynomialFunctions`: the same
  for Tau Ceti's fibre moment map on `𝔪* × V`.
* `SymplecticGeometry.LocalModelData.exists_mvPolynomial_eval_eq_dualForm_covector`:
  `p ↦ B^∨ (ν p) (ν p)` is a polynomial in the coordinates of any finite basis of `A × V`.

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. 51 (2005),
  117–127, for the route through the local model.
* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
-/

public section

open TauCeti TauCeti.Lie TauCeti.CotangentBundle
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {K : Subgroup G}
  {N : Type*} [MulAction K N] {f : N → E →L[ℝ] ℝ}
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} (hB : B.Nondegenerate)

/-- For an `Ad`-invariant nondegenerate form `B` on `𝔤`, the norm square of the moment map
`μ_Y [g, n] = Ad*_g (f n)` of the induced space `G ×_K N` at `[g, n]` is that of `f n`:
`B^∨ (μ_Y [g, n]) (μ_Y [g, n]) = B^∨ (f n) (f n)`, with `B^∨ = B.dualForm hB`. -/
theorem dualForm_balancedProductInducedMomentMap_mk
    (hfK : ∀ (k : K) (n : N), f (k • n) = f n ∘L adjointContinuousLinearMap (I := I) (k : G)⁻¹)
    (hBG : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) (g : G) (n : N) :
    B.dualForm hB
        (balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) n))
        (balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) n)) =
      B.dualForm hB (f n : E →ₗ[ℝ] ℝ) (f n : E →ₗ[ℝ] ℝ) := by
  have h := momentNormSq_smul (ρ := adjointRepresentation ℝ I G)
    (by simpa only [coadjointRepresentation_def] using balancedProductInducedMomentMap_smul hfK)
    (hBG.toDual_symm_dual_apply hB) g (BalancedProduct.mk K (K.toRightTranslation 1) n)
  rw [BalancedProduct.smul_mk_toRightTranslation, mul_one,
    SymplecticGeometry.momentNormSq_toDual_symm_eq_dualForm,
    SymplecticGeometry.momentNormSq_toDual_symm_eq_dualForm,
    balancedProductInducedMomentMap_mk (g := 1), map_one] at h
  exact h

end TauCeti.CotangentBundle

namespace SymplecticGeometry

namespace LocalModelData

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Subgroup G} [IsClosed (K : Set G)] [CompactSpace K] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (D : LocalModelData (I := I) K (F := F) V A)
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} (hB : B.Nondegenerate)


/-- The composite of the covectors `ν = D.covector` of the local model with any linear functional
on `𝔤*` is a polynomial function on `A × V`: it is the sum of a constant, a linear functional
and a quadratic form. -/
theorem apply_covector_mem_polynomialFunctions
    (ℓ : Module.Dual ℝ (Module.Dual ℝ (GroupLieAlgebra I G))) :
    (fun p ↦ ℓ (D.covector p)) ∈ Module.polynomialFunctions ℝ (A × V) := by
  -- `ν (η, v) = τ + ι𝔪 η + ι𝔥 (μ_V v)`, with `μ_V v = ½ (polarization of μ_V) v v`.
  have hν : (fun p ↦ ℓ (D.covector p)) = (algebraMap ℝ (A × V → ℝ) (ℓ D.τ) +
      ⇑(ℓ ∘ₗ D.ι𝔪 ∘ₗ LinearMap.fst ℝ A V)) +
        (1 / 2 : ℝ) • fun p ↦ ((D.σ.linearMomentMapCompPolar D.ρ).compr₂ (ℓ ∘ₗ D.ι𝔥))
          (LinearMap.snd ℝ A V p) (LinearMap.snd ℝ A V p) := by
    ext ⟨η, v⟩
    simp only [covector_def, momentMap_def, map_add, Pi.add_apply, Pi.smul_apply,
      Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.compr₂_apply,
      SymplecticForm.linearMomentMapCompPolar_self, map_smul, smul_eq_mul]
    ring
  have hsnd (ℓ' : Module.Dual ℝ V) :
      (fun p ↦ ℓ' (LinearMap.snd ℝ A V p)) ∈ Module.polynomialFunctions ℝ (A × V) :=
    Module.comp_linearMap_mem_polynomialFunctions _ (Module.linearMap_mem_polynomialFunctions ℓ')
  rw [hν]
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Module.linearMap_mem_polynomialFunctions _))
    (Subalgebra.smul_mem _ (Module.bilin_apply_mem_polynomialFunctions _ hsnd hsnd) _)

/-- For a nondegenerate form `B` on `𝔤`, the function `p ↦ B^∨ (ν p) (ν p)` on `A × V`, with
`ν = D.covector` and `B^∨ = B.dualForm hB`, is a polynomial function on `A × V`. -/
theorem dualForm_covector_mem_polynomialFunctions :
    (fun p ↦ B.dualForm hB (D.covector p) (D.covector p)) ∈
      Module.polynomialFunctions ℝ (A × V) :=
  Module.bilin_apply_mem_polynomialFunctions _ D.apply_covector_mem_polynomialFunctions
    D.apply_covector_mem_polynomialFunctions

/-- For a nondegenerate form `B` on `𝔤`, the function `z ↦ B^∨ (f z) (f z)` on Tau Ceti's fibre
`𝔪* × V`, for its fibre moment map `f = TauCeti.CotangentBundle.localModelMap σ τ proj𝔪 proj𝔨`
of the data and `B^∨ = B.dualForm hB`, is a polynomial function on `𝔪* × V`. -/
theorem dualForm_localModelMap_mem_polynomialFunctions :
    letI := D.repDistribMulAction
    haveI := D.smulCommClass_repDistribMulAction
    haveI := D.contMDiffSMul_repDistribMulAction
    (fun z : StrongDual ℝ D.𝔪E × V ↦ B.dualForm hB
      (localModelMap D.σ ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ) D.τ)
        D.proj𝔪 D.proj𝔨 z : E →ₗ[ℝ] ℝ)
      (localModelMap D.σ ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ) D.τ)
        D.proj𝔪 D.proj𝔨 z : E →ₗ[ℝ] ℝ)) ∈
      Module.polynomialFunctions ℝ (StrongDual ℝ D.𝔪E × V) := by
  let := D.repDistribMulAction
  have := D.smulCommClass_repDistribMulAction
  have := D.contMDiffSMul_repDistribMulAction
  -- On `𝔪* × V` the fibre moment map is the covector `D.covector`, read through `A ≃ 𝔪*`.
  convert Module.comp_linearMap_mem_polynomialFunctions
    (D.equivStrongDual𝔪.symm.toLinearEquiv.toLinearMap.prodMap LinearMap.id)
    (D.dualForm_covector_mem_polynomialFunctions hB) using 1
  funext z
  rw [Function.comp_apply, ← toLinearMap_covectorCLM, covectorCLM_eq_localModelMap]
  simp

/-- For a nondegenerate form `B` on `𝔤` and any finite basis `b` of `A × V`, there is a real
polynomial `P` in the coordinates of `b` with `P (b.equivFun p) = B^∨ (ν p) (ν p)` for every
`p`, where `ν = D.covector` and `B^∨ = B.dualForm hB`. With
`TauCeti.CotangentBundle.dualForm_balancedProductInducedMomentMap_mk`, the norm square
of the moment map of the local model is this polynomial in the fibre coordinates. -/
theorem exists_mvPolynomial_eval_eq_dualForm_covector {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (A × V)) :
    ∃ P : MvPolynomial ι ℝ, ∀ p, MvPolynomial.eval (b.equivFun p) P =
      B.dualForm hB (D.covector p) (D.covector p) :=
  b.mem_polynomialFunctions_iff.1 (D.dualForm_covector_mem_polynomialFunctions hB)

end LocalModelData

end SymplecticGeometry

end
