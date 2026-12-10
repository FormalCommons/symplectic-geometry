/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Model
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Form
public import SymplecticGeometry.LinearAlgebra.Dual.PolynomialFunctions

/-!
# The fibre form and the fibre moment map of the local model

This file adds two facts about Tau Ceti's local model `G ×_K (𝔪* × V)`.

Tau Ceti's `TauCeti.CotangentBundle.localModelForm 𝔪 ω` is the pullback `pr_V^* ω` of a symplectic
form `ω` on `V` to the fibre `𝔪* × V`. Its body is not exposed outside Tau Ceti's file, and Tau
Ceti states no lemma for it. This file adds that lemma,
`TauCeti.CotangentBundle.localModelForm_def`, so that pullbacks of the fibre form along maps whose
second component is that of their argument can be computed by
`TauCeti.SmoothForm.mpullback_mpullback_of_comp_eq`. It is proved from the values
`TauCeti.CotangentBundle.eval₂_localModelForm` of the form.

The fibre moment map is `f (a, v) = ν + a ∘ P + μ_V(v) ∘ R`
(`TauCeti.CotangentBundle.localModelMap`), where `μ_V(v)(κ) = ½ ω(κ_V v, v)` is quadratic in `v`.
This file records that `f` is polynomial: its composite with any linear functional on `𝔤*` is a
polynomial function on `𝔪* × V` (`Module.polynomialFunctions`), and so is `z ↦ B^∨ (f z) (f z)`
for a nondegenerate bilinear form `B` on `𝔤` and the form `B^∨ = B.dualForm hB` it induces on
`𝔤*`.

## Main results

* `TauCeti.CotangentBundle.localModelForm_def`: `localModelForm 𝔪 ω = pr_V^* ω`.
* `TauCeti.CotangentBundle.apply_localModelMap_mem_polynomialFunctions`: `z ↦ ℓ (f z)` is a
  polynomial function for every `ℓ : (𝔤*)*`.
* `TauCeti.CotangentBundle.dualForm_localModelMap_mem_polynomialFunctions`:
  `z ↦ B^∨ (f z) (f z)` is a polynomial function.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  (ωV : SymplecticForm V) (ν : E →L[ℝ] ℝ) (P : E →L[ℝ] 𝔪)
  (R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K)

/-- The composite of the fibre moment map `f (a, v) = ν + a ∘ P + μ_V(v) ∘ R` of the local model
with any linear functional `ℓ` on `𝔤*` is a polynomial function on `𝔪* × V`: it is the sum of a
constant, a linear functional and a quadratic form. -/
theorem apply_localModelMap_mem_polynomialFunctions (ℓ : Module.Dual ℝ (Module.Dual ℝ E)) :
    (fun z ↦ ℓ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ)) ∈
      Module.polynomialFunctions ℝ (StrongDual ℝ 𝔪 × V) := by
  -- On a finite-dimensional space, `ℓ` is the evaluation at some `ξ ∈ 𝔤`.
  set ξ := (Module.evalEquiv ℝ E).symm ℓ
  have hℓ (φ : Module.Dual ℝ E) : ℓ φ = φ ξ :=
    (Module.apply_evalEquiv_symm_apply (f := φ) (g := ℓ)).symm
  let a : Module.Dual ℝ (StrongDual ℝ 𝔪 × V) :=
    (ContinuousLinearMap.apply ℝ ℝ (P ξ)).toLinearMap ∘ₗ LinearMap.fst ℝ _ V
  let β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    ωV.toBilinForm.comp (fundamentalLinearMap 𝓘(ℝ, F) K V (R ξ)) LinearMap.id
  have hf : (fun z ↦ ℓ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ)) =
      (algebraMap ℝ _ (ν ξ) + ⇑a) + (1 / 2 : ℝ) •
        fun z : StrongDual ℝ 𝔪 × V ↦ β (LinearMap.snd ℝ _ V z) (LinearMap.snd ℝ _ V z) := by
    ext z
    simp [hℓ, a, β, div_eq_inv_mul]
  have hsnd (ℓ' : Module.Dual ℝ V) : (fun z : StrongDual ℝ 𝔪 × V ↦ ℓ' (LinearMap.snd ℝ _ V z)) ∈
      Module.polynomialFunctions ℝ (StrongDual ℝ 𝔪 × V) :=
    Module.comp_linearMap_mem_polynomialFunctions _ (Module.linearMap_mem_polynomialFunctions ℓ')
  rw [hf]
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Module.linearMap_mem_polynomialFunctions a))
    (Subalgebra.smul_mem _ (Module.bilin_apply_mem_polynomialFunctions β hsnd hsnd) _)

/-- For a nondegenerate bilinear form `B` on `𝔤`, the function `z ↦ B^∨ (f z) (f z)` on `𝔪* × V`,
for the fibre moment map `f` of the local model and `B^∨ = B.dualForm hB`, is a polynomial
function. -/
theorem dualForm_localModelMap_mem_polynomialFunctions
    {B : LinearMap.BilinForm ℝ E} (hB : B.Nondegenerate) :
    (fun z ↦ B.dualForm hB (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ)
      (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ)) ∈
      Module.polynomialFunctions ℝ (StrongDual ℝ 𝔪 × V) :=
  Module.bilin_apply_mem_polynomialFunctions _
    (apply_localModelMap_mem_polynomialFunctions ωV ν P R)
    (apply_localModelMap_mem_polynomialFunctions ωV ν P R)

section localModelForm

variable (𝔪 : Type*) [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ωV : SymplecticForm V)

/-- The fibre form `localModelForm 𝔪 ω` of the local model is the pullback of the constant form
`ω` on `V` along the second projection `𝔪* × V → V`. -/
theorem localModelForm_def :
    localModelForm 𝔪 ωV = SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff ωV.constSmooth := by
  refine SmoothBundleForm.ext_eval₂ fun p u w ↦ ?_
  rw [eval₂_localModelForm, SmoothForm.eval₂_mpullback]
  -- `Prod.snd` is the continuous linear map `ContinuousLinearMap.snd`, by definition.
  exact (ωV.eval₂_constSmooth_mfderiv_continuousLinearMap
    (ContinuousLinearMap.snd ℝ (StrongDual ℝ 𝔪) V) p u w).symm

end localModelForm

end TauCeti.CotangentBundle

end
