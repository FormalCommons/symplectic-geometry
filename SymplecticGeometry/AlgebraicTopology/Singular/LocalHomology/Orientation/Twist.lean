/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
import TauCeti.RepresentationTheory.SignDet

/-!
# Endomorphisms fixed by the twist by the orientation line

Let `ρ` be a finite-dimensional real representation of a group `G` on `V`, `k` a commutative ring
and `τ = (Representation.orientation ρ).baseChange k` the action of `G` on the orientation line
`k ⊗ o_V`, which is multiplication by the sign of the determinant. For an endomorphism `σ` of a
`k`-module `S` and `g ∈ G`, the maps `φ : k ⊗ o_V → S` with `σ ∘ φ ∘ τ(g⁻¹) = φ` are those that
`g` fixes when it acts on `S` by `σ` and on `Hom(k ⊗ o_V, S) = S ⊗ o_V^∨` by the twist. This file
shows that `g` fixes all of them exactly when `σ` is multiplication by the sign of `det ρ(g)`
(`Representation.forall_comp_baseChange_orientation_eq_iff`).
-/

public section

open TensorProduct

universe w

namespace Representation

/-- **The twist by `σ` and `g` fixes every map from the orientation line if and only if `σ` is
the sign of `det ρ(g)`.** Let `σ` be an endomorphism of a module `S` over a commutative ring
`k`, and `g` an element of a group `G` with a real representation `ρ` on `V`, of finite
dimension. Then `σ ∘ φ ∘ τ(g⁻¹) = φ` for every `k`-linear map `φ` from the orientation line
`k ⊗ o_V` to `S`, where `τ` is the action on the orientation line, if and only if `σ` is
multiplication by the sign of the determinant of `g` on `V`. -/
theorem forall_comp_baseChange_orientation_eq_iff
    {G : Type*} [Group G] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : Representation ℝ G V) {k : Type*} [CommRing k] {S : Type*}
    [AddCommGroup S] [Module k S] (σ : S →ₗ[k] S) (g : G) :
    (∀ φ : k ⊗[ℤ] TauCeti.orientationModule V →ₗ[k] S,
      σ ∘ₗ φ ∘ₗ ρ.orientation.baseChange k g⁻¹ = φ) ↔
      σ = (SignType.sign (LinearMap.det (ρ g)) : ℤ) • LinearMap.id := by
  have hs : (SignType.sign (LinearMap.det (ρ g)) : ℤ) *
      SignType.sign (LinearMap.det (ρ g⁻¹)) = 1 := by
    rw [← Representation.sign_det_mul, mul_inv_cancel]
    simp
  refine ⟨fun h ↦ ?_, fun h φ ↦ ?_⟩
  · ext v
    -- evaluate at the generator `1 ⊗ o` the map that sends it to `v`
    have hv := LinearMap.congr_fun
      (h (((TauCeti.dualOrientationModuleEquiv V k).symm 1).smulRight v))
      (1 ⊗ₜ TauCeti.orientationModuleBasis V ())
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      Representation.baseChange_orientation_eq_sign_det_smul, LinearMap.smul_apply,
      LinearMap.id_apply, map_zsmul, LinearMap.smulRight_apply,
      TauCeti.dualOrientationModuleEquiv_symm_apply_tmul, one_smul, map_zsmul] at hv
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    conv_rhs => rw [← hv]
    rw [smul_smul, hs, one_smul]
  · rw [h, Representation.baseChange_orientation_eq_sign_det_smul, LinearMap.smul_comp,
      LinearMap.id_comp, LinearMap.comp_smul, LinearMap.comp_id, smul_smul, hs, one_smul]

end Representation

end
