/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.DualLine
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
public import TauCeti.RepresentationTheory.Pi.External
public import SymplecticGeometry.LinearAlgebra.Pi
import SymplecticGeometry.RepresentationTheory.Pi.External

/-!
# Splitting the orientation line of `E_J` along `I ⊆ J`

Let `ρ α` be real representations of groups `Γ α` on finite-dimensional normed spaces `E α`, and
write `E_I = ∏_(α ∈ I) E_α`, with the action `Representation.externalPi` of
`Γ_I = ∏_(α ∈ I) Γ_α`, for a finite set of indices `I`. For finite sets `I ⊆ J` and a
commutative ring `k`, this file identifies the orientation line `k ⊗ o(E_J)` with
`(k ⊗ o(E_I)) ⊗ (k ⊗ o(E_(J∖I)))`, equivariantly for `Γ_J`.

* `Representation.orientationSplitting`: the splitting
  `k ⊗ o(E_J) ≃ (k ⊗ o(E_I)) ⊗ (k ⊗ o(E_(J∖I)))`, the scalar extension of the identification
  `LinearEquiv.orientationModuleEquiv` along `LinearEquiv.piFinsetSdiff : E_J ≃ E_I × E_(J∖I)`,
  followed by the inverse of the identification `TauCeti.baseChangeOrientationModuleCrossEquiv`
  induced by the cross product. It is an equivalence of representations of `Γ_J`, from the scalar
  extension of `Representation.orientation` of `E_J` to the tensor product of the representations
  of `Γ_J` on the two factors through the restrictions `Γ_J → Γ_I` and `Γ_J → Γ_(J∖I)`.

The equivariance holds because `g` acts on each orientation line by the sign of the determinant of
its action (`Representation.baseChange_orientation_eq_sign_det_smul`), and determinants multiply
along `I ⊆ J` (`Representation.det_externalPi_eq_mul`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.1
  (orientation lines) and Definition 4.1.3.
-/

public section

noncomputable section

open Module TauCeti
open scoped TensorProduct

universe w

namespace Representation

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] {E : A → Type w}
  [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α)) (k : Type w)
  [CommRing k] {I J : Finset A}

/-- **The `Γ_J`-equivariant splitting of the orientation line of `E_J` along `I ⊆ J`**,
`k ⊗ o(E_J) ≃ (k ⊗ o(E_I)) ⊗ (k ⊗ o(E_(J∖I)))`: the scalar extension of the identification of
orientation lines along `E_J ≃ E_I × E_(J∖I)` (`LinearEquiv.piFinsetSdiff`), followed by the
inverse of the identification `TauCeti.baseChangeOrientationModuleCrossEquiv` induced by the
cross product. It intertwines the action of `Γ_J` on `k ⊗ o(E_J)` with the tensor product of its
actions on `k ⊗ o(E_I)` and on `k ⊗ o(E_(J∖I))` through the restrictions to `Γ_I` and to
`Γ_(J∖I)`. -/
def orientationSplitting (h : I ⊆ J) :
    ((externalPi fun α : J ↦ ρ α).orientation.baseChange k).Equiv
      (Representation.tprod (((externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ h))
        (((externalPi fun α : (J \ I : Finset A) ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ Finset.sdiff_subset))) :=
  .mk ((LinearEquiv.piFinsetSdiff ℝ E h).orientationModuleEquiv.baseChange ℤ k
      (orientationModule (∀ α : J, E α))
      (orientationModule ((∀ α : I, E α) × ∀ α : (J \ I : Finset A), E α)) ≪≫ₗ
      (baseChangeOrientationModuleCrossEquiv k (∀ α : I, E α)
        (∀ α : (J \ I : Finset A), E α)).symm) fun g ↦ by
    have hdet := det_externalPi_eq_mul ρ h g
    -- `g` acts on each orientation line by the sign of a determinant, an integer scalar.
    have hmap (a b : ℤ) (z : (k ⊗[ℤ] orientationModule (∀ α : I, E α)) ⊗[k]
        (k ⊗[ℤ] orientationModule (∀ α : (J \ I : Finset A), E α))) :
        TensorProduct.map (a • LinearMap.id) (b • LinearMap.id) z = (a * b) • z := by
      rw [← Int.cast_smul_eq_zsmul k a, ← Int.cast_smul_eq_zsmul k b,
        ← Int.cast_smul_eq_zsmul k (a * b), TensorProduct.map_smul_left,
        TensorProduct.map_smul_right, TensorProduct.map_id, Int.cast_mul, mul_smul]
      simp only [LinearMap.smul_apply, LinearMap.id_apply]
    refine LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, tprod_apply, MonoidHom.comp_apply,
      baseChange_orientation_eq_sign_det_smul, Finset.coe_restrict₂MonoidHom, hdet, sign_mul,
      SignType.coe_mul, hmap, LinearMap.smul_apply, LinearMap.id_apply, map_zsmul]

/-- The splitting of the orientation line of `E_J` along `I ⊆ J` is the scalar extension of the
identification of orientation lines along `LinearEquiv.piFinsetSdiff`, followed by the inverse of
`TauCeti.baseChangeOrientationModuleCrossEquiv`. -/
theorem orientationSplitting_apply (h : I ⊆ J) (y : k ⊗[ℤ] orientationModule (∀ α : J, E α)) :
    orientationSplitting ρ k h y = (baseChangeOrientationModuleCrossEquiv k (∀ α : I, E α)
        (∀ α : (J \ I : Finset A), E α)).symm
      ((LinearEquiv.piFinsetSdiff ℝ E h).orientationModuleEquiv.baseChange ℤ k
        (orientationModule (∀ α : J, E α))
        (orientationModule ((∀ α : I, E α) × ∀ α : (J \ I : Finset A), E α)) y) :=
  (rfl)

end Representation
