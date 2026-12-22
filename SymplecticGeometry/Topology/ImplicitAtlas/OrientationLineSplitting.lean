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
public import SymplecticGeometry.RepresentationTheory.SMulOfUnit
import TauCeti.Algebra.Module.Equiv.Basic
import SymplecticGeometry.LinearAlgebra.TensorProduct.SMulOfUnit
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.OrientationModule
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
* `Representation.orientationSplitting_assoc`: for `I ⊆ J ⊆ K`, the two ways of splitting
  `k ⊗ o(E_K)` into three factors, first along `J ⊆ K` and then `I ⊆ J`, or first along `I ⊆ K`
  and then `J ∖ I ⊆ K ∖ I`, agree up to the associator of the tensor product. The last factor of
  the second way is indexed by `(K ∖ I) ∖ (J ∖ I)`, a finite set equal to `K ∖ J` but not by
  definition, and is identified with `k ⊗ o(E_(K∖J))` along `LinearEquiv.piFinsetCongr`.
* `Representation.orientationSplittingKoszul`: the signed splitting
  `k ⊗ o(E_J) ≃ (k ⊗ o(E_(J∖I))) ⊗ (k ⊗ o(E_I))`, which follows `orientationSplitting` by the
  exchange of the two factors (`Representation.TensorProduct.comm`) and by the scalar unit
  `(-1)^(dim E_I · dim E_(J∖I))` (`Representation.Equiv.smulOfUnit`). It is again an equivalence
  of representations of `Γ_J`, since a scalar commutes with every action.
* `Representation.orientationSplittingKoszul_assoc`: its associativity law for `I ⊆ J ⊆ K`, which
  holds without a further sign: both ways of splitting `k ⊗ o(E_K)` into
  `k ⊗ o(E_(K∖J))`, `k ⊗ o(E_(J∖I))` and `k ⊗ o(E_I)` carry the sign `(-1)^(a b + a c + b c)`,
  for `a`, `b`, `c` the dimensions of `E_I`, `E_(J∖I)` and `E_(K∖J)`.

The equivariance holds because `g` acts on each orientation line by the sign of the determinant of
its action (`Representation.baseChange_orientation_eq_sign_det_smul`), and determinants multiply
along `I ⊆ J` (`Representation.det_externalPi_eq_mul`). The associativity law follows from the
associativity and the naturality of the inverse of the cross identification
(`TauCeti.baseChangeOrientationModuleCrossEquiv_symm_assoc`,
`TauCeti.baseChangeOrientationModuleCrossEquiv_symm_trans_rTensor` and
`TauCeti.baseChangeOrientationModuleCrossEquiv_symm_trans_lTensor`), since both ways become the
identification of orientation lines along one and the same linear equivalence
`E_K ≃ E_I × (E_(J∖I) × E_(K∖J))`, followed by the inverse cross identifications.
The signed law follows from it: its two sides are those of `orientationSplitting_assoc`, followed
by one and the same permutation of the three factors and multiplied by signs whose exponents agree
once `dim E_J = dim E_I + dim E_(J∖I)` and `dim E_(K∖I) = dim E_(J∖I) + dim E_(K∖J)` are used.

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
  [CommRing k] {I J K : Finset A}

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

/-- The splitting of the orientation line of `E_J` along `I ⊆ J`, as a linear equivalence, is the
scalar extension of the identification of orientation lines along `LinearEquiv.piFinsetSdiff`
followed by the inverse of `TauCeti.baseChangeOrientationModuleCrossEquiv`. -/
theorem orientationSplitting_toLinearEquiv (h : I ⊆ J) :
    (orientationSplitting ρ k h).toLinearEquiv =
      (LinearEquiv.piFinsetSdiff ℝ E h).orientationModuleEquiv.baseChange ℤ k _ _ ≪≫ₗ
        (baseChangeOrientationModuleCrossEquiv k (∀ α : I, E α)
          (∀ α : (J \ I : Finset A), E α)).symm :=
  (rfl)

/-- **Associativity of the splitting of orientation lines** for `I ⊆ J ⊆ K`. Splitting
`k ⊗ o(E_K)` along `J ⊆ K` and then the first factor along `I ⊆ J`, and reassociating the tensor
product, agrees with splitting along `I ⊆ K` and then the second factor along `J ∖ I ⊆ K ∖ I`.
In the second way the last factor is `k ⊗ o(E_((K∖I)∖(J∖I)))`, which is identified with
`k ⊗ o(E_(K∖J))` along `LinearEquiv.piFinsetCongr` for the equality `(K ∖ I) ∖ (J ∖ I) = K ∖ J`. -/
theorem orientationSplitting_assoc (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (orientationSplitting ρ k hJK).toLinearEquiv ≪≫ₗ
        (orientationSplitting ρ k hIJ).toLinearEquiv.rTensor _ ≪≫ₗ
        _root_.TensorProduct.assoc k _ _ _ =
      (orientationSplitting ρ k (hIJ.trans hJK)).toLinearEquiv ≪≫ₗ
        ((orientationSplitting ρ k (Finset.sdiff_subset_sdiff hJK subset_rfl)).toLinearEquiv ≪≫ₗ
          ((LinearEquiv.piFinsetCongr ℝ E (sdiff_sdiff_sdiff_cancel_right hIJ)
            ).orientationModuleEquiv.baseChange ℤ k _ _).lTensor _).lTensor _ := by
  ext y
  simp only [orientationSplitting_toLinearEquiv, LinearEquiv.rTensor_trans_apply,
    LinearEquiv.lTensor_trans_apply, LinearEquiv.trans_apply]
  have h₁ := LinearEquiv.congr_fun (baseChangeOrientationModuleCrossEquiv_symm_trans_rTensor k
    (F := ∀ α : (K \ J : Finset A), E α) (LinearEquiv.piFinsetSdiff ℝ E hIJ))
  have h₂ := LinearEquiv.congr_fun (baseChangeOrientationModuleCrossEquiv_symm_assoc k
    (E := ∀ α : I, E α) (F := ∀ α : (J \ I : Finset A), E α) (G := ∀ α : (K \ J : Finset A), E α))
  have h₃ := LinearEquiv.congr_fun (baseChangeOrientationModuleCrossEquiv_symm_trans_lTensor k
    (E := ∀ α : I, E α)
    (LinearEquiv.piFinsetSdiff ℝ E (Finset.sdiff_subset_sdiff hJK (subset_refl I))))
  have h₄ := baseChangeOrientationModuleCrossEquiv_symm_trans_lTensor k
    (E := ∀ α : (J \ I : Finset A), E α)
    (LinearEquiv.piFinsetCongr ℝ E (sdiff_sdiff_sdiff_cancel_right (x := K) hIJ))
  have h₅ := LinearEquiv.congr_fun (baseChangeOrientationModuleCrossEquiv_symm_trans_lTensor k
    (E := ∀ α : I, E α) ((LinearEquiv.refl ℝ (∀ α : (J \ I : Finset A), E α)).prodCongr
      (LinearEquiv.piFinsetCongr ℝ E (sdiff_sdiff_sdiff_cancel_right (x := K) hIJ))))
  simp only [LinearEquiv.trans_apply] at h₁ h₂ h₃ h₅
  rw [h₁, h₂, h₃, ← LinearEquiv.lTensor_trans_apply, h₄, LinearEquiv.lTensor_trans_apply, h₅]
  -- Both sides are now the inverse cross identifications applied to the image of `y` along a
  -- linear equivalence `E_K ≃ E_I × (E_(J∖I) × E_(K∖J))`; these agree pointwise.
  congr 2
  rw [← LinearEquiv.trans_apply, ← LinearEquiv.trans_apply, ← LinearEquiv.trans_apply,
    ← LinearEquiv.trans_apply, ← LinearEquiv.baseChange_trans, ← LinearEquiv.baseChange_trans,
    ← LinearEquiv.baseChange_trans, ← LinearEquiv.baseChange_trans,
    ← LinearEquiv.orientationModuleEquiv_trans, ← LinearEquiv.orientationModuleEquiv_trans,
    ← LinearEquiv.orientationModuleEquiv_trans, ← LinearEquiv.orientationModuleEquiv_trans]
  congr 3
  ext x i <;> simp

/-- **The Koszul-signed splitting of the orientation line of `E_J` along `I ⊆ J`**,
`k ⊗ o(E_J) ≃ (k ⊗ o(E_(J∖I))) ⊗ (k ⊗ o(E_I))`: the splitting `orientationSplitting`, followed by
the exchange of the two factors and by the sign `(-1)^(dim E_I · dim E_(J∖I))`, so that
`x ↦ (-1)^(dim E_I · dim E_(J∖I)) • b ⊗ a` when `orientationSplitting` sends `x` to `a ⊗ b`.
Like `orientationSplitting`, it is an equivalence of representations of `Γ_J`. -/
def orientationSplittingKoszul (h : I ⊆ J) :
    ((externalPi fun α : J ↦ ρ α).orientation.baseChange k).Equiv
      (Representation.tprod
        (((externalPi fun α : (J \ I : Finset A) ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ Finset.sdiff_subset))
        (((externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ h))) :=
  ((orientationSplitting ρ k h).trans (TensorProduct.comm _ _)).trans
    (Equiv.smulOfUnit _ ((-1 : kˣ) ^
      (finrank ℝ (∀ α : I, E α) * finrank ℝ (∀ α : (J \ I : Finset A), E α))))

/-- The Koszul-signed splitting sends `x` to `(-1)^(dim E_I · dim E_(J∖I))` times the exchange of
the two factors of `orientationSplitting ρ k h x`. -/
theorem orientationSplittingKoszul_apply (h : I ⊆ J)
    (y : k ⊗[ℤ] orientationModule (∀ α : J, E α)) :
    orientationSplittingKoszul ρ k h y =
      ((-1 : kˣ) ^ (finrank ℝ (∀ α : I, E α) * finrank ℝ (∀ α : (J \ I : Finset A), E α))) •
        _root_.TensorProduct.comm k _ _ (orientationSplitting ρ k h y) :=
  by
  rw [orientationSplittingKoszul, Equiv.trans_apply, Equiv.smulOfUnit_apply, Equiv.trans_apply,
    ← Equiv.coe_toLinearMap, TensorProduct.toLinearMap_comm, LinearEquiv.coe_toLinearMap]

/-- The Koszul-signed splitting, as a linear equivalence, is `orientationSplitting` followed by the
exchange of the two factors and the scalar unit `(-1)^(dim E_I · dim E_(J∖I))`. -/
theorem orientationSplittingKoszul_toLinearEquiv (h : I ⊆ J) :
    (orientationSplittingKoszul ρ k h).toLinearEquiv =
      (orientationSplitting ρ k h).toLinearEquiv ≪≫ₗ _root_.TensorProduct.comm k _ _ ≪≫ₗ
        LinearEquiv.smulOfUnit ((-1 : kˣ) ^
          (finrank ℝ (∀ α : I, E α) * finrank ℝ (∀ α : (J \ I : Finset A), E α))) :=
  LinearEquiv.ext (orientationSplittingKoszul_apply ρ k h)

/-- **Associativity of the Koszul-signed splitting of orientation lines** for `I ⊆ J ⊆ K`.
Splitting `k ⊗ o(E_K)` along `I ⊆ K` and then the first factor along `J ∖ I ⊆ K ∖ I`, and
reassociating the tensor product, agrees with splitting along `J ⊆ K` and then the second factor
along `I ⊆ J`; both land in `(k ⊗ o(E_(K∖J))) ⊗ ((k ⊗ o(E_(J∖I))) ⊗ (k ⊗ o(E_I)))`. As in
`orientationSplitting_assoc`, the factor `k ⊗ o(E_((K∖I)∖(J∖I)))` of the first way is identified
with `k ⊗ o(E_(K∖J))` along `LinearEquiv.piFinsetCongr`. No sign appears: with `a`, `b`, `c` the
dimensions of `E_I`, `E_(J∖I)`, `E_(K∖J)`, both ways carry the sign `(-1)^(a b + a c + b c)`. -/
theorem orientationSplittingKoszul_assoc (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (orientationSplittingKoszul ρ k (hIJ.trans hJK)).toLinearEquiv ≪≫ₗ
        ((orientationSplittingKoszul ρ k
            (Finset.sdiff_subset_sdiff hJK subset_rfl)).toLinearEquiv ≪≫ₗ
          ((LinearEquiv.piFinsetCongr ℝ E (sdiff_sdiff_sdiff_cancel_right hIJ)
            ).orientationModuleEquiv.baseChange ℤ k _ _).rTensor _).rTensor _ ≪≫ₗ
        _root_.TensorProduct.assoc k _ _ _ =
      (orientationSplittingKoszul ρ k hJK).toLinearEquiv ≪≫ₗ
        (orientationSplittingKoszul ρ k hIJ).toLinearEquiv.lTensor _ := by
  have hJ : finrank ℝ (∀ α : J, E α) =
      finrank ℝ (∀ α : I, E α) + finrank ℝ (∀ α : (J \ I : Finset A), E α) := by
    rw [(LinearEquiv.piFinsetSdiff ℝ E hIJ).finrank_eq, Module.finrank_prod]
  have hKI : finrank ℝ (∀ α : (K \ I : Finset A), E α) =
      finrank ℝ (∀ α : (J \ I : Finset A), E α) +
        finrank ℝ (∀ α : ((K \ I) \ (J \ I) : Finset A), E α) := by
    rw [(LinearEquiv.piFinsetSdiff ℝ E (Finset.sdiff_subset_sdiff hJK subset_rfl)).finrank_eq,
      Module.finrank_prod]
  have hKJ : finrank ℝ (∀ α : ((K \ I) \ (J \ I) : Finset A), E α) =
      finrank ℝ (∀ α : (K \ J : Finset A), E α) :=
    (LinearEquiv.piFinsetCongr ℝ E (sdiff_sdiff_sdiff_cancel_right hIJ)).finrank_eq
  -- Up to the signs, both sides are the two sides of `orientationSplitting_assoc` followed by
  -- `p ⊗ (q ⊗ n) ↦ n ⊗ (q ⊗ p)`.
  have hL {P Q R N' N : Type _} [AddCommMonoid P] [Module k P] [AddCommMonoid Q] [Module k Q]
      [AddCommMonoid R] [Module k R] [AddCommMonoid N'] [Module k N'] [AddCommMonoid N]
      [Module k N] (f : R ≃ₗ[k] Q ⊗[k] N') (c : N' ≃ₗ[k] N) (z : P ⊗[k] R) :
      _root_.TensorProduct.assoc k N Q P ((c.rTensor Q).rTensor P
          ((_root_.TensorProduct.comm k Q N').rTensor P
            (f.rTensor P (_root_.TensorProduct.comm k P R z)))) =
        (_root_.TensorProduct.comm k P Q).lTensor N (_root_.TensorProduct.comm k (P ⊗[k] Q) N
          ((_root_.TensorProduct.assoc k P Q N).symm ((f ≪≫ₗ c.lTensor Q).lTensor P z))) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p r =>
      simp only [_root_.TensorProduct.comm_tmul, LinearEquiv.rTensor_tmul,
        LinearEquiv.lTensor_tmul, LinearEquiv.trans_apply]
      induction f r using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
      | tmul q n => simp
  have hR {M P Q N : Type _} [AddCommMonoid M] [Module k M] [AddCommMonoid P] [Module k P]
      [AddCommMonoid Q] [Module k Q] [AddCommMonoid N] [Module k N] (g : M ≃ₗ[k] P ⊗[k] Q)
      (w : M ⊗[k] N) :
      (_root_.TensorProduct.comm k P Q).lTensor N
          (g.lTensor N (_root_.TensorProduct.comm k M N w)) =
        (_root_.TensorProduct.comm k P Q).lTensor N (_root_.TensorProduct.comm k (P ⊗[k] Q) N
          ((_root_.TensorProduct.assoc k P Q N).symm
            (_root_.TensorProduct.assoc k P Q N (g.rTensor N w)))) := by
    rw [LinearEquiv.symm_apply_apply, ← LinearEquiv.coe_toLinearMap (g.lTensor N),
      LinearEquiv.coe_lTensor, LinearMap.lTensor_comm, ← LinearEquiv.coe_rTensor,
      LinearEquiv.coe_toLinearMap]
  have key := LinearEquiv.congr_fun (orientationSplitting_assoc ρ k hIJ hJK)
  ext y
  simp only [LinearEquiv.trans_apply] at key
  simp only [LinearEquiv.trans_apply, orientationSplittingKoszul_toLinearEquiv,
    LinearEquiv.rTensor_trans_apply, LinearEquiv.lTensor_trans_apply]
  rw [LinearEquiv.rTensor_smulOfUnit, LinearEquiv.lTensor_smulOfUnit]
  simp only [LinearEquiv.smulOfUnit_apply, map_smul]
  rw [hL, hR, key, smul_smul, smul_smul]
  congr 1
  rw [hKI, hKJ, hJ, ← Units.val_mul, ← Units.val_mul, ← pow_add, ← pow_add]
  congr 2
  ring

end Representation
