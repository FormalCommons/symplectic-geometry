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
public import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Basic
public import SymplecticGeometry.LinearAlgebra.Pi
import SymplecticGeometry.RepresentationTheory.SMulOfUnit
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import SymplecticGeometry.LinearAlgebra.TensorProduct.SMulOfUnit
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.OrientationModule
import SymplecticGeometry.RepresentationTheory.Pi.External
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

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
* `Representation.orientationSplittingKoszulIso`: its inverse as an isomorphism of `ModuleCat k`
  out of the monoidal product of the two factors.
* `Representation.orientationSplittingKoszul_assoc`: its associativity law for `I ⊆ J ⊆ K`, which
  holds without a further sign: both ways of splitting `k ⊗ o(E_K)` into
  `k ⊗ o(E_(K∖J))`, `k ⊗ o(E_(J∖I))` and `k ⊗ o(E_I)` carry the sign `(-1)^(a b + a c + b c)`,
  for `a`, `b`, `c` the dimensions of `E_I`, `E_(J∖I)` and `E_(K∖J)`.
* `Representation.orientationSplittingKoszul_sdiff_trans_rTensor`: for `I ⊆ J ⊆ K`, the
  Koszul-signed splitting of `k ⊗ o(E_(K∖I))` along `J ∖ I ⊆ K ∖ I`, with its first factor
  identified with `k ⊗ o(E_(K∖J))`, is the identification of orientation lines along
  `LinearEquiv.piFinsetSdiffSdiff : E_(K∖I) ≃ E_(K∖J) × E_(J∖I)` followed by the inverse cross
  identification, with no sign: the exchange of factors in `piFinsetSdiffSdiff` contributes
  exactly the Koszul sign (`TauCeti.baseChangeOrientationModuleCrossEquiv_symm_comm`).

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
by Tau Ceti's `TensorProduct.outerComm`, which reverses the three factors, and multiplied by signs
whose exponents agree once `dim E_J = dim E_I + dim E_(J∖I)` and
`dim E_(K∖I) = dim E_(J∖I) + dim E_(K∖J)` are used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.1.1 (the
  orientation line of a real vector space) and 4.1.3 (the virtual orientation sheaf, whose
  compatibility with the footprint maps `ψ_IJ` relates the twists by the orientation lines of `E_I`
  and `E_J`).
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

open CategoryTheory MonoidalCategory in
/-- **The inverse of the Koszul-signed splitting as an isomorphism of `k`-modules out of the
monoidal product**: the inverse of `orientationSplittingKoszul ρ k h`, read as an isomorphism
`(k ⊗ o(E_(J∖I))) ⊗ (k ⊗ o(E_I)) ≅ k ⊗ o(E_J)` in `ModuleCat k` whose source is the monoidal
product of the two factors. Its precomposition `CategoryTheory.MonoidalClosed.pre` therefore lands
in `ihom` of that monoidal product, where the currying of internal homs starts. -/
def orientationSplittingKoszulIso (h : I ⊆ J) :
    ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (J \ I : Finset A), E α)) ⊗
        ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : I, E α)) ≅
      ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : J, E α)) :=
  (orientationSplittingKoszul ρ k h).toLinearEquiv.symm.toModuleIsoOfTensor

/-- `orientationSplittingKoszulIso` is the inverse of the linear equivalence underlying
`orientationSplittingKoszul`, read as an isomorphism out of the monoidal product by
`LinearEquiv.toModuleIsoOfTensor`. -/
theorem orientationSplittingKoszulIso_def (h : I ⊆ J) :
    orientationSplittingKoszulIso ρ k h =
      (orientationSplittingKoszul ρ k h).toLinearEquiv.symm.toModuleIsoOfTensor :=
  (rfl)

/-- The forward map of `orientationSplittingKoszulIso` is the inverse of the Koszul-signed
splitting `orientationSplittingKoszul`. -/
@[simp]
theorem orientationSplittingKoszulIso_hom_hom (h : I ⊆ J) :
    (orientationSplittingKoszulIso ρ k h).hom.hom =
      (orientationSplittingKoszul ρ k h).toLinearEquiv.symm.toLinearMap := by
  rw [orientationSplittingKoszulIso_def, LinearEquiv.toModuleIsoOfTensor_hom_hom]

/-- The inverse map of `orientationSplittingKoszulIso` is the Koszul-signed splitting
`orientationSplittingKoszul`. -/
@[simp]
theorem orientationSplittingKoszulIso_inv_hom (h : I ⊆ J) :
    (orientationSplittingKoszulIso ρ k h).inv.hom =
      (orientationSplittingKoszul ρ k h).toLinearEquiv.toLinearMap := by
  rw [orientationSplittingKoszulIso_def, LinearEquiv.toModuleIsoOfTensor_inv_hom,
    LinearEquiv.symm_symm]

/-- The forward map of `orientationSplittingKoszulIso`, as a morphism of `ModuleCat k`, is the
linear map underlying the inverse of the Koszul-signed splitting `orientationSplittingKoszul`,
read as an intertwining map. -/
theorem orientationSplittingKoszulIso_hom (h : I ⊆ J) :
    (orientationSplittingKoszulIso ρ k h).hom =
      ModuleCat.ofHom (orientationSplittingKoszul ρ k h).symm.toIntertwiningMap.toLinearMap := by
  ext : 1
  rw [orientationSplittingKoszulIso_hom_hom, ModuleCat.hom_ofHom,
    Representation.Equiv.toLinearMap_symm]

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
  -- Without the signs, each side is Tau Ceti's `TensorProduct.outerComm`, which reverses the
  -- three factors, applied to one side of `orientationSplitting_assoc` (`key`). The naturality
  -- lemmas of `outerComm` give this as `hL` for the left side and `hR` for the right side; then
  -- only the signs are left to compare, through the additivity of `finrank`.
  have key := LinearEquiv.congr_fun (orientationSplitting_assoc ρ k hIJ hJK)
  simp only [LinearEquiv.trans_apply, LinearEquiv.lTensor_trans_apply] at key
  set c := (LinearEquiv.piFinsetCongr ℝ E (sdiff_sdiff_sdiff_cancel_right hIJ)
    ).orientationModuleEquiv.baseChange ℤ k _ _
  set S := (orientationSplitting ρ k (Finset.sdiff_subset_sdiff hJK subset_rfl)).toLinearEquiv
  set S₁ := (orientationSplitting ρ k hIJ).toLinearEquiv
  ext y
  have hL := LinearMap.congr_fun (_root_.TensorProduct.outerComm_comp_lTensor
    (M := k ⊗[ℤ] orientationModule (∀ α : I, E α)) (S ≪≫ₗ c.lTensor _).toLinearMap)
    ((orientationSplitting ρ k (hIJ.trans hJK)).toLinearEquiv y)
  have hR := LinearMap.congr_fun (_root_.TensorProduct.outerComm_comp_assoc_comp_rTensor
    (Q := k ⊗[ℤ] orientationModule (∀ α : (K \ J : Finset A), E α)) S₁.toLinearMap)
    ((orientationSplitting ρ k hJK).toLinearEquiv y)
  -- Move the exchange of factors in `hL` past `c`, and write both as applications of linear
  -- equivalences, as in the goal.
  rw [LinearEquiv.coe_trans, LinearEquiv.coe_lTensor] at hL
  simp only [← LinearMap.comp_assoc, ← LinearMap.rTensor_comp_comm] at hL
  simp only [LinearMap.comp_apply, LinearMap.rTensor_comp, LinearMap.lTensor_comp,
    LinearEquiv.coe_toLinearMap, ← LinearEquiv.coe_rTensor, ← LinearEquiv.coe_lTensor] at hL hR
  rw [← key] at hL
  -- Bring the goal to the same form, with the signs pulled out.
  simp only [LinearEquiv.trans_apply, orientationSplittingKoszul_toLinearEquiv,
    LinearEquiv.rTensor_trans_apply, LinearEquiv.lTensor_trans_apply]
  rw [LinearEquiv.rTensor_smulOfUnit, LinearEquiv.lTensor_smulOfUnit]
  simp only [LinearEquiv.smulOfUnit_apply, map_smul]
  rw [← hL, hR, smul_smul, smul_smul]
  congr 1
  rw [Module.finrank_pi_finset_eq_add_sdiff (R := ℝ) (M := E)
      (Finset.sdiff_subset_sdiff hJK subset_rfl),
    (LinearEquiv.piFinsetCongr ℝ E (sdiff_sdiff_sdiff_cancel_right hIJ)).finrank_eq,
    Module.finrank_pi_finset_eq_add_sdiff (R := ℝ) (M := E) hIJ, ← Units.val_mul, ← Units.val_mul,
    ← pow_add, ← pow_add]
  congr 2
  ring

/-- **The Koszul-signed splitting along `J ∖ I ⊆ K ∖ I` is the splitting along
`LinearEquiv.piFinsetSdiffSdiff`**, for `I ⊆ J ⊆ K`. Splitting `k ⊗ o(E_(K∖I))` by
`orientationSplittingKoszul` along `J ∖ I ⊆ K ∖ I` and identifying its first factor
`k ⊗ o(E_((K∖I)∖(J∖I)))` with `k ⊗ o(E_(K∖J))` along `LinearEquiv.piFinsetCongr` agrees, without a
further sign, with the scalar extension of the identification of orientation lines along
`E_(K∖I) ≃ E_(K∖J) × E_(J∖I)` (`LinearEquiv.piFinsetSdiffSdiff`), followed by the inverse of
`TauCeti.baseChangeOrientationModuleCrossEquiv`. The exchange of factors at the end of
`piFinsetSdiffSdiff` contributes the sign `(-1)^(dim E_(J∖I) · dim E_(K∖J))`
(`TauCeti.baseChangeOrientationModuleCrossEquiv_symm_comm`), which is the sign of
`orientationSplittingKoszul`. -/
theorem orientationSplittingKoszul_sdiff_trans_rTensor (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (orientationSplittingKoszul ρ k (Finset.sdiff_subset_sdiff hJK subset_rfl)).toLinearEquiv ≪≫ₗ
        ((LinearEquiv.piFinsetCongr ℝ E (sdiff_sdiff_sdiff_cancel_right hIJ)
          ).orientationModuleEquiv.baseChange ℤ k _ _).rTensor _ =
      (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).orientationModuleEquiv.baseChange ℤ k _ _ ≪≫ₗ
        (baseChangeOrientationModuleCrossEquiv k (∀ α : (K \ J : Finset A), E α)
          (∀ α : (J \ I : Finset A), E α)).symm := by
  set C := LinearEquiv.piFinsetCongr ℝ E (sdiff_sdiff_sdiff_cancel_right (x := K) hIJ)
  set P := LinearEquiv.piFinsetSdiff ℝ E (Finset.sdiff_subset_sdiff hJK (subset_refl I))
  ext y
  -- The exchange law moves `prodComm` past the inverse cross identification, and naturality
  -- moves `piFinsetCongr` from the second factor of the product to a tensor factor.
  have hcomm := LinearEquiv.congr_fun (baseChangeOrientationModuleCrossEquiv_symm_comm k
    (E := ∀ α : (J \ I : Finset A), E α) (F := ∀ α : (K \ J : Finset A), E α))
    (((LinearEquiv.refl ℝ _).prodCongr C).orientationModuleEquiv.baseChange ℤ k _ _
      (P.orientationModuleEquiv.baseChange ℤ k _ _ y))
  have hnat := LinearEquiv.congr_fun (baseChangeOrientationModuleCrossEquiv_symm_trans_lTensor k
    (E := ∀ α : (J \ I : Finset A), E α) C) (P.orientationModuleEquiv.baseChange ℤ k _ _ y)
  simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfUnit_apply] at hcomm hnat
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.piFinsetSdiffSdiff_def,
    LinearEquiv.orientationModuleEquiv_trans, LinearEquiv.orientationModuleEquiv_trans,
    LinearEquiv.baseChange_trans, LinearEquiv.baseChange_trans, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, ← hcomm, ← hnat, orientationSplittingKoszul_toLinearEquiv,
    orientationSplitting_toLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.smulOfUnit_apply, map_smul, C.finrank_eq]
  congr 1
  -- `piFinsetCongr` on the second tensor factor, then the exchange, is the exchange, then
  -- `piFinsetCongr` on the first factor.
  have hc := LinearMap.congr_fun (LinearMap.rTensor_comp_comm
    (N := k ⊗[ℤ] orientationModule (∀ α : (J \ I : Finset A), E α))
    (C.orientationModuleEquiv.baseChange ℤ k _ _).toLinearMap)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← LinearEquiv.coe_rTensor,
    ← LinearEquiv.coe_lTensor] using hc _

end Representation
