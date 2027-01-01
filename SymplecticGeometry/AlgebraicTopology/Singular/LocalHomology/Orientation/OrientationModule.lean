/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
public import TauCeti.LinearAlgebra.TensorProduct.ZSMul
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import TauCeti.Data.SignType.Basic

/-!
# Generators of orientation lines along linear equivalences

For a finite-dimensional real normed space `E`, a commutative ring `k` and an orientation `ω` of
`E`, Tau Ceti's `Orientation.baseChangeOrientationModuleEquiv` is the trivialization
`k ⊗ o_E ≃ k` selected by `ω`, and `LinearEquiv.orientationModuleEquiv` identifies `o_E` with
`o_E'` along a linear equivalence `f : E ≃ₗ[ℝ] E'`. Tau Ceti shows that the identification carries
the trivialization selected by `ω` to the one selected by `f_* ω`
(`LinearEquiv.baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv`). This file
states the same for the inverse trivializations: the identification carries the element that the
trivialization of `ω` sends to `a` to the element that the trivialization of `f_* ω` sends to `a`
(`LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm`). In
particular it carries the generator selected by `ω` to the one selected by `f_* ω`. For a linear
automorphism `f` of `E`, the identification is multiplication by the sign of `det f`
(`LinearEquiv.orientationModuleEquiv_apply_eq_sign_det_smul`), and so is its base change to `k`
(`LinearEquiv.baseChange_orientationModuleEquiv_apply_eq_sign_det_smul`). Hence the orientation
representation of a real representation `ρ` acts by `g` as the identification along `ρ g`
(`Representation.orientation_eq_orientationModuleEquiv`).

The identification also commutes with Tau Ceti's identification of `k ⊗ o_E` with the local
homology `H_b(E, E ∖ {0}; k)`, `b = dim E`, up to the map of pairs of a continuous linear
equivalence and a change of degree
(`baseChangeOrientationModuleLocalHomologyEquiv_baseChange_orientationModuleEquiv`, in the
namespace `ContinuousLinearEquiv`).

## Main results

* `LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm`: the
  identification of orientation lines along a linear equivalence commutes with the inverse
  trivializations selected by orientations.
* `LinearEquiv.orientationModuleEquiv_apply_eq_sign_det_smul`: along a linear automorphism, the
  identification is multiplication by the sign of the determinant.
* `LinearEquiv.baseChange_orientationModuleEquiv_apply_eq_sign_det_smul`,
  `LinearEquiv.baseChange_orientationModuleEquiv_symm_apply_eq_sign_det_smul`: the same, and for its
  inverse, after base change to `k`.
* `LinearEquiv.ofHom_baseChange_orientationModuleEquiv_symm_eq_sign_det_smul`: that inverse, as
  a morphism of `k`-modules, is the sign of the determinant times the identity.
* `Representation.orientation_eq_orientationModuleEquiv`,
  `Representation.baseChange_orientation_inv_eq_symm`: the orientation representation through
  these identifications.
* `Representation.instInvertibleObjDualOrientationLine`: the dual orientation line is an
  invertible module, hence flat.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 4.1][Pardon2016]
-/

public section

noncomputable section

open Module TauCeti
open scoped TensorProduct

universe w

namespace LinearEquiv

variable (k : Type w) [CommRing k]
  {E E' : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- A linear equivalence `f : E ≃ₗ[ℝ] E'` carries the element of `k ⊗ o_E` that the trivialization
selected by `ω` sends to `a` to the element of `k ⊗ o_E'` that the trivialization selected by
`f_* ω` sends to `a`. -/
theorem baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm
    (f : E ≃ₗ[ℝ] E') (ω : Orientation ℝ E (Fin (finrank ℝ E))) (a : k) :
    f.orientationModuleEquiv.baseChange ℤ k _ _
        ((Orientation.baseChangeOrientationModuleEquiv k ω).symm a) =
      (Orientation.baseChangeOrientationModuleEquiv k (f.mapOrientation ω)).symm a := by
  rw [LinearEquiv.eq_symm_apply,
    LinearEquiv.baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv,
    LinearEquiv.apply_symm_apply]

/-- The identification of the orientation line of `E` with itself along a linear automorphism
`f` of `E` is multiplication by the sign of `det f`. -/
theorem orientationModuleEquiv_apply_eq_sign_det_smul (f : E ≃ₗ[ℝ] E) (x : orientationModule E) :
    f.orientationModuleEquiv x = (SignType.sign (LinearMap.det (f : E →ₗ[ℝ] E)) : ℤ) • x := by
  set ω := (Module.finBasis ℝ E).orientation
  set i := (Orientation.localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) ω rfl).toLinearEquiv
  have key := localHomologyIso_hom_orientationModuleEquiv f ω x
  have hmap : f.mapOrientation ω = Orientation.map _ f ω := by simp [mapOrientation_apply]
  rcases (LinearEquiv.isUnit_det' f).ne_zero.lt_or_gt with hneg | hpos
  · rw [hmap, (ω.map_eq_neg_iff_det_neg f (by simp)).2 hneg,
      Orientation.localHomologyIso_neg_hom] at key
    -- `f_* ω = -ω`, whose isomorphism with `ℤ` is the negative of that of `ω`
    have h : i (f.orientationModuleEquiv x) = i (-x) := by
      rw [map_neg, CategoryTheory.Iso.toLinearEquiv_apply, CategoryTheory.Iso.toLinearEquiv_apply]
      exact neg_eq_iff_eq_neg.1 key
    rw [sign_neg hneg, i.injective h]
    simp
  · rw [hmap, (ω.map_eq_iff_det_pos f (by simp)).2 hpos] at key
    have h : i (f.orientationModuleEquiv x) = i x := by
      rw [CategoryTheory.Iso.toLinearEquiv_apply, CategoryTheory.Iso.toLinearEquiv_apply]
      exact key
    rw [sign_pos hpos, i.injective h]
    simp

/-- The base change to `k` of the identification of the orientation line of `E` with itself
along a linear automorphism `f` of `E` is multiplication by the sign of `det f`. -/
theorem baseChange_orientationModuleEquiv_apply_eq_sign_det_smul (f : E ≃ₗ[ℝ] E)
    (x : k ⊗[ℤ] orientationModule E) :
    f.orientationModuleEquiv.baseChange ℤ k _ _ x =
      (SignType.sign (LinearMap.det (f : E →ₗ[ℝ] E)) : ℤ) • x := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    rw [baseChange_tmul, orientationModuleEquiv_apply_eq_sign_det_smul, TensorProduct.tmul_zsmul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- The inverse of the base change to `k` of the identification of the orientation line of `E`
with itself along a linear automorphism `f` of `E` is multiplication by the sign of `det f`. -/
theorem baseChange_orientationModuleEquiv_symm_apply_eq_sign_det_smul (f : E ≃ₗ[ℝ] E)
    (x : k ⊗[ℤ] orientationModule E) :
    (f.orientationModuleEquiv.baseChange ℤ k _ _).symm x =
      (SignType.sign (LinearMap.det (f : E →ₗ[ℝ] E)) : ℤ) • x := by
  rw [LinearEquiv.symm_apply_eq, baseChange_orientationModuleEquiv_apply_eq_sign_det_smul,
    smul_smul, TauCeti.coe_sign_mul_coe_sign_of_ne_zero (LinearEquiv.isUnit_det' f).ne_zero,
    one_smul]

open CategoryTheory in
/-- As a morphism of `k`-modules, the inverse of the base change to `k` of the identification of
the orientation line of `E` with itself along a linear automorphism `f` of `E` is the sign of
`det f` times the identity of `k ⊗ o_E`. -/
theorem ofHom_baseChange_orientationModuleEquiv_symm_eq_sign_det_smul (f : E ≃ₗ[ℝ] E) :
    ModuleCat.ofHom (f.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap =
      (SignType.sign (LinearMap.det (f : E →ₗ[ℝ] E)) : ℤ) •
        𝟙 (ModuleCat.of k (k ⊗[ℤ] orientationModule E)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  rw [ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
    baseChange_orientationModuleEquiv_symm_apply_eq_sign_det_smul, ModuleCat.hom_zsmul,
    ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]

end LinearEquiv

namespace ContinuousLinearEquiv

open CategoryTheory MonoidalCategory

variable (k : Type w) [CommRing k]
  {E E' : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **Naturality of the identification of the orientation line with local homology.** For a
continuous linear equivalence `L : E ≃L[ℝ] E'`, the identification
`k ⊗ o_E' ≃ H_b'(E', E' ∖ {0}; k)`, `b' = dim E'`, after the base change of the identification
`o_E ≃ o_E'` along `L`, is the identification `k ⊗ o_E ≃ H_b(E, E ∖ {0}; k)` followed by the map
of pairs of `L` and the change of degree `b = b'`. -/
theorem baseChangeOrientationModuleLocalHomologyEquiv_baseChange_orientationModuleEquiv
    (L : E ≃L[ℝ] E') (u : k ⊗[ℤ] orientationModule E) :
    baseChangeOrientationModuleLocalHomologyEquiv k E'
        (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _ u) =
      (eqToHom (congrArg ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E'))).singularHomology
          (𝟙_ (ModuleCat.{w} k))) L.toLinearEquiv.finrank_eq)).hom
        ((TopPair.singularHomologyMap L.complZeroPairIso.hom (𝟙_ (ModuleCat.{w} k))
          (finrank ℝ E)).hom (baseChangeOrientationModuleLocalHomologyEquiv k E u)) := by
  set ω := (Module.finBasis ℝ E).orientation
  obtain ⟨c, rfl⟩ := (Orientation.baseChangeOrientationModuleEquiv k ω).symm.surjective u
  rw [LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm,
    baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply,
    baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    reassoc_of% Orientation.localHomologyIso_inv_singularHomologyMap_complZeroPairIso_hom _ L ω rfl
      L.toLinearEquiv.finrank_eq.symm,
    Orientation.localHomologyIso_inv_comp_eqToHom, LinearEquiv.mapOrientation_apply]

end ContinuousLinearEquiv

namespace Representation

variable {G : Type*} [Group G] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (k : Type w) [CommRing k]

/-- The orientation representation of a finite-dimensional real representation `ρ` acts by `g`
as the identification of orientation lines along the linear automorphism `ρ g`. -/
theorem orientation_eq_orientationModuleEquiv (ρ : Representation ℝ G E) (g : G) :
    ρ.orientation g = (ρ.toContinuousLinearEquiv g).toLinearEquiv.orientationModuleEquiv := by
  refine LinearMap.ext fun x ↦ ?_
  rw [orientation_apply_eq_sign_det_smul, LinearEquiv.coe_toLinearMap,
    LinearEquiv.orientationModuleEquiv_apply_eq_sign_det_smul]
  simp

/-- On the orientation line `k ⊗ o_E`, the inverse `g⁻¹` acts as the inverse of the base change
of the identification of orientation lines along `ρ g`. -/
theorem baseChange_orientation_inv_eq_symm (ρ : Representation ℝ G E) (g : G) :
    ρ.orientation.baseChange k g⁻¹ =
      ((ρ.toContinuousLinearEquiv g).toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _
        _).symm.toLinearMap := by
  refine LinearMap.ext fun y ↦ (LinearEquiv.eq_symm_apply _).2 ?_
  have h : ((ρ.toContinuousLinearEquiv g).toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _
      _).toLinearMap = ρ.orientation.baseChange k g := by
    rw [baseChange_apply, orientation_eq_orientationModuleEquiv]
    simp
  rw [← LinearEquiv.coe_toLinearMap, h, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    one_apply_eq_self]

end Representation

namespace Representation

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (k : Type*) [CommRing k]

/-- The dual orientation line `(k ⊗ o_E)^∨` of a real representation on a finite-dimensional space
is an invertible `k`-module, as the dual of the invertible module `k ⊗ o_E`. Hence it is finite,
projective and flat. -/
instance instInvertibleObjDualOrientationLine (ρ : Representation ℝ G E)
    (Y : CategoryTheory.SingleObj G) :
    Module.Invertible k ((dualOrientationLine k ρ).obj Y) :=
  inferInstanceAs (Module.Invertible k (Dual k (k ⊗[ℤ] orientationModule E)))

open CategoryTheory in
/-- Along a group homomorphism `f : H →* G`, an element `h ∈ H` acts on the dual orientation line
`(k ⊗ o_E)^∨` by the contragredient of the orientation representation composed with `f`. -/
theorem dualOrientationLine_map_mapHom {H : Type*} [Group H] (ρ : Representation ℝ G E)
    (f : H →* G) (h : H) :
    ((SingleObj.mapHom H G f ⋙ dualOrientationLine k ρ).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h).hom =
      Representation.dual ((ρ.orientation.baseChange k).comp f) h := by
  rw [Functor.comp_map, dualOrientationLine_map]
  ext
  simp [Representation.dual_apply]

open CategoryTheory in
/-- `dualOrientationLine_map_mapHom` as a commuting square with the identity of the dual
orientation line `(k ⊗ o_E)^∨` on both sides: along `f : H →* G`, the action of `h ∈ H` on
`(k ⊗ o_E)^∨` agrees with the contragredient of the orientation representation composed with
`f`. It is the compatibility that `CategoryTheory.Functor.limTensorDualIsoFixedSubfunctor` asks
for, with `e = Iso.refl _`. -/
theorem dualOrientationLine_map_mapHom_comm {H : Type*} [Group H] (ρ : Representation ℝ G E)
    (f : H →* G) (h : H) :
    (SingleObj.mapHom H G f ⋙ dualOrientationLine k ρ).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h ≫
        (Iso.refl (ModuleCat.of k (Dual k (k ⊗[ℤ] orientationModule E)))).hom =
      (Iso.refl _).hom ≫
        ModuleCat.ofHom (Representation.dual ((ρ.orientation.baseChange k).comp f) h) := by
  -- `rw [Iso.refl_hom, Category.comp_id]` fails: the value of `dualOrientationLine` is the
  -- module `Dual k (k ⊗ o_E)` only by definition, so `Category.comp_id` applies up to unfolding
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact ModuleCat.hom_ext (dualOrientationLine_map_mapHom k ρ f h)

end Representation

end
