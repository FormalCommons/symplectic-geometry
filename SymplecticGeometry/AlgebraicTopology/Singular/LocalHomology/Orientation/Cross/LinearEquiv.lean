/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Line
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.OrientationModule
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear

/-!
# The cross product with the orientation line along a linear equivalence

Let `L : F ≃L[ℝ] F'` be a continuous linear equivalence of finite-dimensional real normed spaces,
and `M : k ⊗ o_F ≃ k ⊗ o_F'` the base change to `k` of Tau Ceti's identification of the orientation
lines along `L` (`LinearEquiv.orientationModuleEquiv`). This file shows that the cross product with
the orientation line (`SymplecticGeometry.orientationLineCross`) is natural in the linear factor:
the map of local homology of `L × g : F × Y → F' × Y'`, read in degree `dim F' + a`, carries the
cross product at `y` to the cross product at `y'` after `M ⊗ g`
(`SymplecticGeometry.eqToHom_comp_localHomologyMap_prodMap_comp_orientationLineCross`).
For `F' = F` this is `SymplecticGeometry.localHomologyMap_prodMap_comp_orientationLineCross`,
where `M` is the sign of `det L`.

The case `Y` a point is the naturality of Tau Ceti's identification
`k ⊗ o_F ≃ H_b(F, F ∖ {0}; k)`, `b = dim F`
(`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`): the map of pairs of `L`, read in degree
`dim F'`, carries it to the identification of `F'` after `M`
(`ContinuousLinearEquiv.baseChangeOrientationModuleLocalHomologyEquiv_orientationModuleEquiv`).
Both identifications are read through an orientation `ω` of `F` and its image `L_* ω`, whose
local homology isomorphisms `L` relates
(`Orientation.localHomologyIso_inv_singularHomologyMap_complZeroPairIso_hom`); the change of
degree is a reindexing of `L_* ω` (`Orientation.localHomologyIso_inv_comp_eqToHom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.1
  (orientation lines and their identifications along isomorphisms).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module TauCeti
open scoped TensorProduct

universe w

namespace Orientation

variable {C : Type*} [Category C] [Limits.HasCoproducts.{w} C] [Abelian C] (R : C)
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The local homology isomorphism of an orientation under a change of degree.** For `d = d'`
and an orientation `ω` of `F` indexed by `Fin d`, the inverse of the isomorphism
`H_d(F, F ∖ 0; R) ≅ R` selected by `ω`, followed by the change of degree, is the inverse of the
isomorphism selected by `ω` reindexed along `Fin d ≃ Fin d'`. -/
theorem localHomologyIso_inv_comp_eqToHom {d d' : ℕ} (h : d = d') (ω : Orientation ℝ F (Fin d))
    (hF : finrank ℝ F = d) :
    (localHomologyIso R ω hF).inv ≫
        eqToHom (congrArg ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology R) h) =
      (localHomologyIso R (Orientation.reindex ℝ F (finCongr h) ω) (hF.trans h)).inv := by
  subst h
  simp

end Orientation

namespace ContinuousLinearEquiv

variable (k : Type w) [CommRing k]
  {F F' : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

/-- **Naturality of the identification of the orientation line with local homology.** For a
continuous linear equivalence `L : F ≃L[ℝ] F'`, the identification
`k ⊗ o_F' ≃ H_b'(F', F' ∖ {0}; k)`, `b' = dim F'`, after the base change of the identification
`o_F ≃ o_F'` along `L`, is the identification `k ⊗ o_F ≃ H_b(F, F ∖ {0}; k)` followed by the map
of pairs of `L` and the change of degree `b = b'`. -/
theorem baseChangeOrientationModuleLocalHomologyEquiv_orientationModuleEquiv (L : F ≃L[ℝ] F')
    (u : k ⊗[ℤ] orientationModule F) :
    baseChangeOrientationModuleLocalHomologyEquiv k F'
        (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _ u) =
      (eqToHom (congrArg ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F'))).singularHomology
          (𝟙_ (ModuleCat.{w} k))) L.toLinearEquiv.finrank_eq)).hom
        ((TopPair.singularHomologyMap L.complZeroPairIso.hom (𝟙_ (ModuleCat.{w} k))
          (finrank ℝ F)).hom (baseChangeOrientationModuleLocalHomologyEquiv k F u)) := by
  set ω := (Module.finBasis ℝ F).orientation
  obtain ⟨c, rfl⟩ := (Orientation.baseChangeOrientationModuleEquiv k ω).symm.surjective u
  rw [LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm,
    baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply,
    baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    reassoc_of% Orientation.localHomologyIso_inv_singularHomologyMap_complZeroPairIso_hom _ L ω rfl
      L.toLinearEquiv.finrank_eq.symm,
    Orientation.localHomologyIso_inv_comp_eqToHom, LinearEquiv.mapOrientation_apply]

end ContinuousLinearEquiv

namespace SymplecticGeometry

variable (k : Type w) [CommRing k]
  {F F' : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {Y Y' : Type w} [TopologicalSpace Y] [TopologicalSpace Y']

/-- **Naturality of the cross product with the orientation line in the linear factor.** For a
continuous linear equivalence `L : F ≃L[ℝ] F'` and a continuous map `g : Y → Y'` with
`g⁻¹ {y'} ⊆ {y}`, the map of local homology of `L × g : F × Y → F' × Y'`, followed by the change
of degree `dim F + a = dim F' + a`, carries the cross product with the orientation line of `F` at
`y` to the cross product with that of `F'` at `y'` after `M ⊗ g`, where `M : k ⊗ o_F ≃ k ⊗ o_F'` is
the base change of the identification of the orientation lines along `L`. -/
theorem eqToHom_comp_localHomologyMap_prodMap_comp_orientationLineCross (L : F ≃L[ℝ] F')
    (g : C(Y, Y')) {y : Y} {y' : Y'} (hg : g ⁻¹' {y'} ⊆ {y}) (a : ℕ) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({((0 : F'), y')} : Set (F' × Y'))) (congrArg (· + a) L.toLinearEquiv.finrank_eq))).hom ∘ₗ
      (localHomologyMap (ModuleCat.of k k) ((ContinuousMap.ofClass (L : F →L[ℝ] F')).prodMap g)
        (Set.preimage_prodMap_singleton_subset
          (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) hg)
        (finrank ℝ F + a)).hom ∘ₗ orientationLineCross k F y a =
      orientationLineCross k F' y' a ∘ₗ
        TensorProduct.map (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).toLinearMap
          (localHomologyMap (ModuleCat.of k k) g hg a).hom := by
  have hL0 : ContinuousMap.ofClass (L : F →L[ℝ] F') ⁻¹' {0} ⊆ {0} :=
    L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)
  -- the change of degree in the first factor of the cross product
  have hdeg : ∀ (m m' : ℕ) (h : m = m') (z : localHomology (A := ModuleCat.{w} k)
      (ModuleCat.of k k) ({(0 : F')} : Set F') m)
      (β : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y'} : Set Y') a),
      (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({((0 : F'), y')} : Set (F' × Y'))) (congrArg (· + a) h))).hom
        (localHomologyLinearCross k (0 : F') y' m a (z ⊗ₜ β)) =
      localHomologyLinearCross k (0 : F') y' m' a
        ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({(0 : F')} : Set F')) h)).hom z ⊗ₜ β) := by
    rintro m _ rfl z β
    simp
  have nat := localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCross k
    (ContinuousMap.ofClass (L : F →L[ℝ] F')) g hL0 hg (finrank ℝ F) a
  refine TensorProduct.ext' fun u β ↦ ?_
  have key := ConcreteCategory.congr_hom nat
    (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ β)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at key
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    orientationLineCross_tmul]
  rw [ContinuousLinearEquiv.baseChangeOrientationModuleLocalHomologyEquiv_orientationModuleEquiv,
    ← hdeg _ _ L.toLinearEquiv.finrank_eq,
    ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  exact congrArg _ key.symm

end SymplecticGeometry

end
