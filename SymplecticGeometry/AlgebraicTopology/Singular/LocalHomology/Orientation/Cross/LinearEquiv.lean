/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Line
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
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
For `F' = F`, `M` is multiplication by the sign of `det L`
(`LinearEquiv.orientationModuleEquiv_apply_eq_sign_det_smul`), and the statement becomes
`SymplecticGeometry.localHomologyMap_prodMap_comp_orientationLineCross`.
The same holds for the cross product of local homology along sets `{0} ⊆ F` and `S ⊆ Y`, sent to
the one along `{0} ⊆ F'` and `S' ⊆ Y'` when `g⁻¹ S' ⊆ S`
(`eqToHom_localHomologyMap_prodMap_localHomologyLinearCrossProd_orientationLine`),
with the same proof from the naturality of the cross product of local homology along sets.

The proof reduces it, by the naturality of the cross product of local homology classes, to the
case `Y` a point: the naturality along `L` of Tau Ceti's identification
`k ⊗ o_F ≃ H_b(F, F ∖ {0}; k)`, `b = dim F`
(`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`), which
`baseChangeOrientationModuleLocalHomologyEquiv_baseChange_orientationModuleEquiv`, in the
namespace `ContinuousLinearEquiv`, states.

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
  rw [L.baseChangeOrientationModuleLocalHomologyEquiv_baseChange_orientationModuleEquiv k,
    ← hdeg _ _ L.toLinearEquiv.finrank_eq,
    ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  exact congrArg _ key.symm

/-- **Naturality of the cross product with the orientation line along sets, in the linear
factor.** For a continuous linear equivalence `L : F ≃L[ℝ] F'`, a continuous map `g : Y → Y'` and
sets `S ⊆ Y`, `S' ⊆ Y'` with `g⁻¹ S' ⊆ S`, take the class of `H_b(F, F ∖ {0}; k)`, `b = dim F`,
that corresponds to `l ∈ k ⊗ o_F`, and its cross product along `{0}` and `S` with
`u ∈ Hₐ(Y, Y ∖ S; k)`. Its image under the map of local homology of `L × g`, read in degree
`dim F' + a`, is the cross product along `{0}` and `S'` of the class that corresponds to `M l` with
`g_* u`, where `M : k ⊗ o_F ≃ k ⊗ o_F'` is the base change of the identification of the
orientation lines along `L`. -/
theorem eqToHom_localHomologyMap_prodMap_localHomologyLinearCrossProd_orientationLine
    (L : F ≃L[ℝ] F') (g : C(Y, Y')) {S : Set Y} {S' : Set Y'} (hg : g ⁻¹' S' ⊆ S) (a : ℕ)
    (l : k ⊗[ℤ] orientationModule F)
    (u : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) S a) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({(0 : F')} ×ˢ S')) (congrArg (· + a) L.toLinearEquiv.finrank_eq))).hom
      ((localHomologyMap (ModuleCat.of k k) ((ContinuousMap.ofClass (L : F →L[ℝ] F')).prodMap g)
          (Set.preimage_prodMap_prod_subset
            (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) hg)
          (finrank ℝ F + a)).hom
        (localHomologyLinearCrossProd k {(0 : F)} S (finrank ℝ F) a
          (baseChangeOrientationModuleLocalHomologyEquiv k F l ⊗ₜ u))) =
      localHomologyLinearCrossProd k {(0 : F')} S' (finrank ℝ F') a
        (baseChangeOrientationModuleLocalHomologyEquiv k F'
            (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _ l) ⊗ₜ
          (localHomologyMap (ModuleCat.of k k) g hg a).hom u) := by
  have hL0 : ContinuousMap.ofClass (L : F →L[ℝ] F') ⁻¹' {0} ⊆ {0} :=
    L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)
  -- the change of degree in the first factor of the cross product
  have hdeg : ∀ (m m' : ℕ) (h : m = m') (z : localHomology (A := ModuleCat.{w} k)
      (ModuleCat.of k k) ({(0 : F')} : Set F') m)
      (β : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) S' a),
      (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({(0 : F')} ×ˢ S')) (congrArg (· + a) h))).hom
        (localHomologyLinearCrossProd k {(0 : F')} S' m a (z ⊗ₜ β)) =
      localHomologyLinearCrossProd k {(0 : F')} S' m' a
        ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({(0 : F')} : Set F')) h)).hom z ⊗ₜ β) := by
    rintro m _ rfl z β
    simp
  have key := ConcreteCategory.congr_hom
    (localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCrossProd k
      (ContinuousMap.ofClass (L : F →L[ℝ] F')) g hL0 hg (finrank ℝ F) a)
    (baseChangeOrientationModuleLocalHomologyEquiv k F l ⊗ₜ u)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at key
  rw [L.baseChangeOrientationModuleLocalHomologyEquiv_baseChange_orientationModuleEquiv k,
    ← hdeg _ _ L.toLinearEquiv.finrank_eq,
    ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  exact congrArg _ key.symm

variable (F) in
/-- **Naturality of the cross product with the orientation line under `L × g`**, for a linear
automorphism `L` of `F`. For a continuous map `g : Y → Y'` with `g⁻¹ {y'} ⊆ {y}`, the map of local
homology induced by `L × g : F × Y → F × Y'` carries the cross product with the orientation line at
`y` to the sign of `det L` times the cross product at `y'` after the map of `g` on the second
factor. This is `SymplecticGeometry.eqToHom_comp_localHomologyMap_prodMap_comp_orientationLineCross`
for `F' = F`, where `L` acts on `o_F` by the sign of its determinant
(`LinearEquiv.orientationModuleEquiv_apply_eq_sign_det_smul`). -/
theorem localHomologyMap_prodMap_comp_orientationLineCross (L : F ≃L[ℝ] F) (g : C(Y, Y'))
    {y : Y} {y' : Y'} (hg : g ⁻¹' {y'} ⊆ {y}) (a : ℕ) :
    (localHomologyMap (ModuleCat.of k k) ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g)
        (Set.preimage_prodMap_singleton_subset
          (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) hg)
        (finrank ℝ F + a)).hom ∘ₗ orientationLineCross k F y a =
      (SignType.sign (L : F →L[ℝ] F).det : ℤ) •
        (orientationLineCross k F y' a ∘ₗ
          (localHomologyMap (ModuleCat.of k k) g hg a).hom.lTensor _) := by
  have h := eqToHom_comp_localHomologyMap_prodMap_comp_orientationLineCross k L g hg a
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_comp] at h
  rw [h]
  refine TensorProduct.ext' fun u β ↦ ?_
  induction u using TensorProduct.inductionOn with
  | tmul c x =>
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
      LinearEquiv.baseChange_tmul, LinearEquiv.orientationModuleEquiv_apply_eq_sign_det_smul,
      LinearMap.smul_apply, LinearMap.lTensor_tmul]
    simp only [ContinuousLinearMap.det, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
    cases SignType.sign (LinearMap.det (L.toLinearEquiv : F →ₗ[ℝ] F)) <;>
      simp [TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]

end SymplecticGeometry

end
