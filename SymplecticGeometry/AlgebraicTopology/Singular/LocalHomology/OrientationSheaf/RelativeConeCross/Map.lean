/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Map
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.CycleCross.Map
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.OrientationModule
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear
import TauCeti.Data.SignType.Basic

/-!
# Naturality of the cross product with the orientation line on relative cones

Let `k` be a commutative ring, `F` a finite-dimensional real normed space of dimension `b`, with
integral orientation line `o_F`, and `L : F ≃L[ℝ] F` a continuous linear automorphism. This file
shows that the cross product with the orientation line on `𝓗⁰` of relative cones along a support
map (`SymplecticGeometry.relativeConeOrientationLineCrossOf`) is natural under `L × g`, for a
continuous map `g : M → M'` that sends `N` into `N'`, with `g ⁻¹' Z' K ⊆ Z K` for every `K`
(`homologyMap_relativeConeKPresheafOfMap_comp_relativeConeOrientationLineCrossOf_app`).
On the side of `Hom_k(k ⊗ o_F, -)`, the map of `L` is precomposition with the inverse of the
automorphism `λ` of `k ⊗ o_F` that `L` induces. This is the relative cone form of
`SymplecticGeometry.localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app`.

The proof follows the definition: the cross product with the relative cycle
`e = SymplecticGeometry.orientationCycle` is natural in both factors
(`SymplecticGeometry.relativeConeKPresheafOfCycleCross_comp_relativeConeKPresheafOfMap`), and turns
`L × g` into `g` followed by the cross product with `L_* e`. The class of `L_* e` is
`sign (det L)` times that of `e`
(`SymplecticGeometry.exists_orientationCycle_comp_localChainMap_f_eq`, from
`baseChangeOrientationModuleLocalHomologyEquiv_baseChange_orientationModuleEquiv`, in the
namespace `ContinuousLinearEquiv`, and
`LinearEquiv.baseChange_orientationModuleEquiv_apply_eq_sign_det_smul`), and on `H⁰` the
cross product depends only on the class of the cycle and is additive in it
(`SymplecticGeometry.whiskerRight_relativeConeKPresheafOfCycleCross_homologyFunctor_eq`,
`SymplecticGeometry.relativeConeKPresheafOfCycleCross_zsmul`). Precomposition with `λ⁻¹` is
multiplication by the same sign, so the two signs cancel.

## Main results

* `SymplecticGeometry.exists_orientationCycle_comp_localChainMap_f_eq`: the push-forward of
  `SymplecticGeometry.orientationCycle` along `L` is `sign (det L)` times it, up to a boundary.
* `homologyMap_relativeConeKPresheafOfMap_comp_relativeConeOrientationLineCrossOf_app`:
  naturality of `SymplecticGeometry.relativeConeOrientationLineCrossOf` under `L × g`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the relative cross
  product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Lemma A.6.4, for the relative
  cone, and Section 4.1, for the identifications of orientation lines along isomorphisms.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite Set Module HomologicalComplex
  TopologicalSpace
open scoped TensorProduct

universe w

namespace SymplecticGeometry

open TauCeti

variable (k : Type w) [CommRing k] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- **The push-forward of `SymplecticGeometry.orientationCycle` along a linear automorphism.**
For a continuous linear automorphism `L` of `F`, the image of the relative cycle
`SymplecticGeometry.orientationCycle` under the chain map of pairs that `L` induces is
`sign (det L)` times `SymplecticGeometry.orientationCycle`, plus a boundary. -/
theorem exists_orientationCycle_comp_localChainMap_f_eq (L : F ≃L[ℝ] F) :
    ∃ h : 𝟙_ (ModuleCat.{w} k) ⟶
        (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).X (finrank ℝ F + 1),
      orientationCycle k F ≫ (localChainMap (𝟙_ (ModuleCat.{w} k))
          (ContinuousMap.ofClass (L : F →L[ℝ] F))
          (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L))).f (finrank ℝ F) =
        (SignType.sign (LinearMap.det (L : F →ₗ[ℝ] F)) : ℤ) • orientationCycle k F +
          h ≫ (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).d (finrank ℝ F + 1)
            (finrank ℝ F) := by
  set C := localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)
  have hφ := homologyMap_localChainMap (𝟙_ (ModuleCat.{w} k))
    (ContinuousMap.ofClass (L : F →L[ℝ] F))
    (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) (finrank ℝ F)
  set φ := localChainMap (𝟙_ (ModuleCat.{w} k)) (ContinuousMap.ofClass (L : F →L[ℝ] F))
    (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L))
  set σ : ℤ := (SignType.sign (LinearMap.det (L : F →ₗ[ℝ] F)) : ℤ)
  -- the class of `L_* e` is the image of that of `e`
  have hcls : C.liftCycles (orientationCycle k F ≫ φ.f (finrank ℝ F)) _ rfl
        (comp_localChainMap_f_comp_d _ (orientationCycle_comp_d k F) _ _ _) ≫ C.homologyπ _ =
      (C.liftCycles (orientationCycle k F) _ rfl (orientationCycle_comp_d k F _) ≫
        C.homologyπ _) ≫ homologyMap φ (finrank ℝ F) := by
    rw [Category.assoc, homologyπ_naturality, ← Category.assoc, liftCycles_comp_cyclesMap]
  -- and that image is `σ` times the class of `e`
  have hL := L.baseChangeOrientationModuleLocalHomologyEquiv_baseChange_orientationModuleEquiv k
    (1 ⊗ₜ orientationModuleBasis F ())
  rw [LinearEquiv.baseChange_orientationModuleEquiv_apply_eq_sign_det_smul, map_zsmul, eqToHom_refl,
    ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap] at hL
  have h1 := ConcreteCategory.congr_hom hcls (1 : k)
  rw [liftCycles_orientationCycle_comp_homologyπ, hφ] at h1
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom] at h1
  -- `erw`: the `1` lies in `𝟙_ (ModuleCat k)`, which is `k` only by unfolding
  erw [LinearMap.toSpanSingleton_apply, one_smul] at h1
  rw [ModuleCat.hom_id, LinearMap.id_apply] at hL
  have h2 := ConcreteCategory.congr_hom (liftCycles_orientationCycle_comp_homologyπ k F) (1 : k)
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom] at h2
  -- `erw`: as for `h1`
  erw [LinearMap.toSpanSingleton_apply, one_smul] at h2
  obtain ⟨y, hy⟩ := (C.moduleCat_homologyπ_eq_iff (m := finrank ℝ F + 1) (by simp)
    ((C.liftCycles (orientationCycle k F ≫ φ.f (finrank ℝ F)) _ rfl
        (comp_localChainMap_f_comp_d _ (orientationCycle_comp_d k F) _ _ _)).hom (1 : k))
    (σ • (C.liftCycles (orientationCycle k F) _ rfl (orientationCycle_comp_d k F _)).hom
      (1 : k))).1 (by
    rw [map_zsmul]
    exact (h1.trans hL.symm).trans (congrArg (σ • ·) h2.symm))
  have e1 := ConcreteCategory.congr_hom (C.liftCycles_i (orientationCycle k F ≫ φ.f (finrank ℝ F))
    _ rfl (comp_localChainMap_f_comp_d _ (orientationCycle_comp_d k F) _ _ _)) (1 : k)
  have e2 := ConcreteCategory.congr_hom (C.liftCycles_i (orientationCycle k F) _ rfl
    (orientationCycle_comp_d k F _)) (1 : k)
  rw [ConcreteCategory.comp_apply] at e1 e2
  rw [map_zsmul, e1, e2] at hy
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k _ y), ModuleCat.hom_ext
    (LinearMap.ext_ring ?_)⟩
  rw [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  -- `erw`: as for `h1`
  erw [LinearMap.toSpanSingleton_apply, one_smul]
  rw [hy, add_sub_cancel, ConcreteCategory.comp_apply]

variable (F) in
/-- Precomposition with the inverse of the automorphism of `k ⊗ o_F` that a linear automorphism
`L` of `F` induces, after the map `Y ⟶ Hom_k(k ⊗ o_F, Y)` of
`SymplecticGeometry.relativeConeOrientationLineCrossOf`, is `sign (det L)` times that map. -/
private lemma unitNatIsoOfIsoUnit_hom_app_comp_pre_app_orientationModuleEquiv (L : F ≃L[ℝ] F)
    (Y : ModuleCat.{w} k) :
    (unitNatIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).hom.app Y ≫
        (pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap)).app Y =
      (SignType.sign (LinearMap.det (L : F →ₗ[ℝ] F)) : ℤ) •
        (unitNatIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).hom.app Y := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_))
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.pre_app_hom_apply,
    ConcreteCategory.hom_ofHom, LinearEquiv.coe_toLinearMap,
    LinearEquiv.baseChange_orientationModuleEquiv_symm_apply_eq_sign_det_smul,
    unitNatIsoOfIsoUnit_baseChangeOrientationModuleIsoUnit_hom_app_apply, map_zsmul,
    ModuleCat.hom_zsmul, LinearMap.smul_apply, smul_assoc]
  -- `exact`: integer multiples in `Hom_k(k ⊗ o_F, Y)` are pointwise only by unfolding
  exact congrArg (_ • ·)
    (unitNatIsoOfIsoUnit_baseChangeOrientationModuleIsoUnit_hom_app_apply k F Y y l).symm

variable {M M' : Type w} [TopologicalSpace M] [TopologicalSpace M'] {N : Set M} {N' : Set M'}
  (p : ℕ) {W : TopCat.{w}} (Z : Compacts W →o Set M) (Z' : Compacts W →o Set M')

/-- **Naturality of the cross product with the orientation line on `𝓗⁰` of relative cones under
`L × g`.** Let `L : F ≃L[ℝ] F` be a continuous linear automorphism, `λ` the base change to
`k ⊗ o_F` of the automorphism of `o_F` that `L` induces, and `g : M → M'` a continuous map that
sends `N` into `N'`, with `g ⁻¹' Z' K ⊆ Z K` for every `K`. At a compact set `K`, `H⁰` of the
map of relative cones of `N ⊆ M` and `N' ⊆ M'` induced by `g`, followed by the cross product with
the orientation line along `Z'`, is the cross product with the orientation line along `Z`,
followed by postcomposition with `H⁰` of the map of relative cones of `univ ×ˢ N ⊆ F × M` and
`univ ×ˢ N' ⊆ F × M'` induced by `L × g` and by precomposition with `λ⁻¹`. -/
theorem homologyMap_relativeConeKPresheafOfMap_comp_relativeConeOrientationLineCrossOf_app
    (L : F ≃L[ℝ] F) (g : C(M, M')) (hN : MapsTo g N N') (hZ : ∀ K, g ⁻¹' Z' K ⊆ Z K)
    (K : (Compacts W)ᵒᵖ) :
    homologyMap ((relativeConeKPresheafOfMap g hN hZ p (ModuleCat.of k k)).app K) 0 ≫
        (relativeConeOrientationLineCrossOf k F N' p Z').app K =
      (relativeConeOrientationLineCrossOf k F N p Z).app K ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          (homologyMap ((relativeConeKPresheafOfMap
            ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g)
            ((ContinuousMap.ofClass (L : F →L[ℝ] F)).mapsTo_prodMap_univ_prod hN)
            (preimage_prodMap_prodSupportOf_subset
              (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) hZ)
            (finrank ℝ F + p) (ModuleCat.of k k)).app K) 0) ≫
        (pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap)).app _ := by
  have hL0 : ContinuousMap.ofClass (L : F →L[ℝ] F) ⁻¹' {0} ⊆ {0} :=
    L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)
  obtain ⟨h, hh⟩ := exists_orientationCycle_comp_localChainMap_f_eq k L
  -- `L × g` moves past the cross product with `e`, turning it into the cross product with `L_* e`
  have hnat := congrArg (homologyMap · 0) (NatTrans.congr_app
    (relativeConeKPresheafOfCycleCross_comp_relativeConeKPresheafOfMap (λ_ (ModuleCat.of k k)).hom
      (orientationCycle k F) (orientationCycle_comp_d k F) _ hL0 g hN hZ p) K)
  simp only [NatTrans.comp_app, homologyMap_comp] at hnat
  -- on `H⁰`, the cross product with `L_* e` is `sign (det L)` times the one with `e`
  have hcls := NatTrans.congr_app
    (whiskerRight_relativeConeKPresheafOfCycleCross_homologyFunctor_eq (λ_ (ModuleCat.of k k)).hom
      (comp_localChainMap_f_comp_d _ (orientationCycle_comp_d k F) _ hL0) N' Z' p
      (fun j ↦ by rw [Preadditive.zsmul_comp, orientationCycle_comp_d, smul_zero]) h hh 0) K
  rw [relativeConeKPresheafOfCycleCross_zsmul _ _ (orientationCycle_comp_d k F),
    Functor.whiskerRight_app, Functor.whiskerRight_app, NatTrans.app_zsmul, Functor.map_zsmul,
    homologyFunctor_map, homologyFunctor_map] at hcls
  -- the objects between the maps agree only by unfolding the K-presheaves, so the steps are
  -- combined by a general identity in `ModuleCat k`, applied by `exact`
  have G : ∀ {X₀ X₁ X₂ X₃ Y₁ Y₂ : ModuleCat.{w} k} {s σ : ℤ} {e : X₀ ⟶ X₁} {a' : X₁ ⟶ X₂}
      {u' : X₂ ⟶ X₃} {a : X₀ ⟶ Y₁} {u : Y₁ ⟶ Y₂} {m : Y₁ ⟶ X₂} {i : Y₂ ⟶ X₃} {q : X₃ ⟶ X₃}
      {b : X₁ ⟶ X₂}, σ * σ = 1 → a ≫ m = e ≫ b → b = σ • a' → u ≫ i = m ≫ u' →
      u' ≫ q = σ • u' → e ≫ (s • (a' ≫ u')) = (s • (a ≫ u)) ≫ i ≫ q := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hσ hn hb hu hq
    subst hb
    rw [Preadditive.zsmul_comp, Category.assoc, reassoc_of% hu, hq, Preadditive.comp_zsmul,
      reassoc_of% hn]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
    rw [hσ, mul_one]
  rw [relativeConeOrientationLineCrossOf_app, relativeConeOrientationLineCrossOf_app]
  exact G (coe_sign_mul_coe_sign_of_ne_zero (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero)
    hnat hcls ((unitNatIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).hom.naturality _).symm
    (unitNatIsoOfIsoUnit_hom_app_comp_pre_app_orientationModuleEquiv k F L _)

end SymplecticGeometry

end
