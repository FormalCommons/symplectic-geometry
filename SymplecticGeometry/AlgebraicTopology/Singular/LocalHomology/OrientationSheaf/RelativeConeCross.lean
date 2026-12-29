/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.BaseChangeIsoUnit
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ZeroSectionCross
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.CycleCross
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CycleCrossHomology

/-!
# The cross product with the orientation line on `𝓗⁰` of relative cones

Let `k` be a commutative ring, `F` a finite-dimensional real normed space of dimension `b`, with
integral orientation line `o_F`, `L = k ⊗ o_F`, and `z : M → F × M` the zero section
(`TopCat.zeroSectionProd`). Let `N` be any subset of a space `M` and `p : ℕ`. This file builds the
cross product with the orientation line of `F` on the cohomology in degree `0` of the relative
cone K-presheaves, a morphism of K-presheaves of `k`-modules on `M`

`K ↦ H⁰(Cone(N ⊆ M)_p (K))  ⟶  K ↦ Hom_k(L, H⁰(Cone(univ ×ˢ N ⊆ F × M)_(b+p) (z K)))`

(`SymplecticGeometry.relativeConeOrientationLineCross`), curried in `L` as
`SymplecticGeometry.orientationLineCrossKPresheafHom` is.

It is built from the cross product with a relative cycle on relative cones,
`SymplecticGeometry.relativeConeKPresheafZeroSectionCross`, for the coefficient map `λ_`: the
generator `g` of `o_F` selected by the identity chart (`TauCeti.orientationModuleBasis`) gives the
class `[g] ∈ H_b(F, F ∖ {0}; k)` (Tau Ceti's
`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`),
of which `SymplecticGeometry.orientationCycle` is a chosen representing relative cycle `e`. Then
a class `u` goes to the map `l ↦ c(l) • (-1)^(b p) • H⁰(e × -)(u)`, where `c` is the coordinate of
`L` along `1 ⊗ g` (`TauCeti.baseChangeOrientationModuleEquivSelf`). The sign `(-1)^(b p)` cancels
the one that the cross product with a relative cycle carries on homology
(`SymplecticGeometry.localChainKPresheafCycleCross_homologyMap_app_eq`), so that on the relative
term the morphism is exactly `orientationLineCrossKPresheafHom`
(`SymplecticGeometry.mappingConeInr_comp_relativeConeOrientationLineCross`).

Nothing here uses a manifold structure.

## Main definitions

* `SymplecticGeometry.orientationCycle`: a relative cycle of `(F, F ∖ {0})` whose class is that
  of the generator of the orientation line.
* `SymplecticGeometry.relativeConeOrientationLineCross`: the cross product with the orientation
  line on `𝓗⁰` of relative cones.

## Main results

* `SymplecticGeometry.relativeConeOrientationLineCross_app_apply`: its value on a class.
* `SymplecticGeometry.mappingConeInr_comp_relativeConeOrientationLineCross`: its square with the
  relative term, whose other side is `SymplecticGeometry.orientationLineCrossKPresheafHom`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the relative cross
  product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Lemma A.6.4, for the relative
  cone.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite Set Module HomologicalComplex
  TopologicalSpace
open scoped TensorProduct

universe w

namespace SymplecticGeometry

open TauCeti
open TopCat (zeroSectionProd)

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The class of `H_b(F, F ∖ {0}; k)`, `b = dim F`, of the generator of the orientation line
selected by the identity chart is the class of a relative cycle. -/
lemma exists_homologyπ_eq_orientationClass :
    ∃ x : (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).cycles (finrank ℝ F),
      ((localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).homologyπ (finrank ℝ F)).hom x =
        baseChangeOrientationModuleLocalHomologyEquiv k F (1 ⊗ₜ orientationModuleBasis F ()) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance _

/-- **A relative cycle representing the orientation line.** A relative cycle of `(F, F ∖ {0})`,
of degree `b = dim F` and with coefficients in `k`, whose class is that of the generator of the
orientation line selected by the identity chart (`TauCeti.orientationModuleBasis`), under Tau
Ceti's `TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`. It is a chosen one. -/
def orientationCycle :
    𝟙_ (ModuleCat.{w} k) ⟶
      (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).X (finrank ℝ F) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k _
      (exists_homologyπ_eq_orientationClass k F).choose) ≫
    (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).iCycles (finrank ℝ F)

/-- `SymplecticGeometry.orientationCycle` is a relative cycle. -/
lemma orientationCycle_comp_d (j : ℕ) :
    orientationCycle k F ≫ (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).d _ j = 0 := by
  rw [orientationCycle, Category.assoc, iCycles_d, comp_zero]

/-- The class of `SymplecticGeometry.orientationCycle` is that of the generator of the
orientation line, as a map out of `k`. -/
lemma liftCycles_orientationCycle_comp_homologyπ :
    (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).liftCycles (orientationCycle k F) _
        rfl (orientationCycle_comp_d k F _) ≫
      (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).homologyπ (finrank ℝ F) =
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _
      (baseChangeOrientationModuleLocalHomologyEquiv k F (1 ⊗ₜ orientationModuleBasis F ()))) := by
  have h : (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).liftCycles
      (orientationCycle k F) _ rfl (orientationCycle_comp_d k F _) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton k _
        (exists_homologyπ_eq_orientationClass k F).choose) := by
    rw [← cancel_mono (iCycles _ _), liftCycles_i, orientationCycle]
  rw [h]
  ext
  simpa using (exists_homologyπ_eq_orientationClass k F).choose_spec

variable {M : Type w} [TopologicalSpace M] (N : Set M) (p : ℕ)

/-- The cross product with `SymplecticGeometry.orientationCycle` on relative cones, for the
coefficient map `λ_`, on `𝓗⁰`. -/
private abbrev relativeConeOrientationCycleCross :=
  Functor.whiskerRight (relativeConeKPresheafZeroSectionCross N (ModuleCat.of k k) F p
      (λ_ (ModuleCat.of k k)).hom (orientationCycle k F) (orientationCycle_comp_d k F))
    (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)

/-- The map `X ⟶ Hom_k(L, X)`, `x ↦ (l ↦ c(l) • x)`, for the coordinate `c` of `L = k ⊗ o_F`
along the generator selected by the identity chart. -/
private abbrev orientationCoordIhom (X : ModuleCat.{w} k) :
    X ⟶ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).obj X :=
  curry ((baseChangeOrientationModuleIsoUnit F k).hom ▷ X ≫ (λ_ X).hom)

private lemma orientationCoordIhom_naturality {X Y : ModuleCat.{w} k} (g : X ⟶ Y) :
    g ≫ orientationCoordIhom k F Y =
      orientationCoordIhom k F X ≫ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map g := by
  rw [← curry_natural_left, ← curry_natural_right, whisker_exchange_assoc, Category.assoc]
  exact congrArg (fun h ↦ curry (_ ≫ h)) (leftUnitor_naturality g)

/-- **The cross product with the orientation line of `F` on `𝓗⁰` of relative cones.** For a
subset `N` of a space `M` and `p : ℕ`, the morphism of K-presheaves of `k`-modules on `M` from
`K ↦ H⁰` of the relative cone of `N ⊆ M` in degree `p` to `K ↦ Hom_k(L, H⁰)` of the relative cone
of `univ ×ˢ N ⊆ F × M` in degree `dim F + p` at `z(K)`, with `L = k ⊗ o_F`. It sends `u` to
`l ↦ c(l) • (-1)^(dim F · p) • H⁰(e × -)(u)`, for the relative cycle
`e = SymplecticGeometry.orientationCycle` of the generator `g` selected by the identity chart and
the coordinate `c` of `L` along `1 ⊗ g`
(`SymplecticGeometry.relativeConeOrientationLineCross_app_apply`). -/
def relativeConeOrientationLineCross :
    relativeConeKPresheafOf (ModuleCat.of k k) N (Compacts.coeOrderHom (TopCat.of M)) p ⋙
        homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ⟶
      ((TopCat.KPresheaf.pullback (zeroSectionProd F M)).obj
          (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
            (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + p)) ⋙
        homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) ⋙
        ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) where
  app K := ((-1 : ℤ) ^ (finrank ℝ F * p)) •
    ((relativeConeOrientationCycleCross k F N p).app K ≫ orientationCoordIhom k F _)
  naturality K K' f := by
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
      (relativeConeOrientationCycleCross k F N p).naturality_assoc]
    exact congrArg (fun h ↦ _ • (_ ≫ h)) (orientationCoordIhom_naturality k F _)

/-- **The value of `SymplecticGeometry.relativeConeOrientationLineCross`**: it sends a class `u`
to the map `l ↦ c(l) • (-1)^(dim F · p) • H⁰(e × -)(u)`, for the cross product with the relative
cycle `e = SymplecticGeometry.orientationCycle` on relative cones and the coordinate `c` of
`k ⊗ o_F` (`TauCeti.baseChangeOrientationModuleEquivSelf`). -/
theorem relativeConeOrientationLineCross_app_apply (K : (Compacts (TopCat.of M))ᵒᵖ)
    (u : ((relativeConeKPresheafOf (ModuleCat.of k k) N (Compacts.coeOrderHom (TopCat.of M))
      p).obj K).homology 0)
    (l : k ⊗[ℤ] orientationModule F) :
    (((relativeConeOrientationLineCross k F N p).app K).hom u).hom l =
      (baseChangeOrientationModuleEquivSelf F k l * (-1 : ℤ) ^ (finrank ℝ F * p) : k) •
        (homologyMap ((relativeConeKPresheafZeroSectionCross N (ModuleCat.of k k) F p
          (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
          (orientationCycle_comp_d k F)).app K) 0).hom u := by
  have h : (relativeConeOrientationLineCross k F N p).app K = (-1 : ℤ) ^ (finrank ℝ F * p) •
      ((relativeConeOrientationCycleCross k F N p).app K ≫ orientationCoordIhom k F _) := rfl
  rw [h]
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← Int.cast_smul_eq_zsmul k, ModuleCat.ihom_hom_smul_apply, ModuleCat.monoidalClosed_curry]
  rw [mul_comm (baseChangeOrientationModuleEquivSelf F k l), mul_smul, ← Int.cast_pow]
  -- The left unitor of `ModuleCat k` sends `c ⊗ x` to `c • x`.
  congr 1
  rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, baseChangeOrientationModuleIsoUnit_hom,
    ConcreteCategory.hom_ofHom, LinearEquiv.coe_toLinearMap, Functor.whiskerRight_app,
    homologyFunctor_map]

/-- `𝓗⁰` of relative cones of `N' ⊆ X'` along equal support maps `Z₁ = Z₂`, read through local
homology, agree through the identification of the cones and, on local homology, the restriction
from `Z₁ K` to `Z₂ K`; stated after any morphism `g` out of the second. -/
private lemma extendHomologyIso_inv_comp_homologyMap_inr_comp_eqToHom {X' : Type w}
    [TopologicalSpace X'] (N' : Set X') {W : TopCat.{w}} {Z₁ Z₂ : Compacts W →o Set X'}
    (hZ : Z₁ = Z₂) (q : ℤ) (n : ℕ) (hi : q - n = 0) (K : (Compacts W)ᵒᵖ)
    {Y : ModuleCat.{w} k}
    (g : ((relativeConeKPresheafOf (ModuleCat.of k k) N' Z₂ q).obj K).homology 0 ⟶ Y) :
    ((localChainComplex (ModuleCat.of k k) (Z₁ K.unop)).extendHomologyIso
        (ComplexShape.embeddingUpIntLE q) hi).inv ≫
      homologyMap ((NatTrans.mappingConeInr
        (relativeConeInclusion (ModuleCat.of k k) N' Z₁ q)).app K) 0 ≫
      homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf (ModuleCat.of k k) N' · q) hZ)).app
        K) 0 ≫ g =
    localHomologyRestriction (ModuleCat.of k k) (congrArg (· K.unop) hZ).symm.subset n ≫
      ((localChainComplex (ModuleCat.of k k) (Z₂ K.unop)).extendHomologyIso
        (ComplexShape.embeddingUpIntLE q) hi).inv ≫
      homologyMap ((NatTrans.mappingConeInr
        (relativeConeInclusion (ModuleCat.of k k) N' Z₂ q)).app K) 0 ≫ g := by
  subst hZ
  rw [eqToHom_refl, NatTrans.id_app, homologyMap_id, localHomologyRestriction_refl]
  exact (congrArg (_ ≫ _ ≫ ·) (Category.id_comp g)).trans (Category.id_comp _).symm

/-- The cross product with `SymplecticGeometry.orientationCycle` on the relative term, on
`H⁰` read as local homology: `(-1)^(b p)` times the cross product with the class of the generator,
in degree `b + p`. -/
@[reassoc]
private lemma localChainKPresheafHomologyIsoOf_inv_app_comp_homologyMap_orientationCycleCross
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (Compacts.coeOrderHom (TopCat.of M)) p p
        (sub_self _)).inv.app K ≫
      homologyMap ((localChainKPresheafCycleCross (λ_ (ModuleCat.of k k)).hom
        (orientationCycle k F) (orientationCycle_comp_d k F)
        (Compacts.coeOrderHom (TopCat.of M)) p).app K) 0 =
    (((-1 : ℤ) ^ (finrank ℝ F * p)) • ((λ_ _).inv ≫
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k _
        (baseChangeOrientationModuleLocalHomologyEquiv k F
          (1 ⊗ₜ orientationModuleBasis F ()))) ▷ _) ≫
        localHomologyLinearCrossProd k {(0 : F)} (K.unop : Set M) (finrank ℝ F) p)) ≫
      (localChainKPresheafHomologyIsoOf (ModuleCat.of k k)
        (prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M))) (finrank ℝ F + p)
        (finrank ℝ F + p) (by push_cast; ring)).inv.app K := by
  have h : ∀ n (hn : p + finrank ℝ F = n) (hi : (finrank ℝ F : ℤ) + p - (n : ℕ) = 0),
      (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (Compacts.coeOrderHom (TopCat.of M))
          p p (sub_self _)).inv.app K ≫
        homologyMap ((localChainKPresheafCycleCross (λ_ (𝟙_ (ModuleCat.{w} k))).hom
          (orientationCycle k F) (orientationCycle_comp_d k F)
          (Compacts.coeOrderHom (TopCat.of M)) p).app K) 0 ≫
        (localChainKPresheafHomologyIsoOf (ModuleCat.of k k)
          (prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M))) (finrank ℝ F + p) n
          hi).hom.app K =
      ((-1 : ℤ) ^ (finrank ℝ F * p)) • ((λ_ _).inv ≫
        (((localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).liftCycles
          (orientationCycle k F) _ rfl (orientationCycle_comp_d k F _) ≫
          (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).homologyπ _) ▷ _) ≫
        localHomologyMulCross (λ_ (𝟙_ (ModuleCat.{w} k))).hom {(0 : F)} (K.unop : Set M)
          (finrank ℝ F) p n (by omega)) := by
    intro n hn hi
    subst hn
    exact localChainKPresheafCycleCross_homologyMap_app_eq (λ_ (𝟙_ (ModuleCat.{w} k))).hom
      (orientationCycle k F) (orientationCycle_comp_d k F) (Compacts.coeOrderHom (TopCat.of M)) p K
      p (sub_self _) hi
  have hm := h (finrank ℝ F + p) (Nat.add_comm _ _) (by push_cast; ring)
  rw [liftCycles_orientationCycle_comp_homologyπ, ← Category.assoc, ← Iso.app_hom
    ] at hm
  replace hm := (Iso.eq_comp_inv _).2 hm
  rw [Iso.app_inv] at hm
  rw [localHomologyLinearCrossProd_def]
  exact hm

/-- On the relative term, the cross product with `SymplecticGeometry.orientationCycle` on
relative cones is that on the relative chains of `M`, followed by `inr` and the identification of
the target with the pullback along the zero section. -/
private lemma homologyMap_inr_comp_homologyMap_relativeConeKPresheafZeroSectionCross
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) N
        (Compacts.coeOrderHom (TopCat.of M)) p)).app K) 0 ≫
      homologyMap ((relativeConeKPresheafZeroSectionCross N (ModuleCat.of k k) F p
        (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
        (orientationCycle_comp_d k F)).app K) 0 =
    homologyMap ((localChainKPresheafCycleCross (λ_ (ModuleCat.of k k)).hom
        (orientationCycle k F) (orientationCycle_comp_d k F)
        (Compacts.coeOrderHom (TopCat.of M)) p).app K) 0 ≫
      homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) (univ ×ˢ N)
        (prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M))) (finrank ℝ F + p))).app K)
        0 ≫
      homologyMap ((eqToHom (pullback_obj_relativeConeKPresheafOf_zeroSectionProd
        (ModuleCat.of k k) F (finrank ℝ F + p) (univ ×ˢ N)).symm).app K) 0 := by
  refine (homologyMap_comp ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) N
      (Compacts.coeOrderHom (TopCat.of M)) p)).app K)
    ((relativeConeKPresheafZeroSectionCross N (ModuleCat.of k k) F p (λ_ (ModuleCat.of k k)).hom
      (orientationCycle k F) (orientationCycle_comp_d k F)).app K) 0).symm.trans
    ((congrArg (homologyMap · 0) ?_).trans ((homologyMap_comp _ _ 0).trans
      (congrArg _ (homologyMap_comp _ _ 0))))
  rw [relativeConeKPresheafZeroSectionCross_def]
  exact NatTrans.congr_app
    (mappingConeInr_comp_relativeConeKPresheafOfCycleCross_assoc (λ_ (ModuleCat.of k k)).hom
      (orientationCycle k F) (orientationCycle_comp_d k F) N (Compacts.coeOrderHom (TopCat.of M)) p
      (eqToHom (pullback_obj_relativeConeKPresheafOf_zeroSectionProd
        (ModuleCat.of k k) F (finrank ℝ F + p) (univ ×ˢ N)).symm)) K

/-- The square with the relative term, on elements. -/
private lemma relativeConeOrientationLineCross_app_inr_apply (K : (Compacts (TopCat.of M))ᵒᵖ)
    (v : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (K.unop : Set M) p)
    (l : k ⊗[ℤ] orientationModule F) :
    (((relativeConeOrientationLineCross k F N p).app K).hom
      ((homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) N
        (Compacts.coeOrderHom (TopCat.of M)) p)).app K) 0).hom
        (((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (Compacts.coeOrderHom (TopCat.of M))
          p p (sub_self _)).inv.app K).hom v))).hom l =
    (homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) (univ ×ˢ N)
        (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + p))).app
        (op (Compacts.map (zeroSectionProd F M)
          (zeroSectionProd F M).hom.continuous K.unop))) 0).hom
      (((localChainComplex (ModuleCat.of k k)
        (zeroSectionProd F M '' (K.unop : Set M))).extendHomologyIso
          (ComplexShape.embeddingUpIntLE (finrank ℝ F + p))
          (show (finrank ℝ F + p : ℤ) - (finrank ℝ F + p : ℕ) = 0 by push_cast; ring)).inv.hom
        (localHomologyRestriction (ModuleCat.of k k)
          (TopCat.image_zeroSectionProd F (K.unop : Set M)).subset (finrank ℝ F + p)
          (localHomologyLinearCrossProd k {(0 : F)} (K.unop : Set M) (finrank ℝ F) p
            (baseChangeOrientationModuleLocalHomologyEquiv k F l ⊗ₜ v)))) := by
  refine (relativeConeOrientationLineCross_app_apply k F N p K _ l).trans ?_
  have E := (congrArg (_ ≫ ·)
    (homologyMap_inr_comp_homologyMap_relativeConeKPresheafZeroSectionCross k F N p K)).trans
    (localChainKPresheafHomologyIsoOf_inv_app_comp_homologyMap_orientationCycleCross_assoc
      k F p K _)
  have hP : eqToHom (pullback_obj_relativeConeKPresheafOf_zeroSectionProd (ModuleCat.of k k) F
      (finrank ℝ F + p) (univ ×ˢ N)).symm =
      eqToHom (congrArg (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N) ·
        (finrank ℝ F + p)) (coeOrderHom_comp_map_zeroSectionProd F).symm) ≫
      eqToHom (pullback_obj_relativeConeKPresheafOf (R := ModuleCat.of k k) (N := univ ×ˢ N)
        (p := finrank ℝ F + p) (Compacts.coeOrderHom (TopCat.of (F × M)))
        (zeroSectionProd F M)).symm := by
    rw [eqToHom_trans]
  have hT2 := congrArg (homologyMap · 0) (NatTrans.congr_app
    (mappingConeInr_comp_eqToHom_pullback_obj_relativeConeKPresheafOf (R := ModuleCat.of k k)
      (N := univ ×ˢ N) (p := finrank ℝ F + p) (Compacts.coeOrderHom (TopCat.of (F × M)))
      (zeroSectionProd F M)) K)
  have hT1 := extendHomologyIso_inv_comp_homologyMap_inr_comp_eqToHom k (univ ×ˢ N)
    (coeOrderHom_comp_map_zeroSectionProd F).symm (finrank ℝ F + p) (finrank ℝ F + p)
    (by push_cast; ring) K (homologyMap ((eqToHom (pullback_obj_relativeConeKPresheafOf
    (R := ModuleCat.of k k) (N := univ ×ˢ N) (p := finrank ℝ F + p)
    (Compacts.coeOrderHom (TopCat.of (F × M))) (zeroSectionProd F M)).symm).app K) 0)
  rw [hP, NatTrans.comp_app, homologyMap_comp] at E
  simp only [NatTrans.comp_app, homologyMap_comp, TopCat.KPresheaf.pullback_map_app] at hT2
  rw [← localChainKPresheafHomologyIsoOf_inv_app (ModuleCat.of k k)
    (prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M)))] at hT1
  have E3 : Eq (α := localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (K.unop : Set M) p ⟶ _)
      ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (Compacts.coeOrderHom (TopCat.of M))
          p p (sub_self _)).inv.app K ≫
        homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) N
          (Compacts.coeOrderHom (TopCat.of M)) p)).app K) 0 ≫
        homologyMap ((relativeConeKPresheafZeroSectionCross N (ModuleCat.of k k) F p
          (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
          (orientationCycle_comp_d k F)).app K) 0)
      ((((-1 : ℤ) ^ (finrank ℝ F * p)) • ((λ_ _).inv ≫
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k _
          (baseChangeOrientationModuleLocalHomologyEquiv k F
            (1 ⊗ₜ orientationModuleBasis F ()))) ▷ _) ≫
          localHomologyLinearCrossProd k {(0 : F)} (K.unop : Set M) (finrank ℝ F) p)) ≫
        localHomologyRestriction (ModuleCat.of k k)
          (TopCat.image_zeroSectionProd F (K.unop : Set M)).subset (finrank ℝ F + p) ≫
        ((localChainComplex (ModuleCat.of k k)
          (zeroSectionProd F M '' (K.unop : Set M))).extendHomologyIso
          (ComplexShape.embeddingUpIntLE (finrank ℝ F + p))
          (show (finrank ℝ F + p : ℤ) - (finrank ℝ F + p : ℕ) = 0 by push_cast; ring)).inv ≫
        homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) (univ ×ˢ N)
          (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + p))).app
          (op (Compacts.map (zeroSectionProd F M)
            (zeroSectionProd F M).hom.continuous K.unop))) 0) :=
    E.trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hT1.trans (congrArg (fun x ↦ _ ≫ _ ≫ x) hT2))))
  refine (congrArg (_ • ·) (ConcreteCategory.congr_hom E3 v)).trans ?_
  have hl : baseChangeOrientationModuleLocalHomologyEquiv k F l =
      baseChangeOrientationModuleEquivSelf F k l •
        baseChangeOrientationModuleLocalHomologyEquiv k F (1 ⊗ₜ orientationModuleBasis F ()) := by
    calc baseChangeOrientationModuleLocalHomologyEquiv k F l
        = baseChangeOrientationModuleLocalHomologyEquiv k F
            (baseChangeOrientationModuleEquivSelf F k l ⊗ₜ orientationModuleBasis F ()) := by
          rw [← baseChangeOrientationModuleEquivSelf_symm_apply, LinearEquiv.symm_apply_apply]
      _ = baseChangeOrientationModuleLocalHomologyEquiv k F
            (baseChangeOrientationModuleEquivSelf F k l • (1 ⊗ₜ orientationModuleBasis F ())) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      _ = _ := LinearEquiv.map_smul _ _ _
  have hfin : ∀ {Y : ModuleCat.{w} k} (B : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
      ({(0 : F)} ×ˢ (K.unop : Set M)) (finrank ℝ F + p) ⟶ Y),
      (baseChangeOrientationModuleEquivSelf F k l * ((-1 : ℤ) : k) ^ (finrank ℝ F * p)) •
        ((((-1 : ℤ) ^ (finrank ℝ F * p)) • ((λ_ _).inv ≫
          (ModuleCat.ofHom (LinearMap.toSpanSingleton k _
          (baseChangeOrientationModuleLocalHomologyEquiv k F
            (1 ⊗ₜ orientationModuleBasis F ()))) ▷ _) ≫
          localHomologyLinearCrossProd k {(0 : F)} (K.unop : Set M) (finrank ℝ F) p)) ≫ B).hom v =
      B.hom ((localHomologyLinearCrossProd k {(0 : F)} (K.unop : Set M) (finrank ℝ F) p).hom
        (baseChangeOrientationModuleLocalHomologyEquiv k F l ⊗ₜ v)) := by
    intro Y B
    rw [hl, ← TensorProduct.smul_tmul', LinearMap.map_smul, LinearMap.map_smul,
      Preadditive.zsmul_comp, ModuleCat.hom_zsmul, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul k,
      smul_smul, mul_assoc, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, mul_one, ModuleCat.hom_comp, LinearMap.comp_apply]
    congr 2
    simp
  exact hfin _

/-- **The square with the relative term.** The cross product with the orientation line on `𝓗⁰`
of relative cones, after the map `H⁰(inr)` from `K ↦ H_p(M, M ∖ K; k)` into `𝓗⁰` of the relative
cone of `N ⊆ M`, is the cross product with the orientation line on local homology
`SymplecticGeometry.orientationLineCrossKPresheafHom`, followed by `Hom_k(L, -)` of the pullback
along the zero section of `H⁰(inr)` for `univ ×ˢ N ⊆ F × M`. Both `H⁰` of relative chains are read
as local homology through Tau Ceti's `TauCeti.localChainKPresheafHomologyIso`. -/
theorem mappingConeInr_comp_relativeConeOrientationLineCross :
    Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) N
        (Compacts.coeOrderHom (TopCat.of M)) p))
        (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) ≫
      relativeConeOrientationLineCross k F N p =
    (localChainKPresheafHomologyIso (ModuleCat.of k k) M p p (sub_self _)).hom ≫
      orientationLineCrossKPresheafHom k F M p ≫
      Functor.whiskerRight ((TopCat.KPresheaf.pullback (zeroSectionProd F M)).map
        ((localChainKPresheafHomologyIso (ModuleCat.of k k) (F × M) (finrank ℝ F + p)
            (finrank ℝ F + p) (by push_cast; ring)).inv ≫
          Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k)
            (univ ×ˢ N) (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + p)))
            (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)))
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) := by
  ext K u
  refine ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_)
  have hu : ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k)
      (Compacts.coeOrderHom (TopCat.of M))
      p p (sub_self _)).inv.app K).hom
      (((localChainKPresheafHomologyIso (ModuleCat.of k k) M p p (sub_self _)).hom.app K).hom u) =
        u := by
    rw [localChainKPresheafHomologyIso_hom_app, localChainKPresheafHomologyIsoOf_inv_app]
    exact ConcreteCategory.congr_hom (Iso.hom_inv_id ((localChainComplex (ModuleCat.of k k)
      (K.unop : Set M)).extendHomologyIso (ComplexShape.embeddingUpIntLE p) (sub_self _))) u
  have h := relativeConeOrientationLineCross_app_inr_apply k F N p K
    (((localChainKPresheafHomologyIso (ModuleCat.of k k) M p p (sub_self _)).hom.app K).hom u) l
  rw [hu] at h
  refine h.trans ?_
  -- `change`: the composites of natural transformations evaluated at `K`, and the whiskering by
  -- `ihom L` and by the pullback, written out.
  change _ = (((ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
    (((localChainKPresheafHomologyIso (ModuleCat.of k k) (F × M) (finrank ℝ F + p)
            (finrank ℝ F + p) (by push_cast; ring)).inv ≫
          Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k)
            (univ ×ˢ N) (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + p)))
            (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app
      (op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous K.unop)))).hom
    (((orientationLineCrossKPresheafHom k F M p).app K).hom
      (((localChainKPresheafHomologyIso (ModuleCat.of k k) M p p (sub_self _)).hom.app K).hom
        u))).hom l
  rw [NatTrans.comp_app, localChainKPresheafHomologyIso_inv_app]
  exact (congrArg (fun y ↦ (homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion
    (ModuleCat.of k k) (univ ×ˢ N) (Compacts.coeOrderHom (TopCat.of (F × M)))
      (finrank ℝ F + p))).app
      (op (Compacts.map (zeroSectionProd F M)
        (zeroSectionProd F M).hom.continuous K.unop))) 0).hom
    (((localChainComplex (ModuleCat.of k k)
      (zeroSectionProd F M '' (K.unop : Set M))).extendHomologyIso
      (ComplexShape.embeddingUpIntLE (finrank ℝ F + p))
      (show (finrank ℝ F + p : ℤ) - (finrank ℝ F + p : ℕ) = 0 by push_cast; ring)).inv.hom y))
    (orientationLineCrossKPresheafHom_app_apply k F M p K.unop _ l)).symm

end SymplecticGeometry
