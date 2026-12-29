/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.BaseChangeIsoUnit
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ZeroSectionCross
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.CycleCross
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.CycleCrossBoundary
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CycleCrossHomology
import TauCeti.CategoryTheory.Monoidal.Closed.Unit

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

* `SymplecticGeometry.relativeConeOrientationLineCross_app`: its components.
* `SymplecticGeometry.relativeConeOrientationLineCross_app_apply`: its value on a class.
* `SymplecticGeometry.localChainKPresheafHomologyIso_inv_app_comp_inr_comp_zeroSectionCross`: at
  each compact set, the cross product with `SymplecticGeometry.orientationCycle` on the relative
  term, as an equation of morphisms.
* `SymplecticGeometry.mappingConeInr_comp_relativeConeOrientationLineCross`: its square with the
  relative term, whose other side is `SymplecticGeometry.orientationLineCrossKPresheafHom`.
* `SymplecticGeometry.relativeConeOrientationLineCross_comp_relativeConeHomologyZeroδ_app`: for
  `p = q + 1`, its square at each compact set with the connecting morphisms
  `SymplecticGeometry.relativeConeHomologyZeroδ` of the two cones, up to the sign `(-1)^b`; the
  other side is the cross product with the orientation line on local homology along
  `K ↦ N ∩ K` (`SymplecticGeometry.orientationLineCrossKPresheafHomOf`).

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

/-- **A relative cycle representing the orientation line.** A relative cycle of `(F, F ∖ {0})`,
of degree `b = dim F` and with coefficients in `k`, whose class is that of the generator of the
orientation line selected by the identity chart (`TauCeti.orientationModuleBasis`), under Tau
Ceti's `TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`. It is a chosen one. -/
def orientationCycle :
    𝟙_ (ModuleCat.{w} k) ⟶
      (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).X (finrank ℝ F) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k _
      ((localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).moduleCat_homologyπ_surjective
        (finrank ℝ F)
        (baseChangeOrientationModuleLocalHomologyEquiv k F (1 ⊗ₜ orientationModuleBasis F ()))
        ).choose) ≫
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
  have hs := (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).moduleCat_homologyπ_surjective
    (finrank ℝ F)
    (baseChangeOrientationModuleLocalHomologyEquiv k F (1 ⊗ₜ orientationModuleBasis F ()))
  have h : (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).liftCycles
      (orientationCycle k F) _ rfl (orientationCycle_comp_d k F _) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton k _ hs.choose) := by
    rw [← cancel_mono (iCycles _ _), liftCycles_i, orientationCycle]
  rw [h]
  ext
  simpa using hs.choose_spec

variable {M : Type w} [TopologicalSpace M] (N : Set M) (p : ℕ)

/-- The cross product with `SymplecticGeometry.orientationCycle` on relative cones, for the
coefficient map `λ_`, on `𝓗⁰`. -/
private abbrev relativeConeOrientationCycleCross :=
  Functor.whiskerRight (relativeConeKPresheafZeroSectionCross N (ModuleCat.of k k) F p
      (λ_ (ModuleCat.of k k)).hom (orientationCycle k F) (orientationCycle_comp_d k F))
    (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)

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
    ((relativeConeOrientationCycleCross k F N p).app K ≫
      (unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).app _)
  naturality K K' f := by
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
      (relativeConeOrientationCycleCross k F N p).naturality_assoc]
    exact congrArg (fun h ↦ _ • (_ ≫ h))
      ((unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).naturality _)

/-- **The components of `SymplecticGeometry.relativeConeOrientationLineCross`**: at `K`, the sign
`(-1)^(dim F · p)` times `H⁰` of the cross product with the relative cycle
`SymplecticGeometry.orientationCycle` on relative cones, followed by the map `X ⟶ Hom_k(L, X)`
that `MonoidalClosed.unitIsoSelf` and precomposition with the coordinate
`TauCeti.baseChangeOrientationModuleIsoUnit : L ≅ k` give. -/
theorem relativeConeOrientationLineCross_app (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (relativeConeOrientationLineCross k F N p).app K = ((-1 : ℤ) ^ (finrank ℝ F * p)) •
      (homologyMap ((relativeConeKPresheafZeroSectionCross N (ModuleCat.of k k) F p
          (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
          (orientationCycle_comp_d k F)).app K) 0 ≫
        (unitIsoSelf (X := HomologicalComplex.homology (((TopCat.KPresheaf.pullback
            (zeroSectionProd F M)).obj (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
              (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + p))).obj K) 0)).inv ≫
          (pre (baseChangeOrientationModuleIsoUnit F k).hom).app _) :=
  (rfl)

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
  rw [relativeConeOrientationLineCross_app, unitIsoSelf_inv, curry_pre_app, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply, ← Int.cast_smul_eq_zsmul k,
    ModuleCat.ihom_hom_smul_apply, ModuleCat.monoidalClosed_curry,
    mul_comm (baseChangeOrientationModuleEquivSelf F k l), mul_smul, ← Int.cast_pow]
  -- The left unitor of `ModuleCat k` sends `c ⊗ x` to `c • x`.
  congr 1
  rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    baseChangeOrientationModuleIsoUnit_hom, ConcreteCategory.hom_ofHom, LinearEquiv.coe_toLinearMap]
  -- `exact`: `leftUnitor_hom_apply` is stated for `𝟙_ (ModuleCat k) ⊗ X`, and the element here lies
  -- in `ModuleCat.of k k ⊗ X`, which is that tensor product only by unfolding `𝟙_`.
  exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _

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

/-- **The cross product with `SymplecticGeometry.orientationCycle` on the relative term, at
`K`.** On `H_p(M, M ∖ K; k)`, read as `H⁰` of relative chains of `M`, the map `H⁰(inr)` into
`H⁰` of the relative cone of `N ⊆ M`, followed by `H⁰` of the cross product with the relative
cycle `e = SymplecticGeometry.orientationCycle` on relative cones, is `(-1)^(b p)` times the cross
product with the class of the generator of the orientation line, restricted from `{0} × K` to
`z(K)`, read as `H⁰` of relative chains of `F × M` at `z(K)`, and followed by `H⁰(inr)` for
`univ ×ˢ N ⊆ F × M`. -/
@[reassoc]
theorem localChainKPresheafHomologyIso_inv_app_comp_inr_comp_zeroSectionCross
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localChainKPresheafHomologyIso (ModuleCat.of k k) M p p (sub_self _)).inv.app K ≫
        homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) N
          (Compacts.coeOrderHom (TopCat.of M)) p)).app K) 0 ≫
        homologyMap ((relativeConeKPresheafZeroSectionCross N (ModuleCat.of k k) F p
          (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
          (orientationCycle_comp_d k F)).app K) 0 =
      (((-1 : ℤ) ^ (finrank ℝ F * p)) • ((λ_ _).inv ≫
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k _
          (baseChangeOrientationModuleLocalHomologyEquiv k F
            (1 ⊗ₜ orientationModuleBasis F ()))) ▷ _) ≫
          localHomologyLinearCrossProd k {(0 : F)} (K.unop : Set M) (finrank ℝ F) p)) ≫
        localHomologyRestriction (ModuleCat.of k k)
          (TopCat.image_zeroSectionProd F (K.unop : Set M)).subset (finrank ℝ F + p) ≫
        (localChainKPresheafHomologyIso (ModuleCat.of k k) (F × M) (finrank ℝ F + p)
          (finrank ℝ F + p) (by push_cast; ring)).inv.app
          (op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous K.unop)) ≫
        homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) (univ ×ˢ N)
          (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + p))).app
          (op (Compacts.map (zeroSectionProd F M)
            (zeroSectionProd F M).hom.continuous K.unop))) 0 := by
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
  rw [localChainKPresheafHomologyIso_inv_app, localChainKPresheafHomologyIso_inv_app]
  rw [localChainKPresheafHomologyIsoOf_inv_app] at E
  -- `exact`: both isomorphisms of local homology are now `extendHomologyIso` of the relative
  -- chains on sets that agree only by unfolding: `Compacts.coeOrderHom _ K.unop` and `K.unop`,
  -- and `Compacts.map z _ K.unop` and `z '' K.unop`.
  exact E.trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (hT1.trans (congrArg (fun x ↦ _ ≫ _ ≫ x) hT2))))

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
  ext K : 2
  refine (NatTrans.comp_app _ _ K).trans ?_
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, TopCat.KPresheaf.pullback_map_app,
    homologyFunctor_map]
  refine (Iso.inv_comp_eq ((localChainKPresheafHomologyIso (ModuleCat.of k k) M p p
    (sub_self _)).app K)).1 ?_
  rw [Iso.app_inv]
  refine ModuleCat.hom_ext (LinearMap.ext fun (v : localHomology (A := ModuleCat.{w} k)
    (ModuleCat.of k k) (K.unop : Set M) p) ↦ ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_))
  have hl : baseChangeOrientationModuleLocalHomologyEquiv k F l =
      baseChangeOrientationModuleEquivSelf F k l •
        baseChangeOrientationModuleLocalHomologyEquiv k F (1 ⊗ₜ orientationModuleBasis F ()) := by
    rw [← LinearEquiv.map_smul, baseChangeOrientationModuleEquivSelf_smul_one_tmul]
  refine (relativeConeOrientationLineCross_app_apply k F N p K _ l).trans ?_
  refine (congrArg (_ • ·) (ConcreteCategory.congr_hom
    (localChainKPresheafHomologyIso_inv_app_comp_inr_comp_zeroSectionCross k F N p K) v)).trans ?_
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
  refine (hfin _).trans ?_
  -- `exact`: both sides apply composites of linear maps to elements, and the objects between the
  -- maps of each composite agree only by unfolding (`Compacts.map z _ K` is `z '' K`), so
  -- `ModuleCat.comp_apply` and `ModuleCat.ihom_map_hom_apply` cannot be used by `rw`.
  exact (congrArg (fun y ↦ ((localChainKPresheafHomologyIso (ModuleCat.of k k) (F × M)
    (finrank ℝ F + p) (finrank ℝ F + p) (by push_cast; ring)).inv.app
      (op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous K.unop)) ≫
    homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) (univ ×ˢ N)
      (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + p))).app
      (op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous
        K.unop))) 0).hom y)
    (orientationLineCrossKPresheafHom_app_apply k F M p K.unop v l)).symm

/-- The map `Y ⟶ Hom_k(L, Y)` that `MonoidalClosed.unitNatIso` and precomposition with
`TauCeti.baseChangeOrientationModuleIsoUnit : L ≅ k` give sends `y` to `l ↦ c(l) • y`, for the
coordinate `c` of `L = k ⊗ o_F`. -/
lemma unitNatIso_hom_comp_pre_baseChangeOrientationModuleIsoUnit_app_apply (Y : ModuleCat.{w} k)
    (y : Y) (l : k ⊗[ℤ] orientationModule F) :
    (((unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).app Y).hom y).hom l =
      baseChangeOrientationModuleEquivSelf F k l • y := by
  -- `unitNatIso.hom.app Y` is `unitIsoSelf.inv` by definition, and `unitIsoSelf_inv` is stated
  -- for the latter
  change (((unitIsoSelf (X := Y)).inv ≫ (pre (baseChangeOrientationModuleIsoUnit F k).hom).app
    Y).hom y).hom l = _
  rw [unitIsoSelf_inv, curry_pre_app, ModuleCat.monoidalClosed_curry, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, baseChangeOrientationModuleIsoUnit_hom,
    ConcreteCategory.hom_ofHom, LinearEquiv.coe_toLinearMap]
  -- `exact`: `leftUnitor_hom_apply` is stated for `𝟙_ (ModuleCat k) ⊗ Y`, and the element here lies
  -- in `ModuleCat.of k k ⊗ Y`, which is that tensor product only by unfolding `𝟙_`.
  exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _

/-- The cross product with the class of `SymplecticGeometry.orientationCycle`, scaled by the
coordinate of `l`, is the cross product with the class that `l` gives. -/
private lemma smul_localHomologyMulCross_orientationCycle_apply {X : Type w} [TopologicalSpace X]
    (S : Set X) (q : ℕ) (u : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) S q)
    (l : k ⊗[ℤ] orientationModule F) :
    baseChangeOrientationModuleEquivSelf F k l •
      (localHomologyMulCross (λ_ (ModuleCat.of k k)).hom {(0 : F)} S (finrank ℝ F) q
        (finrank ℝ F + q) rfl).hom
        ((((localChainComplex (ModuleCat.of k k) ({0} : Set F)).liftCycles (orientationCycle k F) _
          rfl (orientationCycle_comp_d k F _) ≫
          (localChainComplex (ModuleCat.of k k) ({0} : Set F)).homologyπ (finrank ℝ F)) ▷
            localHomology (ModuleCat.of k k) S q).hom
          ((λ_ (localHomology (ModuleCat.of k k) S q)).inv.hom u)) =
      (localHomologyLinearCrossProd k {(0 : F)} S (finrank ℝ F) q).hom
        (baseChangeOrientationModuleLocalHomologyEquiv k F l ⊗ₜ u) := by
  have hc := liftCycles_orientationCycle_comp_homologyπ k F
  have hl : baseChangeOrientationModuleLocalHomologyEquiv k F l =
      baseChangeOrientationModuleEquivSelf F k l •
        baseChangeOrientationModuleLocalHomologyEquiv k F (1 ⊗ₜ orientationModuleBasis F ()) := by
    rw [← LinearEquiv.map_smul, baseChangeOrientationModuleEquivSelf_smul_one_tmul]
  -- `erw`: `hc` writes the coefficients `𝟙_ (ModuleCat k)`, the goal `ModuleCat.of k k`
  erw [hc]
  rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ConcreteCategory.hom_ofHom]
  -- `erw`: the `1` lies in `𝟙_ (ModuleCat k)`, which is `k` only by unfolding
  erw [LinearMap.toSpanSingleton_apply]
  rw [one_smul, hl, ← TensorProduct.smul_tmul', LinearMap.map_smul,
    localHomologyLinearCrossProd_def]
  -- the two sides differ only in writing the coefficients `ModuleCat.of k k` as `𝟙_ (ModuleCat k)`
  rfl

/-- **The square of the cross product with the orientation line with the connecting morphisms of
relative cones**, at a compact set `K`, for `p = q + 1` and `b = dim F`. The cross product with
the orientation line on `𝓗⁰` of relative cones, followed by `Hom_k(L, -)` of the degree transport
`b + (q + 1) = (b + q) + 1` and of the connecting morphism of the cone of `univ ×ˢ N ⊆ F × M` at
`z(K)`, is `(-1)^b` times the connecting morphism of the cone of `N ⊆ M`, followed by the cross
product with the orientation line on local homology along `K ↦ N ∩ K`
(`SymplecticGeometry.orientationLineCrossKPresheafHomOf`) and `Hom_k(L, -)` of the map that
`F × N → univ ×ˢ N` induces on local homology. -/
theorem relativeConeOrientationLineCross_comp_relativeConeHomologyZeroδ_app (q : ℕ)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (relativeConeOrientationLineCross k F N (q + 1)).app K ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          (homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
              (Compacts.coeOrderHom (TopCat.of (F × M))))
              (by push_cast; ring : ((finrank ℝ F + (q + 1) : ℕ) : ℤ) =
                ((finrank ℝ F + q : ℕ) : ℤ) + 1))).app
            (op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous
              K.unop))) 0 ≫
          (relativeConeHomologyZeroδ (ModuleCat.of k k) (univ ×ˢ N)
            (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + q)).app
            (op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous
              K.unop))) =
      ((-1 : ℤ) ^ finrank ℝ F) •
        ((relativeConeHomologyZeroδ (ModuleCat.of k k) N
            (Compacts.coeOrderHom (TopCat.of M)) q).app K ≫
          (orientationLineCrossKPresheafHomOf k F N q
            (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)))).app K ≫
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
            (localHomologyMap (ModuleCat.of k k) (prodSubtypeToSubtypeProd N)
              (preimage_relativeConeSupportOf_coeOrderHom_map_zeroSectionProd_subset (F := F) N
                K.unop)
              (finrank ℝ F + q))) := by
  dsimp only [relativeConeOrientationLineCross]
  rw [Preadditive.zsmul_comp, Category.assoc]
  -- `erw`: the naturality square is stated for the identity functor, whose `map` is unfolded here
  erw [← (unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).naturality]
  simp only [Functor.whiskerRight_app, homologyFunctor_map, Functor.id_map]
  rw [relativeConeKPresheafZeroSectionCross_def, NatTrans.comp_app, homologyMap_comp]
  have hsq := relativeConeKPresheafOfCycleCross_comp_relativeConeHomologyZeroδ_app
    (R := ModuleCat.of k k) (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
    (orientationCycle_comp_d k F) N (Compacts.coeOrderHom (TopCat.of M)) q (finrank ℝ F + q) rfl K
  have h1 := homologyMap_eqToHom_comp_relativeConeHomologyZeroδ_app (ModuleCat.of k k)
    (N := univ ×ˢ N) (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + q)
    (Z' := prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M)))
    (K := op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous K.unop))
    (K' := K) (DFunLike.congr_fun (coeOrderHom_comp_map_zeroSectionProd F) K.unop)
    (Functor.congr_obj (pullback_obj_relativeConeKPresheafOf_zeroSectionProd (ModuleCat.of k k) F
      _ (univ ×ˢ N)) K).symm
  have hE : homologyMap ((eqToHom (pullback_obj_relativeConeKPresheafOf_zeroSectionProd
        (ModuleCat.of k k) F ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) (univ ×ˢ N)).symm).app K)
        0 ≫
      homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
        (Compacts.coeOrderHom (TopCat.of (F × M))))
        (by push_cast; ring : ((finrank ℝ F + (q + 1) : ℕ) : ℤ) =
          ((finrank ℝ F + q : ℕ) : ℤ) + 1))).app
        (op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous K.unop))) 0 =
    homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
        (prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M))))
        (by omega : (finrank ℝ F : ℤ) + ((q : ℤ) + 1) = ((finrank ℝ F + q : ℕ) : ℤ) + 1))).app K)
        0 ≫
      homologyMap (eqToHom (Functor.congr_obj (pullback_obj_relativeConeKPresheafOf_zeroSectionProd
        (ModuleCat.of k k) F _ (univ ×ˢ N)) K).symm) 0 := by
    have H : ∀ {A B C D : CochainComplex (ModuleCat.{w} k) ℤ} (p : A = B) (q : B = D) (r : A = C)
        (s : C = D), homologyMap (eqToHom p) 0 ≫ homologyMap (eqToHom q) 0 =
          homologyMap (eqToHom r) 0 ≫ homologyMap (eqToHom s) 0 := by
      intros; subst_vars; simp
    simp only [eqToHom_app]
    exact H _ _ _ _
  -- the objects between the maps agree only by unfolding the K-presheaves, so the steps are
  -- combined by a general identity in `ModuleCat k`, applied by `exact`
  have G : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ Y₂ Y₄ : ModuleCat.{w} k} (s : ℤ) (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
      (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (φ : X₄ ⟶ X₅) (b' : X₁ ⟶ Y₂) (e : Y₂ ⟶ X₃) (δ' : Y₂ ⟶ Y₄)
      (g : Y₄ ⟶ X₄) (r : X₀ ⟶ Y₄) (_ : b ≫ c = b' ≫ e) (_ : e ≫ d = δ' ≫ g)
      (_ : a ≫ b' ≫ δ' = r), s • ((a ≫ b) ≫ (c ≫ d) ≫ φ) = s • (r ≫ g ≫ φ) := by
    intro _ _ _ _ _ _ _ _ s a b c d φ b' e δ' g r h₁ h₂ h₃
    subst h₃
    simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂]
  refine (G _ _ _ _ _ _ _ _ _ _ _ hE h1 hsq).trans ?_
  have G₂ : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : ModuleCat.{w} k} (s₁ s₂ s : ℤ) (δ : X₀ ⟶ X₁)
      (x₁ : X₁ ⟶ X₂) (x₂ : X₂ ⟶ X₃) (x₃ : X₃ ⟶ X₄) (m : X₄ ⟶ X₅) (e : X₅ ⟶ X₆) (φ : X₆ ⟶ X₇)
      (m' : X₄ ⟶ X₆) (o : X₁ ⟶ X₈) (ψ : X₈ ⟶ X₇) (_ : s₁ * s₂ = s) (_ : m ≫ e = m')
      (_ : x₁ ≫ x₂ ≫ x₃ ≫ m' ≫ φ = o ≫ ψ),
      s₁ • ((s₂ • (δ ≫ x₁ ≫ x₂ ≫ x₃ ≫ m)) ≫ e ≫ φ) = s • (δ ≫ o ≫ ψ) := by
    intro _ _ _ _ _ _ _ _ _ s₁ s₂ s δ x₁ x₂ x₃ m e φ m' o ψ hs hm h
    subst hs hm
    rw [Preadditive.zsmul_comp, smul_smul]
    simp only [Category.assoc] at h ⊢
    rw [h]
  have hL : ∀ {S S' : Set (univ ×ˢ N : Set (F × M))} (hS : S = S')
      (h : prodSubtypeToSubtypeProd N ⁻¹' S ⊆ prodSupportOf {(0 : F)}
        (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M))) K.unop)
      (h' : prodSubtypeToSubtypeProd N ⁻¹' S' ⊆ prodSupportOf {(0 : F)}
        (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M))) K.unop),
      localHomologyMap (ModuleCat.of k k) (prodSubtypeToSubtypeProd N) h (finrank ℝ F + q) ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) · (finrank ℝ F + q)) hS) =
      localHomologyMap (ModuleCat.of k k) (prodSubtypeToSubtypeProd N) h' (finrank ℝ F + q) := by
    intro _ _ hS _ _
    subst hS
    simp
  refine G₂ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    (hL (relativeConeSupportOf_coeOrderHom_map_zeroSectionProd (F := F) N K.unop).symm _
      (preimage_relativeConeSupportOf_coeOrderHom_map_zeroSectionProd_subset (F := F) N K.unop)) ?_
  · rw [← pow_add, show finrank ℝ F * (q + 1) + finrank ℝ F * q =
      finrank ℝ F + 2 * (finrank ℝ F * q) by ring, pow_add, pow_mul]
    simp
  have G₃ : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : ModuleCat.{w} k} (x₁ : X₀ ⟶ X₁) (x₂ : X₁ ⟶ X₂)
      (x₃ : X₂ ⟶ X₃) (m : X₃ ⟶ X₄) (φ₃ : X₃ ⟶ X₅) (φ₄ : X₄ ⟶ X₆) (ψ : X₅ ⟶ X₆) (o : X₀ ⟶ X₅)
      (_ : m ≫ φ₄ = φ₃ ≫ ψ) (_ : x₁ ≫ x₂ ≫ x₃ ≫ φ₃ = o),
      x₁ ≫ x₂ ≫ x₃ ≫ m ≫ φ₄ = o ≫ ψ := by
    intro _ _ _ _ _ _ _ x₁ x₂ x₃ m φ₃ φ₄ ψ o h₁ h₂
    rw [h₁, ← h₂]
    simp only [Category.assoc]
  refine G₃ _ _ _ _ _ _ _ _
    ((unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).naturality _) ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun (u : localHomology (A := ModuleCat.{w} k)
    (ModuleCat.of k k) (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) K.unop) q) ↦
      ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_))
  refine Eq.trans ?_ (orientationLineCrossKPresheafHomOf_app_apply k F N q _ K.unop u l).symm
  have G₄ : ∀ {X₀ X₁ X₂ X₃ : ModuleCat.{w} k} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
      (x : X₀), ((a ≫ b ≫ c ≫ (unitNatIso.hom ≫
        pre (baseChangeOrientationModuleIsoUnit F k).hom).app X₃).hom x).hom l =
        baseChangeOrientationModuleEquivSelf F k l • c.hom (b.hom (a.hom x)) := by
    intro _ _ _ _ a b c x
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      unitNatIso_hom_comp_pre_baseChangeOrientationModuleIsoUnit_app_apply]
  refine (G₄ _ _ _ u).trans ?_
  exact smul_localHomologyMulCross_orientationCycle_apply k F _ q u l

end SymplecticGeometry
