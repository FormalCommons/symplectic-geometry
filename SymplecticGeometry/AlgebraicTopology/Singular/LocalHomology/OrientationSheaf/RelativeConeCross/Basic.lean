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
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.InternalCurrying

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

The same construction along any monotone support map `Z` from the compact sets of a space `W` to
the subsets of `M`, with `relativeConeKPresheafOfCycleCross` in place of
`relativeConeKPresheafZeroSectionCross`, gives
`SymplecticGeometry.relativeConeOrientationLineCrossOf`, with values in the relative cones of
`univ ×ˢ N ⊆ F × M` along `K ↦ {0} ×ˢ Z K`; there no pullback along `z` intervenes. Its square
with the relative term has `SymplecticGeometry.orientationLineCrossKPresheafHomOf` as other side
(`SymplecticGeometry.mappingConeInr_comp_relativeConeOrientationLineCrossOf`), and its square with
the connecting morphisms is
`SymplecticGeometry.relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app`.

Nothing here uses a manifold structure.

## Main definitions

* `SymplecticGeometry.orientationCycle`: a relative cycle of `(F, F ∖ {0})` whose class is that
  of the generator of the orientation line.
* `SymplecticGeometry.relativeConeOrientationLineCross`: the cross product with the orientation
  line on `𝓗⁰` of relative cones.
* `SymplecticGeometry.relativeConeOrientationLineCrossOf`: the same along a support map `Z`.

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
* `SymplecticGeometry.isIso_relativeConeOrientationLineCross_app_singleton_of_notMem`: on a `T₁`
  space, its component at a point outside `N` is an isomorphism.
* `SymplecticGeometry.relativeConeOrientationLineCrossOf_app`,
  `SymplecticGeometry.relativeConeOrientationLineCrossOf_app_apply`: the components and values of
  the version along a support map.
* `SymplecticGeometry.mappingConeInr_comp_relativeConeOrientationLineCrossOf` and
  `SymplecticGeometry.relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app`: its
  squares with the relative term and, up to the sign `(-1)^b`, with the connecting morphisms.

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

/-- The map `Y ⟶ Hom_k(L, Y)` that `MonoidalClosed.unitNatIso` and precomposition with
`TauCeti.baseChangeOrientationModuleIsoUnit : L ≅ k` give sends `y` to `l ↦ c(l) • y`, for the
coordinate `c` of `L = k ⊗ o_F`. -/
lemma unitNatIso_hom_comp_pre_baseChangeOrientationModuleIsoUnit_app_apply (Y : ModuleCat.{w} k)
    (y : Y) (l : k ⊗[ℤ] orientationModule F) :
    (((unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).app Y).hom y).hom l =
      baseChangeOrientationModuleEquivSelf F k l • y := by
  rw [NatTrans.comp_app, unitNatIso_hom_app, curry_pre_app, ModuleCat.monoidalClosed_curry,
    ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    baseChangeOrientationModuleIsoUnit_hom, ConcreteCategory.hom_ofHom,
    LinearEquiv.coe_toLinearMap]
  -- `exact`: `leftUnitor_hom_apply` is stated for `𝟙_ (ModuleCat k) ⊗ Y`, and the element here lies
  -- in `ModuleCat.of k k ⊗ Y`, which is that tensor product only by unfolding `𝟙_`.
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
private lemma localChainKPresheafHomologyIsoOf_inv_app_comp_homologyMap_orientationCycleCross
    {W : TopCat.{w}} (Z : Compacts W →o Set M) (K : (Compacts W)ᵒᵖ) :
    (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z p p (sub_self _)).inv.app K ≫
      homologyMap ((localChainKPresheafCycleCross (λ_ (ModuleCat.of k k)).hom
        (orientationCycle k F) (orientationCycle_comp_d k F) Z p).app K) 0 =
    (((-1 : ℤ) ^ (finrank ℝ F * p)) • ((λ_ _).inv ≫
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k _
        (baseChangeOrientationModuleLocalHomologyEquiv k F
          (1 ⊗ₜ orientationModuleBasis F ()))) ▷ _) ≫
        localHomologyLinearCrossProd k {(0 : F)} (Z K.unop) (finrank ℝ F) p)) ≫
      (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (prodSupportOf {(0 : F)} Z)
        (finrank ℝ F + p) (finrank ℝ F + p) (by push_cast; ring)).inv.app K := by
  have h : ∀ n (hn : p + finrank ℝ F = n) (hi : (finrank ℝ F : ℤ) + p - (n : ℕ) = 0),
      (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z p p (sub_self _)).inv.app K ≫
        homologyMap ((localChainKPresheafCycleCross (λ_ (𝟙_ (ModuleCat.{w} k))).hom
          (orientationCycle k F) (orientationCycle_comp_d k F) Z p).app K) 0 ≫
        (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (prodSupportOf {(0 : F)} Z)
          (finrank ℝ F + p) n hi).hom.app K =
      ((-1 : ℤ) ^ (finrank ℝ F * p)) • ((λ_ _).inv ≫
        (((localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).liftCycles
          (orientationCycle k F) _ rfl (orientationCycle_comp_d k F _) ≫
          (localChainComplex (𝟙_ (ModuleCat.{w} k)) ({0} : Set F)).homologyπ _) ▷ _) ≫
        localHomologyMulCross (λ_ (𝟙_ (ModuleCat.{w} k))).hom {(0 : F)} (Z K.unop)
          (finrank ℝ F) p n (by omega)) := by
    intro n hn hi
    subst hn
    exact localChainKPresheafCycleCross_homologyMap_app_eq (λ_ (𝟙_ (ModuleCat.{w} k))).hom
      (orientationCycle k F) (orientationCycle_comp_d k F) Z p K p (sub_self _) hi
  have hm := h (finrank ℝ F + p) (Nat.add_comm _ _) (by push_cast; ring)
  rw [liftCycles_orientationCycle_comp_homologyπ, ← Category.assoc, ← Iso.app_hom
    ] at hm
  replace hm := (Iso.eq_comp_inv _).2 hm
  rw [Iso.app_inv] at hm
  rw [localHomologyLinearCrossProd_def]
  exact hm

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
  -- `erw`: `hc` writes the coefficients `𝟙_ (ModuleCat k)`, the goal `ModuleCat.of k k`
  erw [hc]
  rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ConcreteCategory.hom_ofHom]
  -- `erw`: the `1` lies in `𝟙_ (ModuleCat k)`, which is `k` only by unfolding
  erw [LinearMap.toSpanSingleton_apply]
  rw [one_smul, ← baseChangeOrientationModuleEquivSelf_smul_map_one_tmul F k
    (baseChangeOrientationModuleLocalHomologyEquiv k F) l, ← TensorProduct.smul_tmul',
    LinearMap.map_smul, localHomologyLinearCrossProd_def]
  -- the two sides differ only in writing the coefficients `ModuleCat.of k k` as `𝟙_ (ModuleCat k)`
  rfl

/-- The cross product of local homology along `Z' K` with the class of
`SymplecticGeometry.orientationCycle`, followed by the map `X ⟶ Hom_k(L, X)` of
`SymplecticGeometry.relativeConeOrientationLineCross`, is the component at `K` of the cross product
with the orientation line along `Z'` (`SymplecticGeometry.orientationLineCrossKPresheafHomOf`). -/
private lemma localHomologyMulCross_orientationCycle_comp_unitNatIso_hom_comp_pre_app
    {Y : Type w} [TopologicalSpace Y] {W : TopCat.{w}} (Z' : Compacts W →o Set Y) (q : ℕ)
    (K : (Compacts W)ᵒᵖ) :
    (λ_ (localHomology (ModuleCat.of k k) (Z' K.unop) q)).inv ≫
      (((localChainComplex (ModuleCat.of k k) ({0} : Set F)).liftCycles (orientationCycle k F) _
        rfl (orientationCycle_comp_d k F _) ≫
        (localChainComplex (ModuleCat.of k k) ({0} : Set F)).homologyπ (finrank ℝ F)) ▷
          localHomology (ModuleCat.of k k) (Z' K.unop) q) ≫
      localHomologyMulCross (λ_ (ModuleCat.of k k)).hom {(0 : F)} (Z' K.unop) (finrank ℝ F) q
        (finrank ℝ F + q) rfl ≫
      (unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).app _ =
    (orientationLineCrossKPresheafHomOf k F Y q Z').app K := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (u : localHomology (A := ModuleCat.{w} k)
    (ModuleCat.of k k) (Z' K.unop) q) ↦ ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_))
  -- `exact`: the two sides are elements of local homology groups that the values of
  -- `localHomologyFunctor` are only by unfolding, and the composite is applied only by unfolding
  -- the composition of `ModuleCat`
  exact (unitNatIso_hom_comp_pre_baseChangeOrientationModuleIsoUnit_app_apply k F _ _ l).trans
    ((smul_localHomologyMulCross_orientationCycle_apply k F _ q u l).trans
      (orientationLineCrossKPresheafHomOf_app_apply k F Y q Z' K.unop u l).symm)

section SupportMap

variable {W : TopCat.{w}} (Z : Compacts W →o Set M)

/-- The cross product with `SymplecticGeometry.orientationCycle` on relative cones along `Z`, for
the coefficient map `λ_`, on `𝓗⁰`. -/
private abbrev relativeConeOrientationCycleCrossOf :=
  Functor.whiskerRight (relativeConeKPresheafOfCycleCross (λ_ (ModuleCat.of k k)).hom
      (orientationCycle k F) (orientationCycle_comp_d k F) N Z p)
    (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)

/-- **The cross product with the orientation line of `F` on `𝓗⁰` of relative cones along a
support map.** For a subset `N` of a space `M`, `p : ℕ` and a monotone map `Z` from the compact
subsets of a space `W` to the subsets of `M`, the morphism of K-presheaves of `k`-modules on `W`
from `K ↦ H⁰` of the relative cone of `N ⊆ M` along `Z` in degree `p` to `K ↦ Hom_k(L, H⁰)` of the
relative cone of `univ ×ˢ N ⊆ F × M` along `K ↦ {0} ×ˢ Z K` in degree `dim F + p`, with
`L = k ⊗ o_F`. It sends `u` to `l ↦ c(l) • (-1)^(dim F · p) • H⁰(e × -)(u)`, for the relative cycle
`e = SymplecticGeometry.orientationCycle` and the coordinate `c` of `L` along the generator
(`SymplecticGeometry.relativeConeOrientationLineCrossOf_app_apply`). -/
def relativeConeOrientationLineCrossOf :
    relativeConeKPresheafOf (ModuleCat.of k k) N Z p ⋙
        homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ⟶
      (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
          (finrank ℝ F + p) ⋙
        homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) ⋙
        ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) where
  app K := ((-1 : ℤ) ^ (finrank ℝ F * p)) •
    ((relativeConeOrientationCycleCrossOf k F N p Z).app K ≫
      (unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).app _)
  naturality K K' f := by
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
      (relativeConeOrientationCycleCrossOf k F N p Z).naturality_assoc]
    exact congrArg (fun h ↦ _ • (_ ≫ h))
      ((unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).naturality _)

/-- **The components of `SymplecticGeometry.relativeConeOrientationLineCrossOf`**: at `K`, the
sign `(-1)^(dim F · p)` times `H⁰` of the cross product with the relative cycle
`SymplecticGeometry.orientationCycle` on relative cones along `Z`, followed by the map
`X ⟶ Hom_k(L, X)` that `MonoidalClosed.unitNatIso` and precomposition with the coordinate
`TauCeti.baseChangeOrientationModuleIsoUnit : L ≅ k` give. -/
theorem relativeConeOrientationLineCrossOf_app (K : (Compacts W)ᵒᵖ) :
    (relativeConeOrientationLineCrossOf k F N p Z).app K = ((-1 : ℤ) ^ (finrank ℝ F * p)) •
      (homologyMap ((relativeConeKPresheafOfCycleCross (λ_ (ModuleCat.of k k)).hom
          (orientationCycle k F) (orientationCycle_comp_d k F) N Z p).app K) 0 ≫
        (unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).app
          (HomologicalComplex.homology ((relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
            (prodSupportOf {(0 : F)} Z) (finrank ℝ F + p)).obj K) 0)) :=
  (rfl)

/-- **The value of `SymplecticGeometry.relativeConeOrientationLineCrossOf`**: it sends a class
`u` to the map `l ↦ c(l) • (-1)^(dim F · p) • H⁰(e × -)(u)`, for the cross product with the
relative cycle `e = SymplecticGeometry.orientationCycle` on relative cones along `Z` and the
coordinate `c` of `k ⊗ o_F` (`TauCeti.baseChangeOrientationModuleEquivSelf`). -/
theorem relativeConeOrientationLineCrossOf_app_apply (K : (Compacts W)ᵒᵖ)
    (u : ((relativeConeKPresheafOf (ModuleCat.of k k) N Z p).obj K).homology 0)
    (l : k ⊗[ℤ] orientationModule F) :
    (((relativeConeOrientationLineCrossOf k F N p Z).app K).hom u).hom l =
      (baseChangeOrientationModuleEquivSelf F k l * (-1 : ℤ) ^ (finrank ℝ F * p) : k) •
        (homologyMap ((relativeConeKPresheafOfCycleCross (λ_ (ModuleCat.of k k)).hom
          (orientationCycle k F) (orientationCycle_comp_d k F) N Z p).app K) 0).hom u := by
  rw [relativeConeOrientationLineCrossOf_app, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul k, ModuleCat.ihom_hom_smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  -- a term rather than `rw`: `ModuleCat.ihom_hom_smul_apply` leaves the element of `Hom_k(L, -)`
  -- typed by the values of the K-presheaves, which are the internal homs only by unfolding
  refine (congrArg (_ • ·)
    (unitNatIso_hom_comp_pre_baseChangeOrientationModuleIsoUnit_app_apply k F _ _ l)).trans ?_
  rw [smul_smul, mul_comm, Int.cast_pow]

/-- On the relative term, at `K`, the cross product with `SymplecticGeometry.orientationCycle` on
relative cones along `Z`, read through local homology, is `(-1)^(b p)` times the cross product
with the class of the generator, followed by `H⁰(inr)` for `univ ×ˢ N ⊆ F × M`. -/
private lemma localChainKPresheafHomologyIsoOf_inv_app_comp_inr_comp_orientationCycleCross
    (K : (Compacts W)ᵒᵖ) :
    (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z p p (sub_self _)).inv.app K ≫
        homologyMap ((NatTrans.mappingConeInr
          (relativeConeInclusion (ModuleCat.of k k) N Z p)).app K) 0 ≫
        homologyMap ((relativeConeKPresheafOfCycleCross (λ_ (ModuleCat.of k k)).hom
          (orientationCycle k F) (orientationCycle_comp_d k F) N Z p).app K) 0 =
      (((-1 : ℤ) ^ (finrank ℝ F * p)) • ((λ_ _).inv ≫
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k _
          (baseChangeOrientationModuleLocalHomologyEquiv k F
            (1 ⊗ₜ orientationModuleBasis F ()))) ▷ _) ≫
          localHomologyLinearCrossProd k {(0 : F)} (Z K.unop) (finrank ℝ F) p)) ≫
        (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (prodSupportOf {(0 : F)} Z)
          (finrank ℝ F + p) (finrank ℝ F + p) (by push_cast; ring)).inv.app K ≫
        homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k)
          (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) (finrank ℝ F + p))).app K) 0 := by
  have h := (homologyMap_comp _ _ 0).symm.trans ((congrArg (homologyMap · 0) (NatTrans.congr_app
    (mappingConeInr_comp_relativeConeKPresheafOfCycleCross (λ_ (ModuleCat.of k k)).hom
      (orientationCycle k F) (orientationCycle_comp_d k F) N Z p) K)).trans
    (homologyMap_comp _ _ 0))
  exact (congrArg (_ ≫ ·) h).trans ((reassoc_of%
    localChainKPresheafHomologyIsoOf_inv_app_comp_homologyMap_orientationCycleCross k F p Z K) _)

/-- **The square with the relative term, along a support map.** The cross product with the
orientation line on `𝓗⁰` of relative cones along `Z`, after the map `H⁰(inr)` from
`K ↦ H_p(M, M ∖ Z K; k)` into `𝓗⁰` of the relative cone of `N ⊆ M`, is the cross product with the
orientation line on local homology along `Z`,
`SymplecticGeometry.orientationLineCrossKPresheafHomOf`,
followed by `Hom_k(L, -)` of `H⁰(inr)` for `univ ×ˢ N ⊆ F × M`. Both `H⁰` of relative chains are
read as local homology through `SymplecticGeometry.localChainKPresheafHomologyIsoOf`. -/
theorem mappingConeInr_comp_relativeConeOrientationLineCrossOf :
    Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) N Z p))
        (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) ≫
      relativeConeOrientationLineCrossOf k F N p Z =
    (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z p p (sub_self _)).hom ≫
      orientationLineCrossKPresheafHomOf k F M p Z ≫
      Functor.whiskerRight
        ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (prodSupportOf {(0 : F)} Z)
            (finrank ℝ F + p) (finrank ℝ F + p) (by push_cast; ring)).inv ≫
          Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k)
            (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) (finrank ℝ F + p)))
            (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0))
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) := by
  ext K : 2
  refine (NatTrans.comp_app _ _ K).trans ?_
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, homologyFunctor_map]
  refine (Iso.inv_comp_eq ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z p p
    (sub_self _)).app K)).1 ?_
  -- The sign `(-1)^(b p)` of the definition cancels that of the cross product on the relative term.
  have E := congrArg (((-1 : ℤ) ^ (finrank ℝ F * p)) • ·)
    (localChainKPresheafHomologyIsoOf_inv_app_comp_inr_comp_orientationCycleCross k F N p Z K)
  have hs {A B C : ModuleCat.{w} k} (f : A ⟶ B) (g : B ⟶ C) :
      ((-1 : ℤ) ^ (finrank ℝ F * p)) • ((((-1 : ℤ) ^ (finrank ℝ F * p)) • f) ≫ g) = f ≫ g := by
    rw [Preadditive.zsmul_comp, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  replace E := E.trans (hs _ _)
  -- Precomposition with `f` of `X ⟶ Hom_k(L, X)` given by the coordinate `L ≅ k`.
  have hU {X Y : ModuleCat.{w} k} (f : X ⟶ Y) :
      f ≫ curry ((baseChangeOrientationModuleIsoUnit F k).hom ▷ Y ≫ (λ_ Y).hom) =
        curry ((baseChangeOrientationModuleIsoUnit F k).hom ▷ X ≫ (λ_ X).hom ≫ f) := by
    rw [← curry_natural_left, whisker_exchange_assoc]
    -- `exact`: the target of the coordinate is `ModuleCat.of k k`, which is `𝟙_ (ModuleCat k)` of
    -- `leftUnitor_naturality` only by unfolding.
    exact congrArg (fun h ↦ curry (_ ≫ h)) (leftUnitor_naturality f)
  rw [Iso.app_inv, relativeConeOrientationLineCrossOf_app, NatTrans.comp_app, unitNatIso_hom_app,
    curry_pre_app, orientationLineCrossKPresheafHomOf_app]
  refine (congrArg (_ ≫ ·) (Preadditive.comp_zsmul _ _ _)).trans
    ((Preadditive.comp_zsmul _ _ _).trans ?_)
  refine (congrArg (_ • ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm)).trans ?_
  refine (Preadditive.zsmul_comp _ _ _).symm.trans ((congrArg (· ≫ _) E).trans ((hU _).trans ?_))
  refine Eq.trans ?_ (curry_natural_right (C := ModuleCat.{w} k) _ _)
  refine congrArg curry ?_
  -- The coordinate `L ≅ k`, followed by `c ↦ c • [g]`, is the identification of `L` with local
  -- homology.
  have hb : (baseChangeOrientationModuleIsoUnit F k).hom ▷ localHomology (A := ModuleCat.{w} k)
        (ModuleCat.of k k) (Z K.unop) p ≫ (λ_ _).hom ≫ (λ_ _).inv ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k _
          (baseChangeOrientationModuleLocalHomologyEquiv k F (1 ⊗ₜ orientationModuleBasis F ()))) ▷
          _ =
      ModuleCat.ofHom (baseChangeOrientationModuleLocalHomologyEquiv k F).toLinearMap ▷ _ := by
    rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      baseChangeOrientationModuleIsoUnit_hom_comp_ofHom_toSpanSingleton]
  simp only [Category.assoc]
  exact (reassoc_of% hb) _

/-- **The square of the cross product with the orientation line along a support map with the
connecting morphisms of relative cones**, at a compact set `K`, for `p = q + 1` and `b = dim F`.
The cross product with the orientation line on `𝓗⁰` of relative cones along `Z`, followed by
`Hom_k(L, -)` of the degree transport `b + (q + 1) = (b + q) + 1` and of the connecting morphism of
the cone of `univ ×ˢ N ⊆ F × M` along `K ↦ {0} ×ˢ Z K`, is `(-1)^b` times the connecting morphism
of the cone of `N ⊆ M` along `Z`, followed by the cross product with the orientation line on local
homology along `K ↦ N ∩ Z K` (`SymplecticGeometry.orientationLineCrossKPresheafHomOf`) and
`Hom_k(L, -)` of the map that `F × N → univ ×ˢ N` induces on local homology. -/
theorem relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app (q : ℕ)
    (K : (Compacts W)ᵒᵖ) :
    (relativeConeOrientationLineCrossOf k F N (q + 1) Z).app K ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          (homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
              (prodSupportOf {(0 : F)} Z))
              (by push_cast; ring : ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) =
                ((finrank ℝ F + q : ℕ) : ℤ) + 1))).app K) 0 ≫
          (relativeConeHomologyZeroδ (ModuleCat.of k k) (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
            (finrank ℝ F + q)).app K) =
      ((-1 : ℤ) ^ finrank ℝ F) •
        ((relativeConeHomologyZeroδ (ModuleCat.of k k) N Z q).app K ≫
          (orientationLineCrossKPresheafHomOf k F N q (relativeConeSupportOf N Z)).app K ≫
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
            (localHomologyMap (ModuleCat.of k k) (prodSubtypeToSubtypeProd N)
              (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K.unop)
              (finrank ℝ F + q))) := by
  rw [relativeConeOrientationLineCrossOf_app]
  have hsq := relativeConeKPresheafOfCycleCross_comp_relativeConeHomologyZeroδ_app
    (R := ModuleCat.of k k) (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
    (orientationCycle_comp_d k F) N Z q (finrank ℝ F + q) rfl K
  -- the objects between the maps agree only by unfolding the K-presheaves, so the steps are
  -- combined by a general identity in `ModuleCat k`, applied by `exact`
  have G : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ : ModuleCat.{w} k} {s₁ s₂ s : ℤ}
      {a : X₀ ⟶ X₁} {u : X₁ ⟶ X₂} {Φ : X₂ ⟶ X₃} {t : X₁ ⟶ X₄} {u' : X₄ ⟶ X₃} {δ : X₀ ⟶ X₅}
      {x₁ : X₅ ⟶ X₆} {x₂ : X₆ ⟶ X₇} {x₃ : X₇ ⟶ X₈} {m : X₈ ⟶ X₄} {φ' : X₈ ⟶ X₉}
      {ψ : X₉ ⟶ X₃} {o : X₅ ⟶ X₉}, s₁ * s₂ = s → a ≫ t = s₂ • (δ ≫ x₁ ≫ x₂ ≫ x₃ ≫ m) →
      u ≫ Φ = t ≫ u' → m ≫ u' = φ' ≫ ψ → x₁ ≫ x₂ ≫ x₃ ≫ φ' = o →
      (s₁ • (a ≫ u)) ≫ Φ = s • (δ ≫ o ≫ ψ) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs ht hu hn ho
    subst hs ho
    rw [Preadditive.zsmul_comp, Category.assoc, hu, reassoc_of% ht, Preadditive.zsmul_comp,
      smul_smul]
    simp only [Category.assoc, hn]
  -- the signs: `(-1)^(b (q + 1)) (-1)^(b q) = (-1)^b`
  have hs : (-1 : ℤ) ^ (finrank ℝ F * (q + 1)) * (-1) ^ (finrank ℝ F * q) = (-1) ^ finrank ℝ F := by
    rw [← pow_add, show finrank ℝ F * (q + 1) + finrank ℝ F * q =
      finrank ℝ F + 2 * (finrank ℝ F * q) by ring, pow_add, pow_mul]
    simp
  exact G hs hsq
    ((unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).naturality _).symm
    ((unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).naturality _)
    (localHomologyMulCross_orientationCycle_comp_unitNatIso_hom_comp_pre_app k F
      (relativeConeSupportOf N Z) q K)

end SupportMap

/-- **The cross product with the orientation line of `F` on `𝓗⁰` of relative cones.** For a
subset `N` of a space `M` and `p : ℕ`, the morphism of K-presheaves of `k`-modules on `M` from
`K ↦ H⁰` of the relative cone of `N ⊆ M` in degree `p` to `K ↦ Hom_k(L, H⁰)` of the relative cone
of `univ ×ˢ N ⊆ F × M` in degree `dim F + p` at `z(K)`, with `L = k ⊗ o_F`. It is
`SymplecticGeometry.relativeConeOrientationLineCrossOf` along `Compacts.coeOrderHom`, whose target,
the relative cone along `K ↦ {0} ×ˢ K`, is read as the pullback along `z`
(`SymplecticGeometry.pullback_obj_relativeConeKPresheafOf_zeroSectionProd`). It sends `u` to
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
        ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) :=
  relativeConeOrientationLineCrossOf k F N p (Compacts.coeOrderHom (TopCat.of M)) ≫
    Functor.whiskerRight (Functor.whiskerRight
        (eqToHom (pullback_obj_relativeConeKPresheafOf_zeroSectionProd (ModuleCat.of k k) F
          (finrank ℝ F + p) (univ ×ˢ N)).symm)
        (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0))
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))

lemma relativeConeOrientationLineCross_def :
    relativeConeOrientationLineCross k F N p =
      relativeConeOrientationLineCrossOf k F N p (Compacts.coeOrderHom (TopCat.of M)) ≫
        Functor.whiskerRight (Functor.whiskerRight
            (eqToHom (pullback_obj_relativeConeKPresheafOf_zeroSectionProd (ModuleCat.of k k) F
              (finrank ℝ F + p) (univ ×ˢ N)).symm)
            (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0))
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) :=
  (rfl)

/-- **The components of `SymplecticGeometry.relativeConeOrientationLineCross`**: at `K`, the sign
`(-1)^(dim F · p)` times `H⁰` of the cross product with the relative cycle
`SymplecticGeometry.orientationCycle` on relative cones, followed by the map `X ⟶ Hom_k(L, X)`
that `MonoidalClosed.unitNatIso` and precomposition with the coordinate
`TauCeti.baseChangeOrientationModuleIsoUnit : L ≅ k` give. -/
theorem relativeConeOrientationLineCross_app (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (relativeConeOrientationLineCross k F N p).app K = ((-1 : ℤ) ^ (finrank ℝ F * p)) •
      (homologyMap ((relativeConeKPresheafZeroSectionCross N (ModuleCat.of k k) F p
          (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
          (orientationCycle_comp_d k F)).app K) 0 ≫
        (unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).app
          (HomologicalComplex.homology (((TopCat.KPresheaf.pullback (zeroSectionProd F M)).obj
            (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
              (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + p))).obj K) 0)) := by
  rw [relativeConeOrientationLineCross_def, NatTrans.comp_app,
    relativeConeOrientationLineCrossOf_app, Preadditive.zsmul_comp, Category.assoc,
    relativeConeKPresheafZeroSectionCross_def,
    NatTrans.comp_app (relativeConeKPresheafOfCycleCross _ _ _ _ _ _), homologyMap_comp,
    Category.assoc]
  exact congrArg (fun h ↦ _ • (_ ≫ h))
    ((unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).naturality _).symm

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
  rw [relativeConeOrientationLineCross_def, NatTrans.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply, Functor.whiskerRight_app, Functor.whiskerRight_app,
    ModuleCat.ihom_map_hom_apply, relativeConeOrientationLineCrossOf_app_apply, map_smul,
    relativeConeKPresheafZeroSectionCross_def,
    NatTrans.comp_app (relativeConeKPresheafOfCycleCross _ _ _ _ _ _), homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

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
    ((reassoc_of% localChainKPresheafHomologyIsoOf_inv_app_comp_homologyMap_orientationCycleCross
      k F p (Compacts.coeOrderHom (TopCat.of M)) K) _)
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

/-- `localChainKPresheafHomologyIso_inv_app_comp_inr_comp_zeroSectionCross`
composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a nested composite `(_ ≫ _) ≫ _`.
theorem localChainKPresheafHomologyIso_inv_app_comp_inr_comp_zeroSectionCross_assoc
    (K : (Compacts (TopCat.of M))ᵒᵖ)
    {Z : ModuleCat.{w} k}
    (h : HomologicalComplex.homology (((TopCat.KPresheaf.pullback (zeroSectionProd F M)).obj
      (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
        (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + p))).obj K) 0 ⟶ Z) :
    (localChainKPresheafHomologyIso (ModuleCat.of k k) M p p (sub_self _)).inv.app K ≫
        homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) N
          (Compacts.coeOrderHom (TopCat.of M)) p)).app K) 0 ≫
        homologyMap ((relativeConeKPresheafZeroSectionCross N (ModuleCat.of k k) F p
          (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
          (orientationCycle_comp_d k F)).app K) 0 ≫ h =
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
            (zeroSectionProd F M).hom.continuous K.unop))) 0 ≫ h :=
  (whisker_eq _ (Category.assoc _ _ _)).symm.trans
    (((reassoc_of% localChainKPresheafHomologyIso_inv_app_comp_inr_comp_zeroSectionCross
      k F N p K) h).trans (Category.assoc _ _ _))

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
  -- The sign `(-1)^(b p)` of the definition cancels that of the cross product on the relative term.
  have E := congrArg (((-1 : ℤ) ^ (finrank ℝ F * p)) • ·)
    (localChainKPresheafHomologyIso_inv_app_comp_inr_comp_zeroSectionCross k F N p K)
  have hs {A B C : ModuleCat.{w} k} (f : A ⟶ B) (g : B ⟶ C) :
      ((-1 : ℤ) ^ (finrank ℝ F * p)) • ((((-1 : ℤ) ^ (finrank ℝ F * p)) • f) ≫ g) = f ≫ g := by
    rw [Preadditive.zsmul_comp, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  replace E := E.trans (hs _ _)
  -- Precomposition with `f` of `X ⟶ Hom_k(L, X)` given by the coordinate `L ≅ k`.
  have hU {X Y : ModuleCat.{w} k} (f : X ⟶ Y) :
      f ≫ curry ((baseChangeOrientationModuleIsoUnit F k).hom ▷ Y ≫ (λ_ Y).hom) =
        curry ((baseChangeOrientationModuleIsoUnit F k).hom ▷ X ≫ (λ_ X).hom ≫ f) := by
    rw [← curry_natural_left, whisker_exchange_assoc]
    -- `exact`: the target of the coordinate is `ModuleCat.of k k`, which is `𝟙_ (ModuleCat k)` of
    -- `leftUnitor_naturality` only by unfolding.
    exact congrArg (fun h ↦ curry (_ ≫ h)) (leftUnitor_naturality f)
  rw [Iso.app_inv, relativeConeOrientationLineCross_app, NatTrans.comp_app, unitNatIso_hom_app,
    curry_pre_app, orientationLineCrossKPresheafHom_app]
  -- Terms rather than `rw`: the components of `relativeConeOrientationLineCross` are typed by the
  -- values of the pullback along `z` and of `homologyFunctor`, and the right side of `E` by local
  -- homology groups at `Compacts.map z _ K`; they agree only by unfolding.
  refine (congrArg (_ ≫ ·) (Preadditive.comp_zsmul _ _ _)).trans
    ((Preadditive.comp_zsmul _ _ _).trans ?_)
  refine (congrArg (_ • ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm)).trans ?_
  refine (Preadditive.zsmul_comp _ _ _).symm.trans ((congrArg (· ≫ _) E).trans ((hU _).trans ?_))
  refine Eq.trans ?_ (curry_natural_right (C := ModuleCat.{w} k) _ _)
  refine congrArg curry ?_
  -- The coordinate `L ≅ k`, followed by `c ↦ c • [g]`, is the identification of `L` with local
  -- homology.
  have hb : (baseChangeOrientationModuleIsoUnit F k).hom ▷ localHomology (A := ModuleCat.{w} k)
        (ModuleCat.of k k) (K.unop : Set M) p ≫ (λ_ _).hom ≫ (λ_ _).inv ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k _
          (baseChangeOrientationModuleLocalHomologyEquiv k F (1 ⊗ₜ orientationModuleBasis F ()))) ▷
          _ =
      ModuleCat.ofHom (baseChangeOrientationModuleLocalHomologyEquiv k F).toLinearMap ▷ _ := by
    rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      baseChangeOrientationModuleIsoUnit_hom_comp_ofHom_toSpanSingleton]
  simp only [Category.assoc]
  -- `exact`: `hb` is typed by `localHomology` at `K`, and the goal by the values of
  -- `localHomologyKPresheaf`, which are those groups only by unfolding.
  exact (reassoc_of% hb) _

omit [FiniteDimensional ℝ F] in
/-- The identification of the pullback along `z` of the cone of `univ ×ˢ N ⊆ F × M` at `K` with
that cone at `z(K)`, followed by the degree transport `b + (q + 1) = (b + q) + 1` and the
connecting morphism of that cone at `z(K)`, is the degree transport and the connecting morphism of
the cone along `K ↦ {0} ×ˢ K` at `K`, followed by the identification of the local homology groups
of the two supports. -/
private lemma homologyMap_eqToHom_comp_relativeConeHomologyZeroδ_app_zeroSectionProd (q : ℕ)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    homologyMap ((eqToHom (pullback_obj_relativeConeKPresheafOf_zeroSectionProd
        (ModuleCat.of k k) F ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) (univ ×ˢ N)).symm).app K) 0 ≫
      homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
        (Compacts.coeOrderHom (TopCat.of (F × M))))
        (by push_cast; ring : ((finrank ℝ F + (q + 1) : ℕ) : ℤ) =
          ((finrank ℝ F + q : ℕ) : ℤ) + 1))).app
        (op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous K.unop))) 0 ≫
      (relativeConeHomologyZeroδ (ModuleCat.of k k) (univ ×ˢ N)
        (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + q)).app
        (op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous K.unop)) =
    homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
        (prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M))))
        (by omega : (finrank ℝ F : ℤ) + ((q : ℤ) + 1) = ((finrank ℝ F + q : ℕ) : ℤ) + 1))).app K)
        0 ≫
      (relativeConeHomologyZeroδ (ModuleCat.of k k) (univ ×ˢ N)
        (prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M))) (finrank ℝ F + q)).app K ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) · (finrank ℝ F + q))
        (relativeConeSupportOf_coeOrderHom_map_zeroSectionProd (F := F) N K.unop).symm) := by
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
      homologyMap (eqToHom (relativeConeKPresheafOf_obj_eq_of_eq (ModuleCat.of k k)
        ((finrank ℝ F + q : ℕ) + 1 : ℤ)
        (Z' := prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M)))
        (K := op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous K.unop))
        (K' := K) (DFunLike.congr_fun (coeOrderHom_comp_map_zeroSectionProd F) K.unop))) 0 := by
    simp only [eqToHom_app, ← homologyMap_comp, eqToHom_trans]
    -- `erw`: the two maps on the left meet at the pullback of the cone at `K`, written once as
    -- that and once as the cone at `z(K)`
    erw [← homologyMap_comp, eqToHom_trans]
  exact ((reassoc_of% hE) _).trans (congrArg (_ ≫ ·)
    (homologyMap_eqToHom_comp_relativeConeHomologyZeroδ_app (ModuleCat.of k k)
      (N := univ ×ˢ N) (Compacts.coeOrderHom (TopCat.of (F × M))) (finrank ℝ F + q)
      (Z' := prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of M)))
      (K := op (Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous K.unop))
      (K' := K) (DFunLike.congr_fun (coeOrderHom_comp_map_zeroSectionProd F) K.unop)))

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
  rw [relativeConeOrientationLineCross_app]
  rw [Preadditive.zsmul_comp, Category.assoc]
  -- `erw`: the naturality square is stated for the identity functor, whose `map` is unfolded here
  erw [← (unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).naturality]
  simp only [Functor.id_map]
  rw [relativeConeKPresheafZeroSectionCross_def, NatTrans.comp_app, homologyMap_comp]
  have hsq := relativeConeKPresheafOfCycleCross_comp_relativeConeHomologyZeroδ_app
    (R := ModuleCat.of k k) (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
    (orientationCycle_comp_d k F) N (Compacts.coeOrderHom (TopCat.of M)) q (finrank ℝ F + q) rfl K
  -- the objects between the maps agree only by unfolding the K-presheaves, so the steps are
  -- combined by two general identities in `ModuleCat k`, applied by `exact`
  have G₁ : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ Y₂ Y₄ : ModuleCat.{w} k} {s : ℤ} {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂}
      {c : X₂ ⟶ X₃} {d : X₃ ⟶ X₄} {φ : X₄ ⟶ X₅} {b' : X₁ ⟶ Y₂} {δ' : Y₂ ⟶ Y₄} {g : Y₄ ⟶ X₄}
      {r : X₀ ⟶ Y₄}, b ≫ c ≫ d = b' ≫ δ' ≫ g → a ≫ b' ≫ δ' = r →
      s • ((a ≫ b) ≫ (c ≫ d) ≫ φ) = s • (r ≫ g ≫ φ) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
    subst h₂
    simp only [Category.assoc, reassoc_of% h₁]
  have G₂ : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : ModuleCat.{w} k} {s₁ s₂ s : ℤ} {δ : X₀ ⟶ X₁}
      {x₁ : X₁ ⟶ X₂} {x₂ : X₂ ⟶ X₃} {x₃ : X₃ ⟶ X₄} {m : X₄ ⟶ X₅} {e : X₅ ⟶ X₆} {φ : X₆ ⟶ X₇}
      {m' : X₄ ⟶ X₆} {φ' : X₄ ⟶ X₈} {o : X₁ ⟶ X₈} {ψ : X₈ ⟶ X₇}, s₁ * s₂ = s → m ≫ e = m' →
      m' ≫ φ = φ' ≫ ψ → x₁ ≫ x₂ ≫ x₃ ≫ φ' = o →
      s₁ • ((s₂ • (δ ≫ x₁ ≫ x₂ ≫ x₃ ≫ m)) ≫ e ≫ φ) = s • (δ ≫ o ≫ ψ) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hm hn ho
    subst hs ho
    rw [Preadditive.zsmul_comp, smul_smul]
    simp only [Category.assoc, reassoc_of% hm, hn]
  -- the signs: `(-1)^(b (q + 1)) (-1)^(b q) = (-1)^b`
  have hs : (-1 : ℤ) ^ (finrank ℝ F * (q + 1)) * (-1) ^ (finrank ℝ F * q) = (-1) ^ finrank ℝ F := by
    rw [← pow_add, show finrank ℝ F * (q + 1) + finrank ℝ F * q =
      finrank ℝ F + 2 * (finrank ℝ F * q) by ring, pow_add, pow_mul]
    simp
  refine (G₁ (homologyMap_eqToHom_comp_relativeConeHomologyZeroδ_app_zeroSectionProd k F N q K)
    hsq).trans ?_
  exact G₂ hs
    (localHomologyMap_comp_eqToHom (ModuleCat.of k k) _
      (relativeConeSupportOf_coeOrderHom_map_zeroSectionProd (F := F) N K.unop).symm _)
    ((unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom).naturality _)
    (localHomologyMulCross_orientationCycle_comp_unitNatIso_hom_comp_pre_app k F
      (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M))) q K)

/-- **Off `N`, the cross product with the orientation line on `𝓗⁰` of relative cones is an
isomorphism at points.** For a subset `N` of a `T₁` space `M`, `p : ℕ` and a point `x ∉ N`, the
component of `SymplecticGeometry.relativeConeOrientationLineCross` at `{x}` is an isomorphism. -/
theorem isIso_relativeConeOrientationLineCross_app_singleton_of_notMem [T1Space M] {x : M}
    (hx : x ∉ N) : IsIso ((relativeConeOrientationLineCross k F N p).app (op {x})) := by
  -- At `{x}` and at `z({x}) = {(0, x)}` the first terms of both relative cones vanish, so
  -- `H⁰(inr)` is an isomorphism on both sides; the square
  -- `mappingConeInr_comp_relativeConeOrientationLineCross` then reduces the claim to
  -- `isIso_orientationLineCrossKPresheafHom_app_singleton`.
  have hM := isIso_inr_relativeConeInclusion_app_of_disjoint (ModuleCat.of k k) p
    (N := N) (Z := Compacts.coeOrderHom (TopCat.of M)) (L := {x})
    (by rw [Compacts.coeOrderHom_singleton]; exact disjoint_singleton_right.2 hx)
  have hFM := isIso_inr_relativeConeInclusion_app_of_disjoint (ModuleCat.of k k) (finrank ℝ F + p)
    (N := univ ×ˢ N) (Z := Compacts.coeOrderHom (TopCat.of (F × M)))
    (L := Compacts.map (zeroSectionProd F M) (zeroSectionProd F M).hom.continuous {x})
    (by
      rw [Compacts.map_singleton, Compacts.coeOrderHom_singleton]
      exact disjoint_singleton_right.2 fun h ↦ hx (mem_prod.1 h).2)
  have := isIso_orientationLineCrossKPresheafHom_app_singleton k F M p x
  have h := NatTrans.congr_app (mappingConeInr_comp_relativeConeOrientationLineCross k F N p)
    (op {x})
  rw [NatTrans.comp_app] at h
  -- `hM` and `hFM` are passed with `@`: after `NatTrans.mappingConeInr_app` the goals still write
  -- the middle object as `(NatTrans.mappingConeFunctor _).obj (op _)`, while `hM` and `hFM` write
  -- it as `mappingCone ((relativeConeInclusion _ _ _ _).app (op _))`. The two agree only by
  -- unfolding (Tau Ceti's `rfl` lemma `NatTrans.mappingConeFunctor_obj`), which instance search
  -- does not do.
  refine @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ ?_ ?_ h
  · rw [Functor.whiskerRight_app, NatTrans.mappingConeInr_app]
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ hM
  · simp only [NatTrans.comp_app, Functor.whiskerRight_app, TopCat.KPresheaf.pullback_map_app,
      NatTrans.mappingConeInr_app]
    refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this ?_)
    exact @Functor.map_isIso _ _ _ _ _ _ _ _
      (IsIso.comp_isIso' (Iso.isIso_inv ((localChainKPresheafHomologyIso _ _ _ _ _).app _))
        (@Functor.map_isIso _ _ _ _ _ _ _ _ hFM))

end SymplecticGeometry
