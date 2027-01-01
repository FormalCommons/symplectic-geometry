/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.BaseChangeIsoUnit
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ZeroSectionCross
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.CycleCross.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.CycleCross.Boundary
public import SymplecticGeometry.CategoryTheory.Monoidal.Closed.IsoUnit
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CycleCrossHomology
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.LineTwist
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The cross product with the orientation line on `𝓗⁰` of relative cones

Let `k` be a commutative ring, `F` a finite-dimensional real normed space of dimension `b`, with
integral orientation line `o_F`, and `L = k ⊗ o_F`. Let `N` be any subset of a space `M`, `p : ℕ`,
and `Z` a monotone support map from the compact sets of a space `W` to the subsets of `M`. This
file builds the cross product with the orientation line of `F` on the cohomology in degree `0` of
the relative cone K-presheaves along `Z`, a morphism of K-presheaves of `k`-modules on `W`

`K ↦ H⁰(Cone(N ⊆ M; Z)_p K) ⟶ K ↦ Hom_k(L, H⁰(Cone(univ ×ˢ N ⊆ F × M; {0} ×ˢ Z)_(b+p) K))`

(`SymplecticGeometry.relativeConeOrientationLineCrossOf`), curried in `L` as
`SymplecticGeometry.orientationLineCrossKPresheafHomOf` is.

It is built from the cross product with a relative cycle on relative cones,
`SymplecticGeometry.relativeConeKPresheafOfCycleCross`, for the coefficient map `λ_`: the
generator `g` of `o_F` selected by the identity chart (`TauCeti.orientationModuleBasis`) gives the
class `[g] ∈ H_b(F, F ∖ {0}; k)` (Tau Ceti's
`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`),
of which `SymplecticGeometry.orientationCycle` is a chosen representing relative cycle `e`. Then
a class `u` goes to the map `l ↦ c(l) • (-1)^(b p) • H⁰(e × -)(u)`, where `c` is the coordinate of
`L` along `1 ⊗ g` (`TauCeti.baseChangeOrientationModuleEquivSelf`). The sign `(-1)^(b p)` cancels
the one that the cross product with a relative cycle carries on homology
(`SymplecticGeometry.localChainKPresheafCycleCross_homologyMap_app_eq`), so that on the relative
term the morphism is exactly `orientationLineCrossKPresheafHomOf`
(`SymplecticGeometry.mappingConeInr_comp_relativeConeOrientationLineCrossOf`). Its square with
the connecting morphisms is
`SymplecticGeometry.relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app`.

Nothing here uses a manifold structure.

## Main definitions

* `SymplecticGeometry.orientationCycle`: a relative cycle of `(F, F ∖ {0})` whose class is that
  of the generator of the orientation line.
* `SymplecticGeometry.relativeConeOrientationLineCrossOf`: the cross product with the orientation
  line on `𝓗⁰` of relative cones along a support map `Z`.

## Main results

* `SymplecticGeometry.relativeConeOrientationLineCrossOf_app`,
  `SymplecticGeometry.relativeConeOrientationLineCrossOf_app_apply`: its components and values.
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

/-- The map `Y ⟶ Hom_k(L, Y)` that `MonoidalClosed.unitNatIsoOfIsoUnit` gives for
`TauCeti.baseChangeOrientationModuleIsoUnit : L ≅ k` sends `y` to `l ↦ c(l) • y`, for the
coordinate `c` of `L = k ⊗ o_F`. -/
lemma unitNatIsoOfIsoUnit_baseChangeOrientationModuleIsoUnit_hom_app_apply (Y : ModuleCat.{w} k)
    (y : Y) (l : k ⊗[ℤ] orientationModule F) :
    (((unitNatIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).hom.app Y).hom y).hom l =
      baseChangeOrientationModuleEquivSelf F k l • y := by
  rw [unitNatIsoOfIsoUnit_hom_app, ModuleCat.monoidalClosed_curry,
    ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    baseChangeOrientationModuleIsoUnit_hom, ConcreteCategory.hom_ofHom,
    LinearEquiv.coe_toLinearMap]
  -- `exact`: `leftUnitor_hom_apply` is stated for `𝟙_ (ModuleCat k) ⊗ Y`, and the element here lies
  -- in `ModuleCat.of k k ⊗ Y`, which is that tensor product only by unfolding `𝟙_`.
  exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _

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
`SymplecticGeometry.relativeConeOrientationLineCrossOf`, is the component at `K` of the cross
product with the orientation line along `Z'`
(`SymplecticGeometry.orientationLineCrossKPresheafHomOf`). -/
private lemma localHomologyMulCross_orientationCycle_comp_unitNatIsoOfIsoUnit_hom_app
    {Y : Type w} [TopologicalSpace Y] {W : TopCat.{w}} (Z' : Compacts W →o Set Y) (q : ℕ)
    (K : (Compacts W)ᵒᵖ) :
    (λ_ (localHomology (ModuleCat.of k k) (Z' K.unop) q)).inv ≫
      (((localChainComplex (ModuleCat.of k k) ({0} : Set F)).liftCycles (orientationCycle k F) _
        rfl (orientationCycle_comp_d k F _) ≫
        (localChainComplex (ModuleCat.of k k) ({0} : Set F)).homologyπ (finrank ℝ F)) ▷
          localHomology (ModuleCat.of k k) (Z' K.unop) q) ≫
      localHomologyMulCross (λ_ (ModuleCat.of k k)).hom {(0 : F)} (Z' K.unop) (finrank ℝ F) q
        (finrank ℝ F + q) rfl ≫
      (unitNatIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).hom.app _ =
    (orientationLineCrossKPresheafHomOf k F Y q Z').app K := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (u : localHomology (A := ModuleCat.{w} k)
    (ModuleCat.of k k) (Z' K.unop) q) ↦ ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_))
  -- `exact`: the two sides are elements of local homology groups that the values of
  -- `localHomologyFunctor` are only by unfolding, and the composite is applied only by unfolding
  -- the composition of `ModuleCat`
  exact (unitNatIsoOfIsoUnit_baseChangeOrientationModuleIsoUnit_hom_app_apply k F _ _ l).trans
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
        𝕆ᵥ[k] F where
  app K := ((-1 : ℤ) ^ (finrank ℝ F * p)) •
    ((relativeConeOrientationCycleCrossOf k F N p Z).app K ≫
      (unitNatIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).hom.app _)
  naturality K K' f := by
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
      (relativeConeOrientationCycleCrossOf k F N p Z).naturality_assoc]
    exact congrArg (fun h ↦ _ • (_ ≫ h))
      ((unitNatIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).hom.naturality _)

/-- **The components of `SymplecticGeometry.relativeConeOrientationLineCrossOf`**: at `K`, the
sign `(-1)^(dim F · p)` times `H⁰` of the cross product with the relative cycle
`SymplecticGeometry.orientationCycle` on relative cones along `Z`, followed by the map
`X ⟶ Hom_k(L, X)` that `MonoidalClosed.unitNatIsoOfIsoUnit` gives for the coordinate
`TauCeti.baseChangeOrientationModuleIsoUnit : L ≅ k`. -/
theorem relativeConeOrientationLineCrossOf_app (K : (Compacts W)ᵒᵖ) :
    (relativeConeOrientationLineCrossOf k F N p Z).app K = ((-1 : ℤ) ^ (finrank ℝ F * p)) •
      (homologyMap ((relativeConeKPresheafOfCycleCross (λ_ (ModuleCat.of k k)).hom
          (orientationCycle k F) (orientationCycle_comp_d k F) N Z p).app K) 0 ≫
        (unitNatIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).hom.app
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
    (unitNatIsoOfIsoUnit_baseChangeOrientationModuleIsoUnit_hom_app_apply k F _ _ l)).trans ?_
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
        𝕆ᵥ[k] F := by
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
    rw [Preadditive.zsmul_comp, TauCeti.neg_one_pow_smul_neg_one_pow_smul]
  replace E := E.trans (hs _ _)
  -- Precomposition with `f` of `X ⟶ Hom_k(L, X)` given by the coordinate `L ≅ k`.
  have hU {X Y : ModuleCat.{w} k} (f : X ⟶ Y) :
      f ≫ curry ((baseChangeOrientationModuleIsoUnit F k).hom ▷ Y ≫ (λ_ Y).hom) =
        curry ((baseChangeOrientationModuleIsoUnit F k).hom ▷ X ≫ (λ_ X).hom ≫ f) := by
    rw [← curry_natural_left, whisker_exchange_assoc]
    -- `exact`: the target of the coordinate is `ModuleCat.of k k`, which is `𝟙_ (ModuleCat k)` of
    -- `leftUnitor_naturality` only by unfolding.
    exact congrArg (fun h ↦ curry (_ ≫ h)) (leftUnitor_naturality f)
  rw [Iso.app_inv, relativeConeOrientationLineCrossOf_app, unitNatIsoOfIsoUnit_hom_app,
    orientationLineCrossKPresheafHomOf_app]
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
`Hom_k(L, -)` of the connecting morphism of the cone of `univ ×ˢ N ⊆ F × M` along
`K ↦ {0} ×ˢ Z K` in degree `(b + q) + 1`, is `(-1)^b` times the connecting morphism of the cone of
`N ⊆ M` along `Z`, followed by the cross product with the orientation line on local homology along
`K ↦ N ∩ Z K` (`SymplecticGeometry.orientationLineCrossKPresheafHomOf`) and `Hom_k(L, -)` of the
map that `F × N → univ ×ˢ N` induces on local homology. The degrees `b + (q + 1)` of the target of
the cross product and `(b + q) + 1` of the source of the connecting morphism agree by unfolding,
so the two compose without a transport. -/
theorem relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app (q : ℕ)
    (K : (Compacts W)ᵒᵖ) :
    (relativeConeOrientationLineCrossOf k F N (q + 1) Z).app K ≫
        (𝕆ᵥ[k] F).map
          ((relativeConeHomologyZeroδ (ModuleCat.of k k) (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
            (finrank ℝ F + q)).app K) =
      ((-1 : ℤ) ^ finrank ℝ F) •
        ((relativeConeHomologyZeroδ (ModuleCat.of k k) N Z q).app K ≫
          (orientationLineCrossKPresheafHomOf k F N q (relativeConeSupportOf N Z)).app K ≫
          (𝕆ᵥ[k] F).map
            (localHomologyMap (ModuleCat.of k k) (prodSubtypeToSubtypeProd N)
              (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K.unop)
              (finrank ℝ F + q))) := by
  rw [relativeConeOrientationLineCrossOf_app]
  have hsq := relativeConeKPresheafOfCycleCross_comp_relativeConeHomologyZeroδ_app
    (R := ModuleCat.of k k) (λ_ (ModuleCat.of k k)).hom (orientationCycle k F)
    (orientationCycle_comp_d k F) N Z q (finrank ℝ F + q) rfl K
  -- `erw`: `hsq` transports along `b + (q + 1) = (b + q) + 1`, whose sides agree only by
  -- unfolding the addition of integers
  erw [eqToHom_app, eqToHom_refl, homologyMap_id, Category.id_comp] at hsq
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
    ((unitNatIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).hom.naturality _).symm
    ((unitNatIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).hom.naturality _)
    (localHomologyMulCross_orientationCycle_comp_unitNatIsoOfIsoUnit_hom_app k F
      (relativeConeSupportOf N Z) q K)

end SupportMap

end SymplecticGeometry
