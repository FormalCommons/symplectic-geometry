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
class `[g] ∈ H_b(F, F ∖ {0}; k)` (Tau Ceti's `TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`),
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
    ConcreteCategory.hom_ofHom, LinearEquiv.coe_coe, Functor.whiskerRight_app, homologyFunctor_map]

end SymplecticGeometry
