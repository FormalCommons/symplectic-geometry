/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Line
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pullback
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Closed
import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
import SymplecticGeometry.LinearAlgebra.TensorProduct.RankOne
import TauCeti.Topology.Sheaves.KSheaf.ToPresheaf

/-!
# The cross product with the orientation line along the zero section, on compact sets

Let `k` be a commutative ring, `F` a finite-dimensional real normed space of dimension `b`, with
integral orientation line `o_F`, and `L = k ⊗ o_F`. Let `Y` be a space and
`z : Y → F × Y`, `y ↦ (0, y)`, the zero section (`SymplecticGeometry.zeroSectionProd`). For a
compact set `K ⊆ Y`, the cross product with the orientation line of `F`

`L ⊗ Hₐ(Y, Y ∖ K; k) → H_(b+a)(F × Y, F × Y ∖ z(K); k)`

identifies `L` with `H_b(F, F ∖ {0}; k)` (Tau Ceti's
`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`), takes the cross product of local
homology along `{0}` and `K` (`SymplecticGeometry.localHomologyLinearCrossProd`), and restricts
from `{0} × K` to the equal set `z(K)`. Curried in `L`, these maps commute with restriction to
smaller compact sets, so they form a morphism of K-presheaves of `k`-modules on `Y`

`K ↦ Hₐ(Y, Y ∖ K; k)  ⟶  K ↦ Hom_k(L, H_(b+a)(F × Y, F × Y ∖ z(K); k))`

(`SymplecticGeometry.orientationLineCrossKPresheafHom`). Its target is Tau Ceti's pullback
`z^* P` of the local homology K-presheaf `P` of `F × Y` in degree `b + a`, followed by the
internal hom `ihom L`; this is the form in which the sheaf of `z^* P`, twisted by `Hom(L, -)`,
is read through `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`. At a singleton `{y}` the
morphism is the pointwise cross product `SymplecticGeometry.orientationLineCross` at `y`, up to
the restriction from `(0, y)` to `z({y})`
(`SymplecticGeometry.orientationLineCrossKPresheafHom_app_singleton_apply`), which is bijective
for a `T₁` space `Y`.

For a Hausdorff space `Y` modelled on a real normed space `E'` of dimension `a`, both K-presheaves
are K-sheaves: the source is the orientation K-sheaf of `Y` (`TauCeti.orientationKSheaf`), and the
target is a K-sheaf because the local homology K-presheaf of the manifold `F × Y` is one in its
dimension, the pullback along the injective map `z` keeps K-sheaves
(`TopCat.KPresheaf.IsKSheaf.pullback`), and `ihom L` preserves limits and, `L` being finitely
presented, filtered colimits (`ModuleCat.preservesFilteredColimits_ihom`). A morphism of K-sheaves
that is an isomorphism at every singleton is an isomorphism
(`TopCat.KPresheaf.IsKSheaf.isIso_of_forall_isIso_app_singleton`), so the morphism is an
isomorphism of K-presheaves (`SymplecticGeometry.isIso_orientationLineCrossKPresheafHom`).

## Main definitions

* `SymplecticGeometry.zeroSectionProd`: the zero section `y ↦ (0, y)` of `F × Y`.
* `SymplecticGeometry.orientationLineCrossKPresheafHom`: the cross product with the orientation
  line of `F`, as a morphism of K-presheaves on `Y`.

## Main results

* `SymplecticGeometry.orientationLineCrossKPresheafHom_app_apply`: its value on a compact set.
* `SymplecticGeometry.orientationLineCrossKPresheafHom_app_singleton_apply`: at a singleton, it
  is `SymplecticGeometry.orientationLineCross`.
* `SymplecticGeometry.isIso_orientationLineCrossKPresheafHom`: for a Hausdorff space modelled on a
  finite-dimensional real normed space, it is an isomorphism of K-presheaves.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the relative cross
  product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix A.1 (K-sheaves) and
  Definition A.6.2 (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite Set Topology Module
  TopologicalSpace
open scoped TensorProduct

universe w

namespace SymplecticGeometry

open TauCeti

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] (Y : Type w)
  [TopologicalSpace Y]

/-- The **zero section** `y ↦ (0, y)` of the product `F × Y`, as a morphism of `TopCat`. -/
def zeroSectionProd : TopCat.of Y ⟶ TopCat.of (F × Y) :=
  TopCat.ofHom ((ContinuousMap.const Y (0 : F)).prodMk (ContinuousMap.id Y))

variable {F Y} in
/-- The zero section sends `y` to `(0, y)`. -/
@[simp]
theorem zeroSectionProd_apply (y : Y) : zeroSectionProd F Y y = ((0 : F), y) :=
  (rfl)

/-- The zero section is injective. -/
theorem injective_zeroSectionProd : Function.Injective (zeroSectionProd F Y) := fun y y' h ↦ by
  rw [zeroSectionProd_apply, zeroSectionProd_apply] at h
  exact (Prod.mk.inj h).2

/-- The image of a set `K` under the zero section is `{0} × K`. -/
theorem image_zeroSectionProd (K : Set Y) : zeroSectionProd F Y '' K = {(0 : F)} ×ˢ K := by
  rw [singleton_prod]
  exact image_congr fun y _ ↦ zeroSectionProd_apply y

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F] (a : ℕ)

/-- Tau Ceti's identification of `k ⊗ o_F` with `H_b(F, F ∖ {0}; k)`, `b = dim F`, as a morphism
of `ModuleCat k` into the local homology of `F` at `0`. -/
private def baseChangeOrientationModuleLocalHomologyHom :
    ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⟶
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) {(0 : F)} (finrank ℝ F) :=
  ModuleCat.ofHom (baseChangeOrientationModuleLocalHomologyEquiv k F).toLinearMap

/-- The cross product with the orientation line of `F` on a set `K ⊆ Y`, before currying:
`(k ⊗ o_F) ⊗ Hₐ(Y, Y ∖ K; k) → H_(b+a)(F × Y, F × Y ∖ z(K); k)`, the cross product along `{0}`
and `K` of the class of `H_b(F, F ∖ {0}; k)` that corresponds to the first factor with the
second, restricted to `z(K) = {0} × K`. -/
private def orientationLineCrossKPresheafHomApp (K : Set Y) :
    ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⊗
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) K a ⟶
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (zeroSectionProd F Y '' K)
        (finrank ℝ F + a) :=
  (baseChangeOrientationModuleLocalHomologyHom k F ▷ _) ≫
    localHomologyLinearCrossProd k {(0 : F)} K (finrank ℝ F) a ≫
    localHomologyRestriction (ModuleCat.of k k) (image_zeroSectionProd F Y K).subset
      (finrank ℝ F + a)

private theorem orientationLineCrossKPresheafHomApp_naturality {K K' : Set Y} (h : K' ⊆ K) :
    _ ◁ localHomologyRestriction (ModuleCat.of k k) h a ≫
        orientationLineCrossKPresheafHomApp k F Y a K' =
      orientationLineCrossKPresheafHomApp k F Y a K ≫
        localHomologyRestriction (ModuleCat.of k k) (image_mono h) (finrank ℝ F + a) := by
  rw [orientationLineCrossKPresheafHomApp, orientationLineCrossKPresheafHomApp,
    whisker_exchange_assoc, ← id_tensorHom,
    ← localHomologyRestriction_refl (ModuleCat.of k k) {(0 : F)} (finrank ℝ F),
    ← localHomologyLinearCrossProd_comp_localHomologyRestriction_assoc]
  simp only [Category.assoc, localHomologyRestriction_comp]

/-- `orientationLineCrossKPresheafHomApp` on a compact set, typed by the values of the two
K-presheaves, which are by definition local homology groups (`TauCeti.localHomologyKPresheaf_obj`,
`TopCat.KPresheaf.pullback_obj_obj`). -/
private def orientationLineCrossKPresheafHomAppCompacts (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⊗
        (localHomologyKPresheaf (ModuleCat.of k k) Y a).obj K ⟶
      ((TopCat.KPresheaf.pullback (zeroSectionProd F Y)).obj
        (localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (finrank ℝ F + a))).obj K :=
  orientationLineCrossKPresheafHomApp k F Y a (K.unop : Set Y)

private theorem orientationLineCrossKPresheafHomAppCompacts_naturality
    {K K' : (Compacts (TopCat.of Y))ᵒᵖ} (f : K ⟶ K') :
    _ ◁ (localHomologyKPresheaf (ModuleCat.of k k) Y a).map f ≫
        orientationLineCrossKPresheafHomAppCompacts k F Y a K' =
      orientationLineCrossKPresheafHomAppCompacts k F Y a K ≫
        ((TopCat.KPresheaf.pullback (zeroSectionProd F Y)).obj
          (localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (finrank ℝ F + a))).map f := by
  rw [localHomologyKPresheaf_map, TopCat.KPresheaf.pullback_obj_map, localHomologyKPresheaf_map]
  -- The maps of both K-presheaves are restrictions of local homology.
  exact orientationLineCrossKPresheafHomApp_naturality k F Y a (leOfHom f.unop)

/-- **The cross product with the orientation line of `F` along the zero section**, as a morphism
of K-presheaves of `k`-modules on `Y`: on a compact set `K`, it sends a class
`u ∈ Hₐ(Y, Y ∖ K; k)` to the linear map `L → H_(b+a)(F × Y, F × Y ∖ z(K); k)`,
`L = k ⊗ o_F`, that takes `l` to the cross product of `l` with `u`
(`SymplecticGeometry.orientationLineCrossKPresheafHom_app_apply`). The target is the pullback
along the zero section `z` of the local homology K-presheaf of `F × Y` in degree `dim F + a`,
followed by the internal hom out of `L`. -/
def orientationLineCrossKPresheafHom :
    localHomologyKPresheaf (ModuleCat.of k k) Y a ⟶
      (TopCat.KPresheaf.pullback (zeroSectionProd F Y)).obj
          (localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (finrank ℝ F + a)) ⋙
        ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) where
  app K := curry (orientationLineCrossKPresheafHomAppCompacts k F Y a K)
  naturality K K' h := by
    rw [Functor.comp_map, ← curry_natural_left, ← curry_natural_right]
    exact congrArg curry (orientationLineCrossKPresheafHomAppCompacts_naturality k F Y a h)

/-- **The value of `orientationLineCrossKPresheafHom` on a compact set `K`**: it sends a class
`u ∈ Hₐ(Y, Y ∖ K; k)` to the map taking `l ∈ k ⊗ o_F` to the cross product along `{0}` and `K` of
the class of `H_b(F, F ∖ {0}; k)` that corresponds to `l` with `u`, restricted from `{0} × K` to
the image `z(K)` of `K` under the zero section. -/
theorem orientationLineCrossKPresheafHom_app_apply (K : Compacts (TopCat.of Y))
    (u : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (K : Set Y) a)
    (l : k ⊗[ℤ] orientationModule F) :
    (((orientationLineCrossKPresheafHom k F Y a).app (op K)).hom u).hom l =
      localHomologyRestriction (ModuleCat.of k k) (image_zeroSectionProd F Y (K : Set Y)).subset
        (finrank ℝ F + a)
        (localHomologyLinearCrossProd k {(0 : F)} (K : Set Y) (finrank ℝ F) a
          (baseChangeOrientationModuleLocalHomologyEquiv k F l ⊗ₜ u)) :=
  (rfl)

/-- **At a singleton `{y}`, `orientationLineCrossKPresheafHom` is the cross product
`SymplecticGeometry.orientationLineCross` at `y`**: it sends `u ∈ Hₐ(Y, Y ∖ {y}; k)` to the map
taking `l ∈ k ⊗ o_F` to `orientationLineCross k F y a (l ⊗ u)`, restricted from the point
`(0, y)` to the equal set `z({y})`. -/
theorem orientationLineCrossKPresheafHom_app_singleton_apply (y : Y)
    (u : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a)
    (l : k ⊗[ℤ] orientationModule F) :
    (((orientationLineCrossKPresheafHom k F Y a).app (op {y})).hom u).hom l =
      localHomologyRestriction (ModuleCat.of k k)
        (S := zeroSectionProd F Y '' {y}) (T := {((0 : F), y)})
        (by rw [image_singleton, zeroSectionProd_apply]) (finrank ℝ F + a)
        (orientationLineCross k F y a (l ⊗ₜ u)) := by
  have h := ConcreteCategory.congr_hom
    (localHomologyLinearCross_comp_localHomologyRestriction k (0 : F) y (finrank ℝ F) a)
    (baseChangeOrientationModuleLocalHomologyEquiv k F l ⊗ₜ u)
  rw [orientationLineCrossKPresheafHom_app_apply, orientationLineCross_tmul]
  exact (congrArg (localHomologyRestriction (ModuleCat.of k k)
    (image_zeroSectionProd F Y {y}).subset (finrank ℝ F + a)).hom h.symm).trans
      (localHomologyRestriction_comp_apply _ _ _ _ _)

/-- At a singleton `{y}` of a `T₁` space, the component of `orientationLineCrossKPresheafHom` is
an isomorphism. -/
theorem isIso_orientationLineCrossKPresheafHom_app_singleton [T1Space Y] (y : Y) :
    IsIso ((orientationLineCrossKPresheafHom k F Y a).app (op {y})) := by
  -- The restriction from `(0, y)` to the equal set `z({y})` is bijective, with inverse the
  -- restriction back.
  have h₁ : zeroSectionProd F Y '' {y} ⊆ {((0 : F), y)} := by
    rw [image_singleton, zeroSectionProd_apply]
  have h₂ : {((0 : F), y)} ⊆ zeroSectionProd F Y '' {y} := by
    rw [image_singleton, zeroSectionProd_apply]
  let r : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) {((0 : F), y)}
      (finrank ℝ F + a) ≅
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (zeroSectionProd F Y '' {y})
        (finrank ℝ F + a) :=
    { hom := localHomologyRestriction (ModuleCat.of k k) h₁ (finrank ℝ F + a)
      inv := localHomologyRestriction (ModuleCat.of k k) h₂ (finrank ℝ F + a)
      hom_inv_id := (localHomologyRestriction_comp _ _ _ _).trans
        (localHomologyRestriction_refl _ _ _)
      inv_hom_id := (localHomologyRestriction_comp _ _ _ _).trans
        (localHomologyRestriction_refl _ _ _) }
  have hΦ := ((orientationModuleBasis F).baseChange k).bijective_flip_mk_compr₂
    (g := r.toLinearEquiv.toLinearMap ∘ₗ orientationLineCross k F y a)
    (by rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
        exact r.toLinearEquiv.bijective.comp (bijective_orientationLineCross k F y a))
  rw [ConcreteCategory.isIso_iff_bijective]
  have he : ⇑((orientationLineCrossKPresheafHom k F Y a).app (op {y})).hom =
      (ModuleCat.homLinearEquiv (S := k)).symm ∘ (TensorProduct.mk k _ _).flip.compr₂
        (r.toLinearEquiv.toLinearMap ∘ₗ orientationLineCross k F y a) := by
    funext u
    refine ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_)
    exact orientationLineCrossKPresheafHom_app_singleton_apply k F Y a y u l
  rw [he]
  exact (ModuleCat.homLinearEquiv (S := k)).symm.bijective.comp hΦ

variable {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [T2Space Y] [ChartedSpace E' Y]

/-- **The cross product with the orientation line of `F` along the zero section is an
isomorphism of K-presheaves**, for a Hausdorff space `Y` modelled on a finite-dimensional real
normed space `E'` of dimension `a`: from the orientation K-sheaf `K ↦ Hₐ(Y, Y ∖ K; k)` of `Y` to
`K ↦ Hom_k(k ⊗ o_F, H_(dim F + a)(F × Y, F × Y ∖ z(K); k))`. -/
theorem isIso_orientationLineCrossKPresheafHom :
    IsIso (orientationLineCrossKPresheafHom k F Y (finrank ℝ E')) := by
  have := ChartedSpace.locallyCompactSpace E' Y
  let _ : ChartedSpace (F × E') (F × Y) := prodChartedSpace _ _ _ _
  have hP := isKSheaf_localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (E := F × E')
    (Module.finrank_prod (R := ℝ) (M := F) (M' := E'))
  have : Module.FinitePresentation k (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) :=
    have : Module.Free k (k ⊗[ℤ] orientationModule F) :=
      .of_basis ((orientationModuleBasis F).baseChange k)
    have : Module.Finite k (k ⊗[ℤ] orientationModule F) :=
      .of_basis ((orientationModuleBasis F).baseChange k)
    Module.finitePresentation_of_projective k (k ⊗[ℤ] orientationModule F)
  exact TopCat.KPresheaf.IsKSheaf.isIso_of_forall_isIso_app_singleton
    (isKSheaf_localHomologyKPresheaf (ModuleCat.of k k) Y rfl)
    ((hP.pullback (injective_zeroSectionProd F Y)).comp _) _
    fun y ↦ isIso_orientationLineCrossKPresheafHom_app_singleton k F Y _ y

end SymplecticGeometry
