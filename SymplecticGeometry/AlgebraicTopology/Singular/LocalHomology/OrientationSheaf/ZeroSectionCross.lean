/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Line
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pullback
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.LinearAlgebra.TensorProduct.Invertible
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Compose
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pullback
public import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Closed
import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
import TauCeti.Topology.Sheaves.KSheaf.ToPresheaf

/-!
# The cross product with the orientation line along the zero section

Let `k` be a commutative ring, `F` a finite-dimensional real normed space of dimension `b`, with
integral orientation line `o_F`, and `L = k ⊗ o_F`. Let `Y` be a space and
`z : Y → F × Y`, `y ↦ (0, y)`, the zero section (`TopCat.zeroSectionProd`). For a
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

As an isomorphism of K-sheaves (`SymplecticGeometry.orientationLineCrossKSheafIso`), it gives one
of sheaves of `k`-modules on `Y` (`SymplecticGeometry.orientationLineCrossSheafIso`), between the
twist `Hom_k(L, z^* P)` of the sheaf pullback of the sheaf `P` of the local homology K-sheaf of
`F × Y` (`SymplecticGeometry.prodOrientationKSheaf`) and the sheaf of the orientation K-sheaf of
`Y`. It goes through `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`, which identifies `z^* P`
with the sheaf of the K-sheaf pullback, and `TopCat.KSheaf.sheafComposeIso`, which identifies the
twist of the sheaf of a K-sheaf with the sheaf of the twisted K-sheaf. On stalks at `y`, read as
`Hom_k(L, H_(b+a)(F × Y, F × Y ∖ {(0, y)}; k))` and `Hₐ(Y, Y ∖ {y}; k)`, its map cancels the free
rank-one factor `L` (`Module.Invertible.linearMapEquivOfEquivTensor`) from the pointwise cross
product `SymplecticGeometry.orientationLineCrossEquiv`
(`SymplecticGeometry.orientationLineCrossSheafIso_stalk`).

## Main definitions

* `SymplecticGeometry.orientationLineCrossKPresheafHom`: the cross product with the orientation
  line of `F`, as a morphism of K-presheaves on `Y`.
* `SymplecticGeometry.prodOrientationKSheaf`: the local homology K-sheaf of `F × Y` in degree
  `b + a`.
* `SymplecticGeometry.orientationLineCrossKSheafIso`: the cross product as an isomorphism of
  K-sheaves.
* `SymplecticGeometry.orientationLineCrossSheafIso`: the isomorphism of sheaves
  `Hom_k(L, z^* P) ≅` the sheaf of the orientation K-sheaf of `Y`.

## Main results

* `SymplecticGeometry.orientationLineCrossKPresheafHom_app_apply`: its value on a compact set.
* `SymplecticGeometry.orientationLineCrossKPresheafHom_app_singleton_apply`: at a singleton, it
  is `SymplecticGeometry.orientationLineCross`.
* `SymplecticGeometry.isIso_orientationLineCrossKPresheafHom`: for a Hausdorff space modelled on a
  finite-dimensional real normed space, it is an isomorphism of K-presheaves.
* `SymplecticGeometry.orientationLineCrossSheafIso_stalk_apply` and
  `SymplecticGeometry.orientationLineCrossSheafIso_stalk`: the stalk lemma of the isomorphism of
  sheaves.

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
open TopCat (zeroSectionProd zeroSectionProd_apply injective_zeroSectionProd
  image_zeroSectionProd)

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] (Y : Type w)
  [TopologicalSpace Y]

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
    localHomologyRestriction (ModuleCat.of k k) (image_zeroSectionProd F K).subset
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
      localHomologyRestriction (ModuleCat.of k k) (image_zeroSectionProd F (K : Set Y)).subset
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
    (image_zeroSectionProd F {y}).subset (finrank ℝ F + a)).hom h.symm).trans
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
  -- The component sends `u` to `l ↦ g (l ⊗ u)`, which is bijective in `u` because `L` is
  -- invertible and `g` is an equivalence.
  let g := orientationLineCrossEquiv k F y a ≪≫ₗ r.toLinearEquiv
  have hg (u : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a)
      (l : k ⊗[ℤ] orientationModule F) :
      (Module.Invertible.linearMapEquivOfEquivTensor g.symm).symm u l =
        localHomologyRestriction (ModuleCat.of k k) h₁ (finrank ℝ F + a)
          (orientationLineCross k F y a (l ⊗ₜ u)) := by
    rw [Module.Invertible.linearMapEquivOfEquivTensor_symm_apply, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, coe_orientationLineCrossEquiv, Iso.toLinearEquiv_apply]
  rw [ConcreteCategory.isIso_iff_bijective]
  have he : ⇑((orientationLineCrossKPresheafHom k F Y a).app (op {y})).hom =
      (ModuleCat.homLinearEquiv (S := k)).symm ∘
        (Module.Invertible.linearMapEquivOfEquivTensor g.symm).symm := by
    funext u
    refine ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_)
    exact (orientationLineCrossKPresheafHom_app_singleton_apply k F Y a y u l).trans (hg u l).symm
  rw [he]
  exact (ModuleCat.homLinearEquiv (S := k)).symm.bijective.comp (LinearEquiv.bijective _)

variable {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [T2Space Y] [ChartedSpace E' Y]

variable (E') in
/-- The local homology K-sheaf `K ↦ H_(b+a)(F × Y, F × Y ∖ K; k)` of `F × Y`, with `b = dim F` and
`a = dim E'`, for a Hausdorff space `Y` modelled on `E'`. It is a K-sheaf because `F × Y` is
modelled on `F × E'`, of dimension `b + a` (`TauCeti.isKSheaf_localHomologyKPresheaf`); it is the
orientation K-sheaf of `F × Y`, in the degree `b + a` rather than `dim (F × E')`. -/
@[expose] def prodOrientationKSheaf : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of (F × Y)) :=
  ⟨localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (finrank ℝ F + finrank ℝ E'),
    let _ : ChartedSpace (F × E') (F × Y) := prodChartedSpace _ _ _ _
    isKSheaf_localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (E := F × E')
      (Module.finrank_prod (R := ℝ) (M := F) (M' := E'))⟩

@[simp]
theorem prodOrientationKSheaf_obj :
    (prodOrientationKSheaf k F Y E').obj =
      localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (finrank ℝ F + finrank ℝ E') :=
  (rfl)

/-- **The cross product with the orientation line of `F` along the zero section is an
isomorphism of K-presheaves**, for a Hausdorff space `Y` modelled on a finite-dimensional real
normed space `E'` of dimension `a`: from the orientation K-sheaf `K ↦ Hₐ(Y, Y ∖ K; k)` of `Y` to
`K ↦ Hom_k(k ⊗ o_F, H_(dim F + a)(F × Y, F × Y ∖ z(K); k))`. -/
theorem isIso_orientationLineCrossKPresheafHom :
    IsIso (orientationLineCrossKPresheafHom k F Y (finrank ℝ E')) := by
  have := ChartedSpace.locallyCompactSpace E' Y
  exact TopCat.KPresheaf.IsKSheaf.isIso_of_forall_isIso_app_singleton
    (isKSheaf_localHomologyKPresheaf (ModuleCat.of k k) Y rfl)
    (((prodOrientationKSheaf k F Y E').property.pullback (injective_zeroSectionProd F Y)).comp _)
    _ fun y ↦ isIso_orientationLineCrossKPresheafHom_app_singleton k F Y _ y

variable (E')

/-- `orientationLineCrossKPresheafHom` as an isomorphism of K-sheaves on `Y`: from the
orientation K-sheaf of `Y` to the pullback along the zero section of the local homology K-sheaf
of `F × Y` (`prodOrientationKSheaf`), composed with the internal hom out of `L = k ⊗ o_F`. -/
def orientationLineCrossKSheafIso :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    orientationKSheaf (ModuleCat.of k k) Y E' ≅
      (TopCat.KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
        ((TopCat.KSheaf.pullback (zeroSectionProd F Y) (injective_zeroSectionProd F Y)).obj
          (prodOrientationKSheaf k F Y E')) :=
  ObjectProperty.isoMk _ (eqToIso (orientationKSheaf_obj (ModuleCat.of k k) Y E') ≪≫
    @asIso _ _ _ _ (orientationLineCrossKPresheafHom k F Y (finrank ℝ E'))
      (isIso_orientationLineCrossKPresheafHom k F Y))

theorem orientationLineCrossKSheafIso_hom_hom :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    (orientationLineCrossKSheafIso k F Y E').hom.hom =
      eqToHom (orientationKSheaf_obj (ModuleCat.of k k) Y E') ≫
        orientationLineCrossKPresheafHom k F Y (finrank ℝ E') :=
  (rfl)

/-- **The cross product with the orientation line of `F` along the zero section, as an
isomorphism of sheaves.** Let `Y` be a Hausdorff space modelled on a finite-dimensional real
normed space `E'`, `z : Y → F × Y` the zero section, `L = k ⊗ o_F`, and `P` the sheaf on `F × Y`
of the local homology K-sheaf `K ↦ H_(dim F + dim E')(F × Y, F × Y ∖ K; k)`. Then the sheaf
`Hom_k(L, z^* P)` on `Y` is isomorphic to the sheaf of the orientation K-sheaf of `Y`.

It is the sheaf of the inverse of the cross product `orientationLineCrossKSheafIso`, read through
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso` and `TopCat.KSheaf.sheafComposeIso`
(`orientationLineCrossSheafIso_def`); on stalks it cancels the factor `L` from the pointwise
cross product `orientationLineCrossEquiv`
(`orientationLineCrossSheafIso_stalk`). -/
def orientationLineCrossSheafIso :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (zeroSectionProd F Y)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
            (prodOrientationKSheaf k F Y E'))) ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of Y)).inverse.obj
        (orientationKSheaf (ModuleCat.of k k) Y E') :=
  haveI := ChartedSpace.locallyCompactSpace E' Y
  (sheafCompose _ _).mapIso ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
      (injective_zeroSectionProd F Y)).app (prodOrientationKSheaf k F Y E')) ≪≫
    (TopCat.KSheaf.sheafComposeIso _).app _ ≪≫
    (TopCat.sheafEquivKSheaf _ _).inverse.mapIso (orientationLineCrossKSheafIso k F Y E').symm

theorem orientationLineCrossSheafIso_def :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    orientationLineCrossSheafIso k F Y E' =
      (sheafCompose _ _).mapIso ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
          (injective_zeroSectionProd F Y)).app (prodOrientationKSheaf k F Y E')) ≪≫
        (TopCat.KSheaf.sheafComposeIso _).app _ ≪≫
        (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
          (orientationLineCrossKSheafIso k F Y E').symm :=
  (rfl)


/-- The stalk map of `orientationLineCrossSheafIso` at `y`, read through `stalkIso` of the
orientation K-sheaf of `Y` and the component of `orientationLineCrossKSheafIso` on `{y}`, is the
identification of the stalk of the twist through `TopCat.Presheaf.stalkCompIso`,
`TopCat.Sheaf.stalkPullbackIso` and `stalkIso`, up to the restriction along `z({y}) = {z y}`. -/
private theorem stalkFunctor_map_orientationLineCrossSheafIso_hom_comp_stalkIso_hom (y : Y) :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    (TopCat.Presheaf.stalkFunctor _ y).map (orientationLineCrossSheafIso k F Y E').hom.hom ≫
      (TopCat.KSheaf.stalkIso (orientationKSheaf (ModuleCat.of k k) Y E') y).hom ≫
      (orientationLineCrossKSheafIso k F Y E').hom.hom.app (op {y}) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        ((prodOrientationKSheaf k F Y E').obj.map
          (eqToHom (congrArg op (Compacts.map_singleton (zeroSectionProd F Y).hom.continuous y)))) =
    (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) y
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (zeroSectionProd F Y)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
            (prodOrientationKSheaf k F Y E'))).obj).hom ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        ((TopCat.Sheaf.stalkPullbackIso (zeroSectionProd F Y) _ y).hom ≫
          (TopCat.KSheaf.stalkIso (prodOrientationKSheaf k F Y E')
            (zeroSectionProd F Y y)).hom) := by
  have := ChartedSpace.locallyCompactSpace E' Y
  rw [orientationLineCrossSheafIso_def]
  -- The stalk map of each of the three isomorphisms is computed in turn, from the last.
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    Category.assoc, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom]
  rw [TopCat.sheafEquivKSheaf_inverse_map_hom]
  -- `erw`: the stalks are those of the presheaves of the sheaves, while the lemma is stated for
  -- the presheaves `TopCat.KPresheaf.toPresheaf` of the K-sheaves, which agree only by unfolding
  erw [TopCat.KSheaf.stalkIso_hom_naturality_assoc]
  have h : (orientationLineCrossKSheafIso k F Y E').inv.hom.app (op {y}) ≫
      (orientationLineCrossKSheafIso k F Y E').hom.hom.app (op {y}) = 𝟙 _ :=
    congrArg (fun φ ↦ φ.hom.app (op {y})) (orientationLineCrossKSheafIso k F Y E').inv_hom_id
  -- `erw`: in the goal, the source of the component of the inverse is the value on `{y}` of the
  -- K-presheaf under `ObjectProperty.ι`, which is that of `h` only by unfolding
  erw [reassoc_of% h]
  -- What is left cannot be reassociated by `rw` or `simp`, nor rewritten with the `@[reassoc]`
  -- forms of the lemmas below: the middle objects of these composites are the stalks of the
  -- presheaves of sheaves on one side and of `TopCat.KPresheaf.toPresheaf` of the K-sheaves on the
  -- other, equal only by unfolding. So the steps are composed as terms, which unify up to it.
  -- First the stalk map of `sheafComposeIso`, then the naturality of `stalkCompIso`.
  refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans
    ((eq_whisker (TopCat.KSheaf.stalkFunctor_map_sheafComposeIso_hom_app_comp_stalkIso
      (X := TopCat.of Y) _ _ y) _).trans (Category.assoc _ _ _)))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (eq_whisker
    (TopCat.Presheaf.stalkCompIso_hom_naturality (X := TopCat.of Y) _ y _) _)).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ ?_))
  -- Under `ihom L`, the stalk map of `sheafEquivKSheafInversePullbackIso`.
  open TopCat.Sheaf in
  exact (whisker_eq _ (CategoryTheory.Functor.map_comp _ _ _).symm).trans
    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg (CategoryTheory.Functor.map _)
      (stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_stalkIso_hom_comp_map
        (injective_zeroSectionProd F Y) _ y)))

/-- `stalkFunctor_map_orientationLineCrossSheafIso_hom_comp_stalkIso_hom`, with the stalk of the
orientation K-sheaf of `Y` read through `orientationKSheafStalkIso` and the component of
`orientationLineCrossKPresheafHom` on `{y}`. -/
private theorem stalkFunctor_map_orientationLineCrossSheafIso_hom_comp_orientationKSheafStalkIso
    (y : Y) :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    (TopCat.Presheaf.stalkFunctor _ y).map (orientationLineCrossSheafIso k F Y E').hom.hom ≫
      (orientationKSheafStalkIso k Y y).hom ≫
      (orientationLineCrossKPresheafHom k F Y (finrank ℝ E')).app (op {y}) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        ((prodOrientationKSheaf k F Y E').obj.map
          (eqToHom (congrArg op (Compacts.map_singleton (zeroSectionProd F Y).hom.continuous y)))) =
    (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) y
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (zeroSectionProd F Y)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
            (prodOrientationKSheaf k F Y E'))).obj).hom ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        ((TopCat.Sheaf.stalkPullbackIso (zeroSectionProd F Y) _ y).hom ≫
          (TopCat.KSheaf.stalkIso (prodOrientationKSheaf k F Y E')
            (zeroSectionProd F Y y)).hom) := by
  have := ChartedSpace.locallyCompactSpace E' Y
  refine Eq.trans ?_
    (stalkFunctor_map_orientationLineCrossSheafIso_hom_comp_stalkIso_hom k F Y E' y)
  rw [orientationKSheafStalkIso_def, Iso.trans_hom, eqToIso.hom,
    orientationLineCrossKSheafIso_hom_hom,
    NatTrans.comp_app, eqToHom_app]
  -- the composites differ only in their bracketing, which `simp only [Category.assoc]` cannot
  -- change here, since the middle objects of the two sides agree only by unfolding
  exact whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _).symm))

/-- **The stalks of `orientationLineCrossSheafIso`, elementwise.** At a point `y`, read the stalk
of the twist `Hom_k(L, z^* P)` as `Hom_k(L, (z^* P)_y)` (`TopCat.Presheaf.stalkCompIso`), the stalk
of `z^* P` as that of `P` at `z y = (0, y)` (`TopCat.Sheaf.stalkPullbackIso`), and the stalks of
the sheaves of K-sheaves as their values on points (`TopCat.KSheaf.stalkIso`,
`orientationKSheafStalkIso`). If `orientationLineCrossSheafIso` sends a germ `t` to the class `u`
of `Hₐ(Y, Y ∖ {y}; k)`, then `t` sends `l ∈ L` to the cross product `orientationLineCross` of `l`
and `u`. -/
theorem orientationLineCrossSheafIso_stalk_apply (y : Y)
    (t : haveI := ChartedSpace.locallyCompactSpace E' Y
      ↑((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of Y) y).obj
        ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (zeroSectionProd F Y)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
              (prodOrientationKSheaf k F Y E')))).obj))
    (l : k ⊗[ℤ] orientationModule F) :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    (TopCat.KSheaf.stalkIso (prodOrientationKSheaf k F Y E') (zeroSectionProd F Y y)).hom
      ((TopCat.Sheaf.stalkPullbackIso (zeroSectionProd F Y)
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
            (prodOrientationKSheaf k F Y E')) y).hom
        (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) y
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (zeroSectionProd F Y)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
              (prodOrientationKSheaf k F Y E'))).obj).hom t).hom l)) =
      orientationLineCross k F y (finrank ℝ E') (l ⊗ₜ
        (orientationKSheafStalkIso k Y y).hom
          ((TopCat.Presheaf.stalkFunctor _ y).map (orientationLineCrossSheafIso k F Y E').hom.hom
            t)) := by
  have := ChartedSpace.locallyCompactSpace E' Y
  have h := ConcreteCategory.congr_hom
    (stalkFunctor_map_orientationLineCrossSheafIso_hom_comp_orientationKSheafStalkIso k F Y E' y) t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  -- `erw`: the target of `orientationKSheafStalkIso` is `localHomology _ {y} _`, and the source of
  -- the component of `orientationLineCrossKPresheafHom` is the value of `localHomologyKPresheaf` on
  -- `{y}`; they agree only by unfolding, and so do the next targets and sources
  erw [ConcreteCategory.comp_apply (orientationKSheafStalkIso k Y y).hom,
    ConcreteCategory.comp_apply
      ((orientationLineCrossKPresheafHom k F Y (finrank ℝ E')).app (op {y}))]
    at h
  have h' := congrArg (fun φ ↦ ModuleCat.Hom.hom φ l) h
  dsimp only at h'
  -- `erw`: the source of the map of `prodOrientationKSheaf` along `z({y}) = {z y}` is the value
  -- on `{y}` of the pulled back K-presheaf, which is its value on `z({y})` only by unfolding
  erw [ModuleCat.ihom_map_apply ((prodOrientationKSheaf k F Y E').obj.map
      (eqToHom (congrArg op (Compacts.map_singleton (zeroSectionProd F Y).hom.continuous y)))),
    ModuleCat.ihom_map_apply ((TopCat.Sheaf.stalkPullbackIso (zeroSectionProd F Y)
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
            (prodOrientationKSheaf k F Y E')) y).hom ≫
        (TopCat.KSheaf.stalkIso (prodOrientationKSheaf k F Y E')
          (zeroSectionProd F Y y)).hom)] at h'
  refine Eq.trans ?_ (h'.symm.trans ?_)
  · -- The composite on the right of `h'`, applied to `l`, is two applications in turn.
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.comp_apply _ _ _).symm
  -- `erw`: as above, the middle object of the composite is the value on `{y}` of the pulled back
  -- K-presheaf, which is the target of `orientationLineCrossKPresheafHom` only by unfolding
  erw [ModuleCat.hom_comp, LinearMap.comp_apply]
  have hP : (prodOrientationKSheaf k F Y E').obj.map
      (eqToHom (congrArg op (Compacts.map_singleton (zeroSectionProd F Y).hom.continuous y))) =
      localHomologyRestriction (ModuleCat.of k k)
        (S := {zeroSectionProd F Y y}) (T := zeroSectionProd F Y '' {y})
        (by rw [image_singleton]) (finrank ℝ F + finrank ℝ E') :=
    localHomologyKPresheaf_map _ _ _ _
  rw [hP]
  generalize (orientationKSheafStalkIso k Y y).hom
    ((TopCat.Presheaf.stalkFunctor _ y).map (orientationLineCrossSheafIso k F Y E').hom.hom t) = u
  refine (congrArg (ModuleCat.Hom.hom _)
    (orientationLineCrossKPresheafHom_app_singleton_apply k F Y _ y u l)).trans ?_
  exact (localHomologyRestriction_comp_apply _ _ _ _ _).trans
    (ConcreteCategory.congr_hom (localHomologyRestriction_refl _ _ _) _)

/-- **The stalks of `orientationLineCrossSheafIso`.** At a point `y`, read the stalk of the twist
`Hom_k(L, z^* P)` as `Hom_k(L, H_(b+a)(F × Y, F × Y ∖ {(0, y)}; k))` through
`TopCat.Presheaf.stalkCompIso`, `TopCat.Sheaf.stalkPullbackIso` and `TopCat.KSheaf.stalkIso`, and
the
stalk of the sheaf of the orientation K-sheaf of `Y` as `Hₐ(Y, Y ∖ {y}; k)` through
`orientationKSheafStalkIso`. Then the stalk map of `orientationLineCrossSheafIso` is the
cancellation of the free rank-one factor `L` (`Module.Invertible.linearMapEquivOfEquivTensor`)
from the pointwise cross product `orientationLineCrossEquiv`
`L ⊗ Hₐ(Y, Y ∖ {y}; k) ≃ H_(b+a)(F × Y, F × Y ∖ {(0, y)}; k)`. -/
theorem orientationLineCrossSheafIso_stalk (y : Y)
    (t : haveI := ChartedSpace.locallyCompactSpace E' Y
      ↑((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of Y) y).obj
        ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (zeroSectionProd F Y)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
              (prodOrientationKSheaf k F Y E')))).obj)) :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    (orientationKSheafStalkIso k Y y).hom
        ((TopCat.Presheaf.stalkFunctor _ y).map (orientationLineCrossSheafIso k F Y E').hom.hom t) =
      Module.Invertible.linearMapEquivOfEquivTensor
        (orientationLineCrossEquiv k F y (finrank ℝ E')).symm
        (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) y
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (zeroSectionProd F Y)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
              (prodOrientationKSheaf k F Y E'))).obj).hom t ≫
          (TopCat.Sheaf.stalkPullbackIso (zeroSectionProd F Y)
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
              (prodOrientationKSheaf k F Y E')) y).hom ≫
          (TopCat.KSheaf.stalkIso (prodOrientationKSheaf k F Y E')
            (zeroSectionProd F Y y)).hom).hom) := by
  refine (LinearEquiv.symm_apply_eq _).1 (LinearMap.ext fun l ↦ ?_)
  rw [Module.Invertible.linearMapEquivOfEquivTensor_symm_apply, LinearEquiv.symm_symm,
    coe_orientationLineCrossEquiv]
  exact (orientationLineCrossSheafIso_stalk_apply k F Y E' y t l).symm

end SymplecticGeometry
