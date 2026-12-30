/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Line
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CycleCross
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pullback
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.LinearAlgebra.TensorProduct.Invertible
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Compose
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pullback
public import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.AlgebraicTopology.Singular.FlatCoefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.KSheaf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.LinearEquiv
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Restriction
import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
import SymplecticGeometry.Topology.Sets.Compacts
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

The same cross product makes sense along any monotone map `Z` from the compact subsets of a space
`W` to the subsets of `Y`, such as the support maps of relative cones: on a compact set `K ⊆ W`
it is the cross product along `{0}` and `Z K`, with values in the local homology of `F × Y` at
`{0} × Z K`, and no restriction step (`SymplecticGeometry.orientationLineCrossKPresheafHomOf`).
For `Z = Compacts.coeOrderHom` it is `SymplecticGeometry.orientationLineCrossKPresheafHom`, once
the pullback along `z` is read as local homology along `K ↦ {0} × K`
(`SymplecticGeometry.pullback_obj_localHomologyKPresheaf_zeroSectionProd`,
`SymplecticGeometry.orientationLineCrossKPresheafHom_comp_eqToHom`). Where `Z K` is closed, its
component at `K` is an isomorphism
(`SymplecticGeometry.isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed`): the uncurried
cross product along `{0}` and a closed set is bijective
(`SymplecticGeometry.bijective_localHomologyLinearCrossProd`), and `L` is invertible, so its
curried form is an isomorphism (`ModuleCat.isIso_curry_of_bijective`). No
structure of a manifold on `Y` is needed. So the morphism is an isomorphism of functors when every
`Z K` is closed (`SymplecticGeometry.isIso_orientationLineCrossKPresheafHomOf`), and its component
is an isomorphism where `Z K` is a point of a `T₁` space
(`SymplecticGeometry.isIso_orientationLineCrossKPresheafHomOf_app_of_eq_singleton`); the case of
a singleton `{y} ⊆ Y` and `Z = Compacts.coeOrderHom` gives the same for
`SymplecticGeometry.orientationLineCrossKPresheafHom`
(`SymplecticGeometry.isIso_orientationLineCrossKPresheafHom_app_singleton`). In a Hausdorff space
every compact set is closed, so there `SymplecticGeometry.orientationLineCrossKPresheafHom` is an
isomorphism of K-presheaves in every degree
(`SymplecticGeometry.isIso_orientationLineCrossKPresheafHom`).

With flat coefficients, the inverse of this isomorphism gives
`SymplecticGeometry.orientationLineCrossTensorIso`: for a monotone map `Z` with closed values, a
flat `k`-module `M`, a `k`-module `N` and a natural isomorphism `e : H ⊗ M ≅ Hom(L, H) ⊗ N` of
functors of a `k`-module `H`, an isomorphism of K-presheaves on `W`
`H_(b+a)(F × Y, F × Y ∖ {0} × Z K; M) ≅ Hₐ(Y, Y ∖ Z K; k) ⊗ N`. It is the inverse of the change
of coefficients `SymplecticGeometry.localHomologyTensorNatIso`, then `e`, then the inverse of
`SymplecticGeometry.orientationLineCrossKPresheafHomOf` tensored with `N`
(`SymplecticGeometry.orientationLineCrossTensorIso_hom_app_comp`). It is natural for the map
`A × g` of `F × Y`, with `A` a continuous linear automorphism of `F` and `g` a map of `Y`, and for
maps of the coefficients, as soon as `e` intertwines the maps of the coefficients, with the
automorphism of `L` induced by `A` acting on `Hom(L, H)`
(`SymplecticGeometry.orientationLineCrossTensorIso_hom_app_naturality`); this rests on the
naturality of the cross product under `A × g`, written as an equality of morphisms
(`SymplecticGeometry.localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app`).

For a Hausdorff space `Y` modelled on a real normed space `E'` of dimension `a`, both K-presheaves
are K-sheaves: the source is the orientation K-sheaf of `Y` (`TauCeti.orientationKSheaf`), and the
target is a K-sheaf because the local homology K-presheaf of the manifold `F × Y` is one in its
dimension, the pullback along the injective map `z` keeps K-sheaves
(`TopCat.KPresheaf.IsKSheaf.pullback`), and `ihom L` preserves limits and, `L` being finitely
presented, filtered colimits (`ModuleCat.preservesFilteredColimits_ihom`).

Over a locally compact Hausdorff space `Y`, the isomorphism of K-presheaves is one of K-sheaves
as soon as both sides are given as K-sheaves: for any K-sheaf on `Y` whose K-presheaf is the local
homology K-presheaf in degree `a`, and any K-sheaf on `F × Y` whose K-presheaf is the local
homology K-presheaf in degree `b + a`, the cross product is an isomorphism from the first to the
pullback of the second, composed with `ihom L`
(`SymplecticGeometry.orientationLineCrossKSheafIsoOf`).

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
* `SymplecticGeometry.orientationLineCrossKPresheafHomOf`: the cross product with the orientation
  line of `F` along a monotone support map `Z`, as a morphism of K-presheaves on the source of
  `Z`.
* `SymplecticGeometry.orientationLineCrossTensorIso`: local homology of `F × Y` along
  `{0} × Z K` with flat coefficients, through the orientation line of `F`, as local homology of
  `Y` along `Z K` tensored with a module.
* `SymplecticGeometry.orientationLineCrossKSheafIsoOf`: the cross product as an isomorphism
  from any K-sheaf on `Y` given by local homology to the twisted pullback of any K-sheaf on
  `F × Y` given by local homology.
* `SymplecticGeometry.prodOrientationKSheaf`: the local homology K-sheaf of `F × Y` in degree
  `b + a`.
* `SymplecticGeometry.orientationLineCrossKSheafIso`: the cross product as an isomorphism of
  K-sheaves.
* `SymplecticGeometry.orientationLineCrossSheafIso`: the isomorphism of sheaves
  `Hom_k(L, z^* P) ≅` the sheaf of the orientation K-sheaf of `Y`.

## Main results

* `SymplecticGeometry.orientationLineCrossKPresheafHom_app`: its components, as a composite of
  morphisms.
* `SymplecticGeometry.orientationLineCrossKPresheafHom_app_apply`: its value on a compact set.
* `SymplecticGeometry.orientationLineCrossKPresheafHomOf_app`: the components of the cross
  product along a support map, as a composite of morphisms.
* `SymplecticGeometry.orientationLineCrossKPresheafHomOf_app_apply`: the value of the cross
  product along a support map on a compact set.
* `eqToHom_localHomologyMap_prodMap_orientationLineCrossKPresheafHomOf_app_apply`:
  the cross product along support maps is natural for `L × g`, with `L` a linear equivalence.
* `SymplecticGeometry.localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app`: the same for
  a linear automorphism `L`, as an equality of morphisms.
* `SymplecticGeometry.orientationLineCrossKPresheafHom_comp_eqToHom`: along
  `Compacts.coeOrderHom`, it is `SymplecticGeometry.orientationLineCrossKPresheafHom`.
* `SymplecticGeometry.orientationLineCrossKPresheafHom_app_singleton_apply`: at a singleton, it
  is `SymplecticGeometry.orientationLineCross`.
* `SymplecticGeometry.isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed`: the cross
  product along a support map is an isomorphism at a compact set whose support is closed.
* `SymplecticGeometry.isIso_orientationLineCrossKPresheafHomOf`: the cross product along a support
  map with closed values is an isomorphism of functors.
* `SymplecticGeometry.isIso_orientationLineCrossKPresheafHomOf_app_of_eq_singleton`: the cross
  product along a support map is an isomorphism at a compact set whose support is a point of a
  `T₁` space.
* `SymplecticGeometry.orientationLineCrossTensorIso_hom_app_comp`: that isomorphism followed by
  the cross product is the change of coefficients followed by `e`.
* `SymplecticGeometry.orientationLineCrossTensorIso_hom_app_naturality`: that isomorphism is
  natural for `L × g` and maps of the coefficients.
* `SymplecticGeometry.isIso_orientationLineCrossKPresheafHom`: for a Hausdorff space, it is an
  isomorphism of K-presheaves in every degree.
* `SymplecticGeometry.orientationLineCrossSheafIso_stalk_apply` and
  `SymplecticGeometry.orientationLineCrossSheafIso_stalk`: the stalk lemma of the isomorphism of
  sheaves.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.A (homology with flat
  coefficients) and Section 3.B (the relative cross product).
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

/-- The cross product with the orientation line of `F` along a set `S ⊆ Y`, before currying:
`(k ⊗ o_F) ⊗ Hₐ(Y, Y ∖ S; k) → H_(b+a)(F × Y, F × Y ∖ {0} × S; k)`, the cross product along `{0}`
and `S` of the class of `H_b(F, F ∖ {0}; k)` that corresponds to the first factor with the
second. -/
private def orientationLineCrossProdApp (S : Set Y) :
    ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⊗
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) S a ⟶
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({(0 : F)} ×ˢ S)
        (finrank ℝ F + a) :=
  (baseChangeOrientationModuleLocalHomologyHom k F ▷ _) ≫
    localHomologyLinearCrossProd k {(0 : F)} S (finrank ℝ F) a

@[reassoc]
private theorem orientationLineCrossProdApp_naturality {S S' : Set Y} (h : S' ⊆ S) :
    _ ◁ localHomologyRestriction (ModuleCat.of k k) h a ≫
        orientationLineCrossProdApp k F Y a S' =
      orientationLineCrossProdApp k F Y a S ≫
        localHomologyRestriction (ModuleCat.of k k) (prod_mono subset_rfl h) (finrank ℝ F + a) := by
  rw [orientationLineCrossProdApp, orientationLineCrossProdApp, whisker_exchange_assoc,
    ← id_tensorHom, ← localHomologyRestriction_refl (ModuleCat.of k k) {(0 : F)} (finrank ℝ F),
    ← localHomologyLinearCrossProd_comp_localHomologyRestriction, Category.assoc]

/-- The cross product with the orientation line of `F` on a set `K ⊆ Y`, before currying:
`(k ⊗ o_F) ⊗ Hₐ(Y, Y ∖ K; k) → H_(b+a)(F × Y, F × Y ∖ z(K); k)`, the cross product along `{0}`
and `K` (`orientationLineCrossProdApp`), restricted to `z(K) = {0} × K`. -/
private def orientationLineCrossKPresheafHomApp (K : Set Y) :
    ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⊗
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) K a ⟶
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (zeroSectionProd F Y '' K)
        (finrank ℝ F + a) :=
  orientationLineCrossProdApp k F Y a K ≫
    localHomologyRestriction (ModuleCat.of k k) (image_zeroSectionProd F K).subset
      (finrank ℝ F + a)

private theorem orientationLineCrossKPresheafHomApp_naturality {K K' : Set Y} (h : K' ⊆ K) :
    _ ◁ localHomologyRestriction (ModuleCat.of k k) h a ≫
        orientationLineCrossKPresheafHomApp k F Y a K' =
      orientationLineCrossKPresheafHomApp k F Y a K ≫
        localHomologyRestriction (ModuleCat.of k k) (image_mono h) (finrank ℝ F + a) := by
  rw [orientationLineCrossKPresheafHomApp, orientationLineCrossKPresheafHomApp,
    orientationLineCrossProdApp_naturality_assoc]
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

/-- **The components of `orientationLineCrossKPresheafHom`**: at a compact set `K`, the curry of
the map `L ⊗ Hₐ(Y, Y ∖ K; k) → H_(b+a)(F × Y, F × Y ∖ z(K); k)` that identifies `L = k ⊗ o_F`
with `H_b(F, F ∖ {0}; k)` (Tau Ceti's `TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`),
takes the cross product along `{0}` and `K`, and restricts from `{0} × K` to `z(K)`. -/
theorem orientationLineCrossKPresheafHom_app (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    (orientationLineCrossKPresheafHom k F Y a).app K =
      curry ((ModuleCat.ofHom (baseChangeOrientationModuleLocalHomologyEquiv k F).toLinearMap ▷
          localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (K.unop : Set Y) a) ≫
        localHomologyLinearCrossProd k {(0 : F)} (K.unop : Set Y) (finrank ℝ F) a ≫
        localHomologyRestriction (ModuleCat.of k k)
          (image_zeroSectionProd F (K.unop : Set Y)).subset (finrank ℝ F + a)) :=
  (rfl)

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

section SupportMap

variable {W : TopCat.{w}} (Z : Compacts W →o Set Y)

/-- `orientationLineCrossProdApp` on the set `Z K`, typed by the values of the two functors, which
are by definition local homology groups (`TauCeti.localHomologyFunctor_obj`). -/
private def orientationLineCrossKPresheafHomOfApp (K : (Compacts W)ᵒᵖ) :
    ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⊗
        (Z.monotone.functor.op ⋙ localHomologyFunctor (ModuleCat.of k k) Y a).obj K ⟶
      ((prodSupportOf {(0 : F)} Z).monotone.functor.op ⋙
        localHomologyFunctor (ModuleCat.of k k) (F × Y) (finrank ℝ F + a)).obj K :=
  orientationLineCrossProdApp k F Y a (Z K.unop)

private theorem orientationLineCrossKPresheafHomOfApp_naturality {K K' : (Compacts W)ᵒᵖ}
    (f : K ⟶ K') :
    _ ◁ (Z.monotone.functor.op ⋙ localHomologyFunctor (ModuleCat.of k k) Y a).map f ≫
        orientationLineCrossKPresheafHomOfApp k F Y a Z K' =
      orientationLineCrossKPresheafHomOfApp k F Y a Z K ≫
        ((prodSupportOf {(0 : F)} Z).monotone.functor.op ⋙
          localHomologyFunctor (ModuleCat.of k k) (F × Y) (finrank ℝ F + a)).map f := by
  rw [Functor.comp_map, Functor.comp_map, localHomologyFunctor_map, localHomologyFunctor_map]
  -- The maps of both functors are restrictions of local homology.
  exact orientationLineCrossProdApp_naturality k F Y a (Z.monotone (leOfHom f.unop))

/-- **The cross product with the orientation line of `F` along a support map.** For a monotone map
`Z` from the compact subsets of a space `W` to the subsets of `Y`, the morphism of K-presheaves of
`k`-modules on `W` that sends, on a compact set `K`, a class `u ∈ Hₐ(Y, Y ∖ Z K; k)` to the linear
map `L → H_(b+a)(F × Y, F × Y ∖ {0} × Z K; k)`, `L = k ⊗ o_F`, taking `l` to the cross product of
`l` with `u` (`SymplecticGeometry.orientationLineCrossKPresheafHomOf_app_apply`). For
`Z = Compacts.coeOrderHom` it is `SymplecticGeometry.orientationLineCrossKPresheafHom`, up to the
equality `{0} × K = z(K)`
(`SymplecticGeometry.orientationLineCrossKPresheafHom_comp_eqToHom`). -/
def orientationLineCrossKPresheafHomOf :
    Z.monotone.functor.op ⋙ localHomologyFunctor (ModuleCat.of k k) Y a ⟶
      ((prodSupportOf {(0 : F)} Z).monotone.functor.op ⋙
          localHomologyFunctor (ModuleCat.of k k) (F × Y) (finrank ℝ F + a)) ⋙
        ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) where
  app K := curry (orientationLineCrossKPresheafHomOfApp k F Y a Z K)
  naturality K K' h := by
    rw [Functor.comp_map _ (ihom _), ← curry_natural_left, ← curry_natural_right]
    exact congrArg curry (orientationLineCrossKPresheafHomOfApp_naturality k F Y a Z h)

/-- **The components of `orientationLineCrossKPresheafHomOf`**: at a compact set `K`, the curry of
the map `L ⊗ Hₐ(Y, Y ∖ Z K; k) → H_(b+a)(F × Y, F × Y ∖ {0} × Z K; k)` that identifies
`L = k ⊗ o_F` with `H_b(F, F ∖ {0}; k)` (Tau Ceti's
`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`) and takes the cross product along `{0}`
and `Z K`. -/
theorem orientationLineCrossKPresheafHomOf_app (K : (Compacts W)ᵒᵖ) :
    (orientationLineCrossKPresheafHomOf k F Y a Z).app K =
      curry ((ModuleCat.ofHom (baseChangeOrientationModuleLocalHomologyEquiv k F).toLinearMap ▷
          localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (Z K.unop) a) ≫
        localHomologyLinearCrossProd k {(0 : F)} (Z K.unop) (finrank ℝ F) a) :=
  (rfl)

/-- **The value of `orientationLineCrossKPresheafHomOf` on a compact set `K`**: it sends a class
`u ∈ Hₐ(Y, Y ∖ Z K; k)` to the map taking `l ∈ k ⊗ o_F` to the cross product along `{0}` and
`Z K` of the class of `H_b(F, F ∖ {0}; k)` that corresponds to `l` with `u`. -/
theorem orientationLineCrossKPresheafHomOf_app_apply (K : Compacts W)
    (u : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (Z K) a)
    (l : k ⊗[ℤ] orientationModule F) :
    (((orientationLineCrossKPresheafHomOf k F Y a Z).app (op K)).hom u).hom l =
      localHomologyLinearCrossProd k {(0 : F)} (Z K) (finrank ℝ F) a
        (baseChangeOrientationModuleLocalHomologyEquiv k F l ⊗ₜ u) :=
  (rfl)

/-- **Naturality of `orientationLineCrossKPresheafHomOf` under `L × g`.** Let `L : F ≃L[ℝ] F'` be
a continuous linear equivalence, `g : Y → Y'` a continuous map, and `Z`, `Z'` monotone support
maps on the compact sets of `W` with `g⁻¹ (Z' K) ⊆ Z K` for every `K`. At a compact set `K`, the
map of local homology of `L × g`, read in degree `dim F' + a`, sends the cross product of
`l ∈ k ⊗ o_F` with `u ∈ Hₐ(Y, Y ∖ Z K; k)` along `Z` to the cross product of `M l` with `g_* u`
along `Z'`, where `M : k ⊗ o_F ≃ k ⊗ o_F'` is the base change of the identification of the
orientation lines along `L`. -/
theorem eqToHom_localHomologyMap_prodMap_orientationLineCrossKPresheafHomOf_app_apply
    {F' Y' : Type w} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [TopologicalSpace Y'] (Z' : Compacts W →o Set Y') (L : F ≃L[ℝ] F') (g : C(Y, Y'))
    (hZ : ∀ K, g ⁻¹' Z' K ⊆ Z K) (K : Compacts W)
    (u : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (Z K) a)
    (l : k ⊗[ℤ] orientationModule F) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({(0 : F')} ×ˢ Z' K)) (congrArg (· + a) L.toLinearEquiv.finrank_eq))).hom
      ((localHomologyMap (ModuleCat.of k k) ((ContinuousMap.ofClass (L : F →L[ℝ] F')).prodMap g)
          (Set.preimage_prodMap_prod_subset
            (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) (hZ K))
          (finrank ℝ F + a)).hom
        ((((orientationLineCrossKPresheafHomOf k F Y a Z).app (op K)).hom u).hom l)) =
      (((orientationLineCrossKPresheafHomOf k F' Y' a Z').app (op K)).hom
          ((localHomologyMap (ModuleCat.of k k) g (hZ K) a).hom u)).hom
        (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _ l) := by
  rw [orientationLineCrossKPresheafHomOf_app_apply, orientationLineCrossKPresheafHomOf_app_apply]
  exact eqToHom_localHomologyMap_prodMap_localHomologyLinearCrossProd_orientationLine k L g
    (hZ K) a l u

/-- **Naturality of `orientationLineCrossKPresheafHomOf` under `L × g`, as morphisms.** Let
`L : F ≃L[ℝ] F` be a continuous linear automorphism, `λ` the base change to `k ⊗ o_F` of the
automorphism of `o_F` that `L` induces, and `g : Y → Y'` a continuous map with
`g⁻¹ (Z' K) ⊆ Z K` for every `K`. At a compact set `K`, the push-forward `g_*` followed by the
cross product along `Z'` is the cross product along `Z`, followed by postcomposition with the map
of local homology of `L × g` and by precomposition with `λ⁻¹`. -/
theorem localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app {Y' : Type w}
    [TopologicalSpace Y'] (Z' : Compacts W →o Set Y') (L : F ≃L[ℝ] F) (g : C(Y, Y'))
    (hZ : ∀ K, g ⁻¹' Z' K ⊆ Z K) (K : Compacts W) :
    localHomologyMap (ModuleCat.of k k) g (hZ K) a ≫
        (orientationLineCrossKPresheafHomOf k F Y' a Z').app (op K) =
      (orientationLineCrossKPresheafHomOf k F Y a Z).app (op K) ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          (localHomologyMap (ModuleCat.of k k) ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g)
            (Set.preimage_prodMap_prod_subset
              (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) (hZ K))
            (finrank ℝ F + a)) ≫
        (pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap)).app _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun u ↦ ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_))
  have h := eqToHom_localHomologyMap_prodMap_orientationLineCrossKPresheafHomOf_app_apply k F Y a
    Z Z' L g hZ K u ((L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm l)
  rw [eqToHom_refl, LinearEquiv.apply_symm_apply] at h
  exact h.symm

end SupportMap

/-- The pullback along the zero section `z : y ↦ (0, y)` of the local homology K-presheaf of
`F × Y` in degree `n` is the local homology of `F × Y` along the support map `K ↦ {0} × K` on
`Y`. -/
theorem pullback_obj_localHomologyKPresheaf_zeroSectionProd {A : Type*} [Category* A]
    [HasCoproducts.{w} A] [Abelian A] (R : A) (F : Type w) [Zero F] [TopologicalSpace F]
    (n : ℕ) :
    (TopCat.KPresheaf.pullback (zeroSectionProd F Y)).obj (localHomologyKPresheaf R (F × Y) n) =
      (prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of Y))).monotone.functor.op ⋙
        localHomologyFunctor R (F × Y) n := by
  rw [pullback_obj_localHomologyKPresheaf, coeOrderHom_comp_map_zeroSectionProd]

/-- **`orientationLineCrossKPresheafHom` is `orientationLineCrossKPresheafHomOf` along
`Compacts.coeOrderHom`**, once its target, the pullback along the zero section `z`, is read as the
local homology along the support map `K ↦ {0} × K`, which is `K ↦ z(K)`
(`pullback_obj_localHomologyKPresheaf_zeroSectionProd`). -/
theorem orientationLineCrossKPresheafHom_comp_eqToHom :
    orientationLineCrossKPresheafHom k F Y a ≫
        eqToHom (congrArg (· ⋙ ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          (pullback_obj_localHomologyKPresheaf_zeroSectionProd Y (ModuleCat.of k k) F
            (finrank ℝ F + a))) =
      orientationLineCrossKPresheafHomOf k F Y a (Compacts.coeOrderHom (TopCat.of Y)) := by
  ext ⟨K⟩ : 2
  rw [NatTrans.comp_app, eqToHom_app]
  -- The identification of the targets along `z(K) = {0} × K` is the restriction between them.
  have e : ∀ p : ((TopCat.KPresheaf.pullback (zeroSectionProd F Y)).obj
        (localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (finrank ℝ F + a)) ⋙
          ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).obj (op K) =
        (((prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of Y))).monotone.functor.op ⋙
          localHomologyFunctor (ModuleCat.of k k) (F × Y) (finrank ℝ F + a)) ⋙
            ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).obj (op K),
      eqToHom p = (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        (localHomologyRestriction (ModuleCat.of k k)
          (image_zeroSectionProd F (K : Set Y)).symm.subset (finrank ℝ F + a)) := fun _ ↦ by
    rw [localHomologyRestriction_eq_eqToHom _ (image_zeroSectionProd F (K : Set Y)).symm,
      eqToHom_map]
    -- Two `eqToHom`s between the same objects, written once as values of the functors and once
    -- as internal homs into local homology groups.
    rfl
  rw [e, orientationLineCrossKPresheafHom_app, orientationLineCrossKPresheafHomOf_app]
  -- A term: `rw [← curry_natural_right]` does not match, since the objects of the two sides are
  -- written as values of the functors and agree with local homology groups only by unfolding.
  exact (curry_natural_right _ _).symm.trans (congrArg curry ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((localHomologyRestriction_comp _ _ _ _).trans (localHomologyRestriction_refl _ _ _)))))))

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

/-- **The cross product with the orientation line along a support map is an isomorphism where the
support is closed.** For a monotone map `Z` from the compact subsets of `W` to the subsets of a
space `Y`, and a compact set `K` with `Z K` closed, the component at `K` of
`orientationLineCrossKPresheafHomOf` is an isomorphism. -/
theorem isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed {W : TopCat.{w}}
    (Z : Compacts W →o Set Y) (K : Compacts W) (hK : IsClosed (Z K)) :
    IsIso ((orientationLineCrossKPresheafHomOf k F Y a Z).app (op K)) := by
  rw [orientationLineCrossKPresheafHomOf_app]
  have hg : Function.Bijective ((ModuleCat.ofHom
      (baseChangeOrientationModuleLocalHomologyEquiv k F).toLinearMap ▷
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (Z K) a) ≫
      localHomologyLinearCrossProd k {(0 : F)} (Z K) (finrank ℝ F) a).hom := by
    rw [ModuleCat.hom_comp, LinearMap.coe_comp, ModuleCat.hom_whiskerRight,
      ModuleCat.hom_ofHom, ← LinearEquiv.coe_rTensor, LinearEquiv.coe_toLinearMap]
    exact (bijective_localHomologyLinearCrossProd k (OpenPartialHomeomorph.refl F) (mem_univ 0)
      hK a).comp ((baseChangeOrientationModuleLocalHomologyEquiv k F).rTensor _).bijective
  -- The objects of the component are values of functors, which are the local homology groups of
  -- `hg` only by unfolding.
  exact ModuleCat.isIso_curry_of_bijective _ hg

/-- **The cross product with the orientation line along a support map with closed values is an
isomorphism.** For a monotone map `Z` from the compact subsets of `W` to the closed subsets of a
space `Y`, `orientationLineCrossKPresheafHomOf` is an isomorphism of functors. -/
theorem isIso_orientationLineCrossKPresheafHomOf {W : TopCat.{w}} (Z : Compacts W →o Set Y)
    (hZ : ∀ K, IsClosed (Z K)) : IsIso (orientationLineCrossKPresheafHomOf k F Y a Z) :=
  have := fun K : (Compacts W)ᵒᵖ ↦
    isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F Y a Z K.unop (hZ K.unop)
  NatIso.isIso_of_isIso_app _

/-- **The cross product with the orientation line along a support map is an isomorphism where the
support is a point.** For a monotone map `Z` from the compact subsets of `W` to the subsets of a
`T₁` space `Y`, and a compact set `K` with `Z K = {y}`, the component at `K` of
`orientationLineCrossKPresheafHomOf` is an isomorphism. -/
theorem isIso_orientationLineCrossKPresheafHomOf_app_of_eq_singleton [T1Space Y] {W : TopCat.{w}}
    (Z : Compacts W →o Set Y) (K : Compacts W) {y : Y} (hK : Z K = {y}) :
    IsIso ((orientationLineCrossKPresheafHomOf k F Y a Z).app (op K)) :=
  isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F Y a Z K (hK ▸ isClosed_singleton)

/-- At a singleton `{y}` of a `T₁` space, the component of `orientationLineCrossKPresheafHom` is
an isomorphism. -/
theorem isIso_orientationLineCrossKPresheafHom_app_singleton [T1Space Y] (y : Y) :
    IsIso ((orientationLineCrossKPresheafHom k F Y a).app (op {y})) := by
  have h := isIso_orientationLineCrossKPresheafHomOf_app_of_eq_singleton k F Y a
    (Compacts.coeOrderHom (TopCat.of Y)) {y} (Compacts.coeOrderHom_singleton y)
  rw [← orientationLineCrossKPresheafHom_comp_eqToHom, NatTrans.comp_app] at h
  exact (isIso_comp_right_iff _ _).mp h

/-- **The cross product with the orientation line of `F` along the zero section is an
isomorphism of K-presheaves** over a Hausdorff space `Y`, in every degree `a`: from
`K ↦ Hₐ(Y, Y ∖ K; k)` to `K ↦ Hom_k(k ⊗ o_F, H_(dim F + a)(F × Y, F × Y ∖ z(K); k))`. -/
instance isIso_orientationLineCrossKPresheafHom [T2Space Y] :
    IsIso (orientationLineCrossKPresheafHom k F Y a) := by
  -- Compact sets of a Hausdorff space are closed, so the cross product along
  -- `Compacts.coeOrderHom` is an isomorphism; it is the given one followed by an `eqToHom`.
  have h := isIso_orientationLineCrossKPresheafHomOf k F Y a (Compacts.coeOrderHom (TopCat.of Y))
    fun K ↦ by rw [Compacts.coeOrderHom_apply]; exact K.isCompact.isClosed
  rw [← orientationLineCrossKPresheafHom_comp_eqToHom] at h
  exact (isIso_comp_right_iff _ _).mp h

section FlatCoefficients

variable {W : TopCat.{w}} (Z : Compacts W →o Set Y) {M N : ModuleCat.{w} k} [Module.Flat k M]

/-- **Local homology along `{0} × Z K` with flat coefficients, through the orientation line of
`F`.** Let `L = k ⊗ o_F` and `b = dim F`. For a monotone map `Z` from the compact sets of `W` to
the closed sets of `Y`, a flat `k`-module `M` and a natural isomorphism
`e : H ⊗ M ≅ Hom(L, H) ⊗ N` of functors of a `k`-module `H`, the isomorphism of K-presheaves on
`W`, `H_(b+a)(F × Y, F × Y ∖ {0} × Z K; M) ≅ Hₐ(Y, Y ∖ Z K; k) ⊗ N`: the inverse of the change of
coefficients `localHomologyTensorNatIso`, then `e`, then the inverse of the cross product with
the orientation line, `orientationLineCrossKPresheafHomOf`, tensored with `N`. -/
def orientationLineCrossTensorIso
    (e : tensorRight M ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight N)
    (hZ : ∀ K, IsClosed (Z K)) :
    (prodSupportOf {(0 : F)} Z).monotone.functor.op ⋙
        localHomologyFunctor M (F × Y) (finrank ℝ F + a) ≅
      Z.monotone.functor.op ⋙ localHomologyFunctor (𝟙_ (ModuleCat.{w} k)) Y a ⋙
        tensorRight N :=
  haveI := isIso_orientationLineCrossKPresheafHomOf k F Y a Z hZ
  Functor.isoWhiskerLeft _ (localHomologyTensorNatIso M (F × Y) (finrank ℝ F + a)).symm ≪≫
    Functor.isoWhiskerLeft ((prodSupportOf {(0 : F)} Z).monotone.functor.op ⋙
      localHomologyFunctor (𝟙_ (ModuleCat.{w} k)) (F × Y) (finrank ℝ F + a)) e ≪≫
    Functor.isoWhiskerRight (asIso (orientationLineCrossKPresheafHomOf k F Y a Z)).symm
      (tensorRight N)

theorem orientationLineCrossTensorIso_def
    (e : tensorRight M ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight N)
    (hZ : ∀ K, IsClosed (Z K)) :
    orientationLineCrossTensorIso k F Y a Z e hZ =
      haveI := isIso_orientationLineCrossKPresheafHomOf k F Y a Z hZ
      Functor.isoWhiskerLeft _ (localHomologyTensorNatIso M (F × Y) (finrank ℝ F + a)).symm ≪≫
        Functor.isoWhiskerLeft ((prodSupportOf {(0 : F)} Z).monotone.functor.op ⋙
          localHomologyFunctor (𝟙_ (ModuleCat.{w} k)) (F × Y) (finrank ℝ F + a)) e ≪≫
        Functor.isoWhiskerRight (asIso (orientationLineCrossKPresheafHomOf k F Y a Z)).symm
          (tensorRight N) :=
  (rfl)

/-- **`orientationLineCrossTensorIso` followed by the cross product.** At a compact set `K`, the
isomorphism followed by the cross product with the orientation line of `F`, tensored with `N`,
is the inverse of the change of coefficients `Hₙ(F × Y, F × Y ∖ {0} × Z K; k) ⊗ M ≅
Hₙ(F × Y, F × Y ∖ {0} × Z K; M)` followed by `e`. -/
theorem orientationLineCrossTensorIso_hom_app_comp
    (e : tensorRight M ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight N)
    (hZ : ∀ K, IsClosed (Z K)) (K : (Compacts W)ᵒᵖ) :
    (orientationLineCrossTensorIso k F Y a Z e hZ).hom.app K ≫
        ((orientationLineCrossKPresheafHomOf k F Y a Z).app K ▷ N) =
      (localHomologyTensorNatIso M (F × Y) (finrank ℝ F + a)).inv.app
          ((prodSupportOf {(0 : F)} Z).monotone.functor.op.obj K) ≫
        e.hom.app _ := by
  have := isIso_orientationLineCrossKPresheafHomOf k F Y a Z hZ
  rw [orientationLineCrossTensorIso_def]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    asIso_inv, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    NatIso.isIso_inv_app, Category.assoc]
  simp only [Functor.comp_obj, Functor.op_obj, Monotone.functor_obj, Functor.flip_obj_obj,
    curriedTensor_obj_obj, localHomologyTensorNatIso_inv_app, Functor.flip_obj_map, Functor.map_inv,
    NatIso.isIso_inv_app, curriedTensor_map_app, inv_whiskerRight, inv_hom_whiskerRight']
  -- The identity is that of an object written with `ModuleCat.of k k` in place of `𝟙_`.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- **`orientationLineCrossTensorIso` is natural for `L × g` and maps of coefficients.** Let
`L : F ≃L[ℝ] F` be a continuous linear automorphism, `λ : k ⊗ o_F ≃ k ⊗ o_F` the base change of the
automorphism of `o_F` that `L` induces, `g : Y → Y'` a continuous map with `g⁻¹ (Z' K) ⊆ Z K` for
every `K`, and `u : M ⟶ M'`, `v : N ⟶ N'` linear maps, `M` and `M'` flat. Suppose that `e` and
`e'` intertwine `H ◁ u` with precomposition by `λ⁻¹` on `Hom(k ⊗ o_F, H)` tensored with `v`, for
every `k`-module `H`. Then at each compact set `K`, the map of
`H_(b+a)(F × Y, F × Y ∖ {0} × Z K; M)` induced by `L × g`, followed by the change of coefficients
along `u`, and the map `g_* ⊗ v` of `Hₐ(Y, Y ∖ Z K; k) ⊗ N` correspond under the components of
`orientationLineCrossTensorIso` for `e` and `e'`. -/
theorem orientationLineCrossTensorIso_hom_app_naturality {Y' : Type w} [TopologicalSpace Y']
    (Z' : Compacts W →o Set Y') {M' N' : ModuleCat.{w} k} [Module.Flat k M']
    (e : tensorRight M ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight N)
    (e' : tensorRight M' ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight N')
    (hZ : ∀ K, IsClosed (Z K)) (hZ' : ∀ K, IsClosed (Z' K)) (L : F ≃L[ℝ] F) (g : C(Y, Y'))
    (hg : ∀ K, g ⁻¹' Z' K ⊆ Z K) (u : M ⟶ M') (v : N ⟶ N')
    (he : ∀ H : ModuleCat.{w} k, H ◁ u ≫ e'.hom.app H =
      e.hom.app H ≫ ((pre (ModuleCat.ofHom
        (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap)).app H ⊗ₘ v))
    (K : Compacts W) :
    (orientationLineCrossTensorIso k F Y a Z e hZ).hom.app (op K) ≫
        (localHomologyMap (𝟙_ (ModuleCat.{w} k)) g (hg K) a ⊗ₘ v) =
      localHomologyMap M ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g)
          (Set.preimage_prodMap_prod_subset
            (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) (hg K))
          (finrank ℝ F + a) ≫
        TopPair.singularHomologyCoefficientMap u
          (TopPair.ofSubset (({(0 : F)} ×ˢ Z' K)ᶜ : Set (TopCat.of (F × Y')))) (finrank ℝ F + a) ≫
        (orientationLineCrossTensorIso k F Y' a Z' e' hZ').hom.app (op K) := by
  have := isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F Y' a Z' K (hZ' K)
  have hS : ⇑((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g) ⁻¹' ({(0 : F)} ×ˢ Z' K) ⊆
      {(0 : F)} ×ˢ Z K := Set.preimage_prodMap_prod_subset
    (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) (hg K)
  -- The cross product along `Z'` after `g_*`, with coefficients written as `𝟙_`.
  have hC : localHomologyMap (𝟙_ (ModuleCat.{w} k)) g (hg K) a ≫
      (orientationLineCrossKPresheafHomOf k F Y' a Z').app (op K) =
      (orientationLineCrossKPresheafHomOf k F Y a Z).app (op K) ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          (localHomologyMap (𝟙_ (ModuleCat.{w} k))
            ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g) hS (finrank ℝ F + a)) ≫
        (pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap)).app _ :=
    localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app k F Y a Z Z' L g hg K
  -- The changes of coefficients commute with the map of `L × g` and with `u`.
  have hcoef : (localHomologyTensorIso M ({(0 : F)} ×ˢ Z K) (finrank ℝ F + a)).inv ≫
      (localHomologyMap (𝟙_ (ModuleCat.{w} k))
        ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g) hS (finrank ℝ F + a) ▷ M) ≫
      (localHomology (𝟙_ (ModuleCat.{w} k)) ({(0 : F)} ×ˢ Z' K) (finrank ℝ F + a) ◁ u) =
      localHomologyMap M ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g) hS
          (finrank ℝ F + a) ≫
        TopPair.singularHomologyCoefficientMap u
          (TopPair.ofSubset (({(0 : F)} ×ˢ Z' K)ᶜ : Set (TopCat.of (F × Y')))) (finrank ℝ F + a) ≫
        (localHomologyTensorIso M' ({(0 : F)} ×ˢ Z' K) (finrank ℝ F + a)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc,
      Category.assoc, localHomologyTensorIso_hom_naturality_right,
      localHomologyTensorIso_hom_naturality_assoc]
  have hE : (localHomologyMap (𝟙_ (ModuleCat.{w} k))
      ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g) hS (finrank ℝ F + a) ▷ M) ≫
        e.hom.app _ =
      e.hom.app _ ≫ ((ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        (localHomologyMap (𝟙_ (ModuleCat.{w} k))
          ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g) hS (finrank ℝ F + a)) ▷ N) :=
    e.hom.naturality _
  -- The components of the two isomorphisms and of the two cross products are morphisms between
  -- values of functors, which are local homology groups only by unfolding; the computation is
  -- done for arbitrary morphisms between the local homology groups.
  have key : ∀ (φ : localHomology M ({(0 : F)} ×ˢ Z K) (finrank ℝ F + a) ⟶
        localHomology (𝟙_ (ModuleCat.{w} k)) (Z K) a ⊗ N)
      (φ' : localHomology M' ({(0 : F)} ×ˢ Z' K) (finrank ℝ F + a) ⟶
        localHomology (𝟙_ (ModuleCat.{w} k)) (Z' K) a ⊗ N')
      (C : localHomology (𝟙_ (ModuleCat.{w} k)) (Z K) a ⟶
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).obj
          (localHomology (𝟙_ (ModuleCat.{w} k)) ({(0 : F)} ×ˢ Z K) (finrank ℝ F + a)))
      (C' : localHomology (𝟙_ (ModuleCat.{w} k)) (Z' K) a ⟶
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).obj
          (localHomology (𝟙_ (ModuleCat.{w} k)) ({(0 : F)} ×ˢ Z' K) (finrank ℝ F + a))),
      IsIso C' →
      φ ≫ (C ▷ N) =
        (localHomologyTensorIso M ({(0 : F)} ×ˢ Z K) (finrank ℝ F + a)).inv ≫ e.hom.app _ →
      φ' ≫ (C' ▷ N') =
        (localHomologyTensorIso M' ({(0 : F)} ×ˢ Z' K) (finrank ℝ F + a)).inv ≫ e'.hom.app _ →
      localHomologyMap (𝟙_ (ModuleCat.{w} k)) g (hg K) a ≫ C' =
        C ≫ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          (localHomologyMap (𝟙_ (ModuleCat.{w} k))
            ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g) hS (finrank ℝ F + a)) ≫
        (pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap)).app _ →
      φ ≫ (localHomologyMap (𝟙_ (ModuleCat.{w} k)) g (hg K) a ⊗ₘ v) =
        localHomologyMap M ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g) hS
            (finrank ℝ F + a) ≫
          TopPair.singularHomologyCoefficientMap u
            (TopPair.ofSubset (({(0 : F)} ×ˢ Z' K)ᶜ : Set (TopCat.of (F × Y')))) (finrank ℝ F + a) ≫
            φ' := by
    intro φ φ' C C' _ hT hT' hC
    refine (cancel_mono (C' ▷ N')).1 ?_
    rw [Category.assoc, tensorHom_comp_whiskerRight, hC, ← whiskerRight_comp_tensorHom,
      reassoc_of% hT, ← whiskerRight_comp_tensorHom, ← reassoc_of% hE, ← he, reassoc_of% hcoef,
      Category.assoc, Category.assoc, hT']
  have hT := orientationLineCrossTensorIso_hom_app_comp k F Y a Z e hZ (op K)
  have hT' := orientationLineCrossTensorIso_hom_app_comp k F Y' a Z' e' hZ' (op K)
  rw [localHomologyTensorNatIso_inv_app] at hT hT'
  exact key _ _ _ _ this hT hT' hC

end FlatCoefficients

section KSheaf

variable [T2Space Y] [LocallyCompactSpace Y]

/-- The target of `orientationLineCrossKPresheafHom`, for a K-sheaf `Q` on `F × Y` whose
K-presheaf is the local homology K-presheaf in degree `dim F + a`, is the K-presheaf of the
pullback of `Q` along the zero section, composed with the internal hom out of `L = k ⊗ o_F`. -/
theorem compose_pullback_obj_obj_of_eq_localHomologyKPresheaf
    (Q : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of (F × Y)))
    (hQ : Q.obj = localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (finrank ℝ F + a)) :
    (TopCat.KPresheaf.pullback (zeroSectionProd F Y)).obj
          (localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (finrank ℝ F + a)) ⋙
        ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) =
      ((TopCat.KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
        ((TopCat.KSheaf.pullback (zeroSectionProd F Y) (injective_zeroSectionProd F Y)).obj
          Q)).obj := by
  rw [TopCat.KSheaf.compose_obj_obj, TopCat.KSheaf.pullback_obj_obj, hQ]

/-- **The cross product with the orientation line of `F` along the zero section, as an
isomorphism of K-sheaves.** Over `Y` locally compact and Hausdorff, take a K-sheaf `P` on `Y`
whose K-presheaf is `K ↦ Hₐ(Y, Y ∖ K; k)`, and `Q` a K-sheaf on `F × Y` whose K-presheaf is
`K ↦ H_(dim F + a)(F × Y, F × Y ∖ K; k)`. Then `orientationLineCrossKPresheafHom` is an
isomorphism from `P` to the pullback of `Q` along the zero section, composed with the internal
hom out of `L = k ⊗ o_F` (`orientationLineCrossKSheafIsoOf_hom_hom`). -/
def orientationLineCrossKSheafIsoOf (P : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of Y))
    (Q : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of (F × Y)))
    (hP : P.obj = localHomologyKPresheaf (ModuleCat.of k k) Y a)
    (hQ : Q.obj = localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (finrank ℝ F + a)) :
    P ≅ (TopCat.KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
      ((TopCat.KSheaf.pullback (zeroSectionProd F Y) (injective_zeroSectionProd F Y)).obj Q) :=
  ObjectProperty.isoMk _ (eqToIso hP ≪≫ asIso (orientationLineCrossKPresheafHom k F Y a) ≪≫
    eqToIso (compose_pullback_obj_obj_of_eq_localHomologyKPresheaf k F Y a Q hQ))

/-- The morphism of K-presheaves underlying `orientationLineCrossKSheafIsoOf` is
`orientationLineCrossKPresheafHom`, between the identifications of the source and the target with
the local homology K-presheaves. -/
theorem orientationLineCrossKSheafIsoOf_hom_hom
    (P : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of Y))
    (Q : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of (F × Y)))
    (hP : P.obj = localHomologyKPresheaf (ModuleCat.of k k) Y a)
    (hQ : Q.obj = localHomologyKPresheaf (ModuleCat.of k k) (F × Y) (finrank ℝ F + a)) :
    (orientationLineCrossKSheafIsoOf k F Y a P Q hP hQ).hom.hom =
      eqToHom hP ≫ orientationLineCrossKPresheafHom k F Y a ≫
        eqToHom (compose_pullback_obj_obj_of_eq_localHomologyKPresheaf k F Y a Q hQ) :=
  (rfl)

end KSheaf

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

variable (E')

/-- `orientationLineCrossKPresheafHom` as an isomorphism of K-sheaves on `Y`: from the
orientation K-sheaf of `Y` to the pullback along the zero section of the local homology K-sheaf
of `F × Y` (`prodOrientationKSheaf`), composed with the internal hom out of `L = k ⊗ o_F`. It
is `orientationLineCrossKSheafIsoOf` for these two K-sheaves. -/
def orientationLineCrossKSheafIso :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    orientationKSheaf (ModuleCat.of k k) Y E' ≅
      (TopCat.KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
        ((TopCat.KSheaf.pullback (zeroSectionProd F Y) (injective_zeroSectionProd F Y)).obj
          (prodOrientationKSheaf k F Y E')) :=
  haveI := ChartedSpace.locallyCompactSpace E' Y
  orientationLineCrossKSheafIsoOf k F Y (finrank ℝ E') _ _
    (orientationKSheaf_obj (ModuleCat.of k k) Y E') (prodOrientationKSheaf_obj (E' := E') k F Y)

theorem orientationLineCrossKSheafIso_hom_hom :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    (orientationLineCrossKSheafIso k F Y E').hom.hom =
      eqToHom (orientationKSheaf_obj (ModuleCat.of k k) Y E') ≫
        orientationLineCrossKPresheafHom k F Y (finrank ℝ E') := by
  have := ChartedSpace.locallyCompactSpace E' Y
  rw [orientationLineCrossKSheafIso, orientationLineCrossKSheafIsoOf_hom_hom]
  -- A term: the last `eqToHom` is between K-presheaves that agree only by unfolding the K-sheaf
  -- objects, so `rw [eqToHom_refl]` does not see that it is an identity.
  exact congrArg (_ ≫ ·) (Category.comp_id (orientationLineCrossKPresheafHom k F Y (finrank ℝ E')))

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


/-- The stalk map of `orientationLineCrossSheafIso` at `y`, read through `sheafStalkIso` of the
orientation K-sheaf of `Y` and the component of `orientationLineCrossKSheafIso` on `{y}`, is the
identification of the stalk of the twist through `TopCat.Presheaf.stalkCompIso`,
`TopCat.Sheaf.stalkPullbackIso` and `sheafStalkIso`, once the value on `{y}` of the twisted pulled
back K-sheaf is read as `Hom_k(L, P({z y}))` (`TopCat.KSheaf.compose_obj_obj_obj`,
`TopCat.KSheaf.pullback_obj_obj_obj_singleton`). -/
private theorem stalkFunctor_map_orientationLineCrossSheafIso_hom_comp_sheafStalkIso_hom
    (y : Y) :
    haveI := ChartedSpace.locallyCompactSpace E' Y
    (TopCat.Presheaf.stalkFunctor _ y).map (orientationLineCrossSheafIso k F Y E').hom.hom ≫
      (TopCat.KSheaf.sheafStalkIso (orientationKSheaf (ModuleCat.of k k) Y E') y).hom ≫
      (orientationLineCrossKSheafIso k F Y E').hom.hom.app (op {y}) ≫
      eqToHom (TopCat.KSheaf.compose_obj_obj_obj
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        ((TopCat.KSheaf.pullback (zeroSectionProd F Y) (injective_zeroSectionProd F Y)).obj
          (prodOrientationKSheaf k F Y E')) (op {y})) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        (eqToHom (TopCat.KSheaf.pullback_obj_obj_obj_singleton (injective_zeroSectionProd F Y)
          (prodOrientationKSheaf k F Y E') y)) =
    (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) y
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (zeroSectionProd F Y)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
            (prodOrientationKSheaf k F Y E'))).presheaf).hom ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        ((TopCat.Sheaf.stalkPullbackIso _ (zeroSectionProd F Y) _ y).inv ≫
          (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F Y E')
            (zeroSectionProd F Y y)).hom) := by
  have := ChartedSpace.locallyCompactSpace E' Y
  rw [orientationLineCrossSheafIso_def]
  -- The stalk map of each of the three isomorphisms is computed in turn, from the last.
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    Category.assoc, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom]
  rw [TopCat.KSheaf.sheafStalkIso_hom_naturality_assoc, ← NatTrans.comp_app_assoc,
    ObjectProperty.isoInv_hom_id_hom, NatTrans.id_app, Category.id_comp,
    TopCat.KSheaf.stalkFunctor_map_sheafComposeIso_hom_app_comp_sheafStalkIso_hom_assoc]
  dsimp only [Functor.comp_obj]
  rw [TopCat.Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom_assoc,
    ← Functor.map_comp, ← Functor.map_comp,
    TopCat.Sheaf.stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom,
    Functor.map_comp]

/-- **The stalks of `orientationLineCrossSheafIso`, elementwise.** At a point `y`, read the stalk
of the twist `Hom_k(L, z^* P)` as `Hom_k(L, (z^* P)_y)` (`TopCat.Presheaf.stalkCompIso`), the stalk
of `z^* P` as that of `P` at `z y = (0, y)` (`TopCat.Sheaf.stalkPullbackIso`), and the stalks of
the sheaves of K-sheaves as their values on points (`TopCat.KSheaf.sheafStalkIso`,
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
    (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F Y E') (zeroSectionProd F Y y)).hom
      ((TopCat.Sheaf.stalkPullbackIso _ (zeroSectionProd F Y)
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
            (prodOrientationKSheaf k F Y E')) y).inv
        (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) y
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (zeroSectionProd F Y)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
              (prodOrientationKSheaf k F Y E'))).obj).hom t).hom l)) =
      orientationLineCross k F y (finrank ℝ E') (l ⊗ₜ
        (orientationKSheafStalkIso k Y y).hom
          ((TopCat.Presheaf.stalkFunctor _ y).map (orientationLineCrossSheafIso k F Y E').hom.hom
            t)) := by
  have := ChartedSpace.locallyCompactSpace E' Y
  -- The component on `{y}` of `orientationLineCrossKSheafIso`, read through `sheafStalkIso`, is
  -- that of `orientationLineCrossKPresheafHom`, read through `orientationKSheafStalkIso`. The two
  -- `comp_apply`s are terms: the middle objects of their composites, values on `{y}` of
  -- `orientationKSheaf` and of `localHomologyKPresheaf`, agree only by unfolding.
  have hA : ∀ x, (orientationLineCrossKSheafIso k F Y E').hom.hom.app (op {y})
      ((TopCat.KSheaf.sheafStalkIso (orientationKSheaf (ModuleCat.of k k) Y E') y).hom x) =
      (orientationLineCrossKPresheafHom k F Y (finrank ℝ E')).app (op {y})
        ((orientationKSheafStalkIso k Y y).hom x) := by
    intro x
    rw [orientationLineCrossKSheafIso_hom_hom, NatTrans.comp_app, eqToHom_app]
    refine (ConcreteCategory.comp_apply (C := ModuleCat.{w} k) _ _ _).trans (congrArg _ ?_)
    rw [orientationKSheafStalkIso_def, Iso.trans_hom, eqToIso.hom]
    exact (ConcreteCategory.comp_apply (C := ModuleCat.{w} k) _ _ _).symm
  have h := ConcreteCategory.congr_hom
    (stalkFunctor_map_orientationLineCrossSheafIso_hom_comp_sheafStalkIso_hom k F Y E' y) t
  simp only [ConcreteCategory.comp_apply] at h
  have h' := congrArg (fun φ ↦ ModuleCat.Hom.hom φ l) h
  dsimp only at h'
  rw [ModuleCat.ihom_map_hom_apply, ModuleCat.ihom_map_hom_apply, ConcreteCategory.comp_apply,
    hA] at h'
  have hP : (prodOrientationKSheaf k F Y E').obj.map
      (eqToHom (congrArg op (Compacts.map_singleton (zeroSectionProd F Y).hom.continuous y))) =
      localHomologyRestriction (ModuleCat.of k k)
        (S := {zeroSectionProd F Y y}) (T := zeroSectionProd F Y '' {y})
        (by rw [image_singleton]) (finrank ℝ F + finrank ℝ E') :=
    localHomologyKPresheaf_map _ _ _ _
  rw [← h', TopCat.KSheaf.eqToHom_pullback_obj_obj_obj_singleton, hP]
  generalize (orientationKSheafStalkIso k Y y).hom
    ((TopCat.Presheaf.stalkFunctor _ y).map (orientationLineCrossSheafIso k F Y E').hom.hom t) = u
  -- A term: the `eqToHom` of `TopCat.KSheaf.compose_obj_obj_obj` before `.hom l` is an identity,
  -- but `rw [eqToHom_refl]` does not see it, as its two sides agree only by unfolding.
  refine (congrArg (ConcreteCategory.hom (localHomologyRestriction (ModuleCat.of k k)
      (S := {zeroSectionProd F Y y}) (T := zeroSectionProd F Y '' {y}) (by rw [image_singleton])
      (finrank ℝ F + finrank ℝ E')))
    (orientationLineCrossKPresheafHom_app_singleton_apply k F Y _ y u l)).trans ?_
  exact (localHomologyRestriction_comp_apply _ _ _ _ _).trans
    (ConcreteCategory.congr_hom (localHomologyRestriction_refl _ _ _) _)

/-- **The stalks of `orientationLineCrossSheafIso`.** At a point `y`, read the stalk of the twist
`Hom_k(L, z^* P)` as `Hom_k(L, H_(b+a)(F × Y, F × Y ∖ {(0, y)}; k))` through
`TopCat.Presheaf.stalkCompIso`, `TopCat.Sheaf.stalkPullbackIso` and
`TopCat.KSheaf.sheafStalkIso`, and the stalk of the sheaf of the orientation K-sheaf of `Y` as
`Hₐ(Y, Y ∖ {y}; k)` through `orientationKSheafStalkIso`. Then the stalk map of
`orientationLineCrossSheafIso` is the cancellation of the free rank-one factor `L`
(`Module.Invertible.linearMapEquivOfEquivTensor`) from the pointwise cross product
`orientationLineCrossEquiv`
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
          (TopCat.Sheaf.stalkPullbackIso _ (zeroSectionProd F Y)
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × Y))).inverse.obj
              (prodOrientationKSheaf k F Y E')) y).inv ≫
          (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F Y E')
            (zeroSectionProd F Y y)).hom).hom) := by
  refine (LinearEquiv.symm_apply_eq _).1 (LinearMap.ext fun l ↦ ?_)
  rw [Module.Invertible.linearMapEquivOfEquivTensor_symm_apply, LinearEquiv.symm_symm,
    coe_orientationLineCrossEquiv]
  exact (orientationLineCrossSheafIso_stalk_apply k F Y E' y t l).symm

end SymplecticGeometry
