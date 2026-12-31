/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.FlatCoefficients
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Closed
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Map
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Map

/-!
# `𝓗⁰` of relative cones with flat coefficients, through the orientation line

Let `k` be a commutative ring, `F` a finite-dimensional real normed space of dimension `b`, with
orientation line `L = k ⊗ o_F`, `N` a subset of a space `M`, and `Z` a monotone map from the
compact sets of a space `W` to the closed subsets of `M`. For a flat `k`-module `V` and a natural
isomorphism `e : H ⊗ V ≅ Hom_k(L, H) ⊗ P` of functors of a `k`-module `H`, this file builds the
isomorphism of K-presheaves on `W`

`H⁰(cone of univ ×ˢ N ⊆ F × M along {0} ×ˢ Z K, degree b + p; V) ≅
  H⁰(cone of N ⊆ M along Z K, degree p; k) ⊗ P`,

`SymplecticGeometry.relativeConeOrientationLineCrossTensorIso`, for every cone degree `p : ℕ`. It
is the inverse of the change of coefficients on relative cones
(`SymplecticGeometry.relativeConeHomologyZeroTensorIso`), then `e`, then the inverse of the cross
product with the orientation line on relative cones
(`SymplecticGeometry.relativeConeOrientationLineCrossOf`) tensored with `P`; that cross product is
an isomorphism at closed supports by
`SymplecticGeometry.isIso_relativeConeOrientationLineCrossOf`.

It is the form for relative cones of `SymplecticGeometry.orientationLineCrossTensorIso`, on local
homology, and follows its construction; like it, it comes with its composite with the cross
product (`SymplecticGeometry.relativeConeOrientationLineCrossTensorIso_hom_app_comp`), and with
its naturality for `L × g`, for a continuous linear automorphism `L` of `F` and a continuous map
`g : M → M'`, and for maps of coefficients
(`SymplecticGeometry.relativeConeOrientationLineCrossTensorIso_hom_app_naturality`). Its proof
adapts that of `SymplecticGeometry.orientationLineCrossTensorIso_hom_app_naturality`, with the
naturality of the cross product on relative cones
(`homologyMap_relativeConeKPresheafOfMap_comp_relativeConeOrientationLineCrossOf_app`) and of the
change of coefficients (`SymplecticGeometry.relativeConeHomologyZeroTensorIso_hom_naturality`,
`SymplecticGeometry.relativeConeHomologyZeroTensorIso_hom_naturality_right`) in place of their
forms for local homology.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Sections 3.A and 3.B.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Lemma A.6.4, for the relative
  cone.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Set Module TopologicalSpace
  HomologicalComplex
open scoped TensorProduct

universe w

namespace SymplecticGeometry

open TauCeti

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

variable {M : Type w} [TopologicalSpace M] (N : Set M) (p : ℕ) {W : TopCat.{w}}
  (Z : Compacts W →o Set M) {V P : ModuleCat.{w} k} [Module.Flat k V]

/-- **`𝓗⁰` of relative cones along `{0} × Z K` with flat coefficients, through the orientation
line of `F`.** Let `L = k ⊗ o_F` and `b = dim F`. For a subset `N` of a space `M`, a cone degree
`p`, a monotone map `Z` from the compact sets of `W` to the closed sets of `M`, a flat `k`-module
`V` and a natural isomorphism `e : H ⊗ V ≅ Hom_k(L, H) ⊗ P` of functors of a `k`-module `H`, the
isomorphism of K-presheaves on `W` from `K ↦ H⁰` of the relative cone of `univ ×ˢ N ⊆ F × M`
along `{0} ×ˢ Z K` in degree `b + p` with coefficients `V` to `K ↦ (H⁰` of the relative cone of
`N ⊆ M` along `Z K` in degree `p` with coefficients `k) ⊗ P`: the inverse of the change of
coefficients `SymplecticGeometry.relativeConeHomologyZeroTensorIso`, then `e`, then the inverse
of the cross product `SymplecticGeometry.relativeConeOrientationLineCrossOf` tensored with `P`. -/
def relativeConeOrientationLineCrossTensorIso
    (e : tensorRight V ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight P)
    (hZ : ∀ K, IsClosed (Z K)) :
    relativeConeKPresheafOf V (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) (finrank ℝ F + p) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ≅
      (relativeConeKPresheafOf (ModuleCat.of k k) N Z p ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) ⋙
        tensorRight P :=
  haveI := isIso_relativeConeOrientationLineCrossOf k F N Z p hZ
  (relativeConeHomologyZeroTensorIso (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
      (finrank ℝ F + p) V).symm ≪≫
    Functor.isoWhiskerLeft (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z) (finrank ℝ F + p) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) e ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (relativeConeOrientationLineCrossOf k F N p Z)).symm
      (tensorRight P)

theorem relativeConeOrientationLineCrossTensorIso_def
    (e : tensorRight V ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight P)
    (hZ : ∀ K, IsClosed (Z K)) :
    relativeConeOrientationLineCrossTensorIso k F N p Z e hZ =
      haveI := isIso_relativeConeOrientationLineCrossOf k F N Z p hZ
      (relativeConeHomologyZeroTensorIso (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
          (finrank ℝ F + p) V).symm ≪≫
        Functor.isoWhiskerLeft (relativeConeKPresheafOf (ModuleCat.of k k) (univ ×ˢ N)
          (prodSupportOf {(0 : F)} Z) (finrank ℝ F + p) ⋙
            HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) e ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (asIso (relativeConeOrientationLineCrossOf k F N p Z)).symm
          (tensorRight P) :=
  (rfl)

/-- **`relativeConeOrientationLineCrossTensorIso` followed by the cross product.** At a compact
set `K`, the isomorphism followed by the cross product with the orientation line of `F` on
relative cones, tensored with `P`, is the inverse of the change of coefficients
`H⁰(cone; k) ⊗ V ≅ H⁰(cone; V)` of the relative cone of `univ ×ˢ N ⊆ F × M` along
`{0} ×ˢ Z K`, followed by `e`. -/
theorem relativeConeOrientationLineCrossTensorIso_hom_app_comp
    (e : tensorRight V ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight P)
    (hZ : ∀ K, IsClosed (Z K)) (K : (Compacts W)ᵒᵖ) :
    (relativeConeOrientationLineCrossTensorIso k F N p Z e hZ).hom.app K ≫
        ((relativeConeOrientationLineCrossOf k F N p Z).app K ▷ P) =
      -- `(… :)` elaborates the change of coefficients before it meets the expected type; unifying
      -- its type with that of the left side first does not finish within the default limits.
      (relativeConeHomologyZeroTensorIso (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
          (finrank ℝ F + p) V :).inv.app K ≫ e.hom.app _ := by
  have := isIso_relativeConeOrientationLineCrossOf k F N Z p hZ
  rw [relativeConeOrientationLineCrossTensorIso_def]
  simp [← MonoidalCategory.comp_whiskerRight]

/-- **`relativeConeOrientationLineCrossTensorIso` is natural for `L × g` and maps of
coefficients.** Let `L : F ≃L[ℝ] F` be a continuous linear automorphism, `λ : k ⊗ o_F ≃ k ⊗ o_F`
the base change of the automorphism of `o_F` that `L` induces, `g : M → M'` a continuous map that
sends `N` into `N'`, with `g⁻¹ (Z' K) ⊆ Z K` for every `K`, and `u : V ⟶ V'`, `v : P ⟶ P'` linear
maps, `V` and `V'` flat. Suppose that `e` and `e'` intertwine `H ◁ u` with precomposition by `λ⁻¹`
on `Hom(k ⊗ o_F, H)` tensored with `v`, for every `k`-module `H`. Then at each compact set `K`,
the map on `H⁰` of the relative cones of `univ ×ˢ N ⊆ F × M` and `univ ×ˢ N' ⊆ F × M'` with
coefficients `V` induced by `L × g`, followed by the change of coefficients along `u`, and the
map `g_* ⊗ v` of `H⁰(cone of N ⊆ M along Z K; k) ⊗ P` correspond under the components of
`relativeConeOrientationLineCrossTensorIso` for `e` and `e'`. -/
theorem relativeConeOrientationLineCrossTensorIso_hom_app_naturality {M' : Type w}
    [TopologicalSpace M'] {N' : Set M'} (Z' : Compacts W →o Set M') {V' P' : ModuleCat.{w} k}
    [Module.Flat k V']
    (e : tensorRight V ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight P)
    (e' : tensorRight V' ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight P')
    (hZ : ∀ K, IsClosed (Z K)) (hZ' : ∀ K, IsClosed (Z' K)) (L : F ≃L[ℝ] F) (g : C(M, M'))
    (hN : MapsTo g N N') (hg : ∀ K, g ⁻¹' Z' K ⊆ Z K) (u : V ⟶ V') (v : P ⟶ P')
    (he : ∀ H : ModuleCat.{w} k, H ◁ u ≫ e'.hom.app H =
      e.hom.app H ≫ ((pre (ModuleCat.ofHom
        (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap)).app H ⊗ₘ v))
    (K : (Compacts W)ᵒᵖ) :
    (relativeConeOrientationLineCrossTensorIso k F N p Z e hZ).hom.app K ≫
        (homologyMap ((relativeConeKPresheafOfMap g hN hg p (ModuleCat.of k k)).app K) 0 ⊗ₘ v) =
      homologyMap ((relativeConeKPresheafOfMap
          ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g)
          ((ContinuousMap.ofClass (L : F →L[ℝ] F)).mapsTo_prodMap_univ_prod hN)
          (preimage_prodMap_prodSupportOf_subset
            (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) hg)
          (finrank ℝ F + p) V).app K) 0 ≫
        homologyMap ((relativeConeKPresheafOfCoefficientMap (univ ×ˢ N')
          (prodSupportOf {(0 : F)} Z') (finrank ℝ F + p) u).app K) 0 ≫
        (relativeConeOrientationLineCrossTensorIso k F N' p Z' e' hZ').hom.app K := by
  have := isIso_relativeConeOrientationLineCrossOf k F N' Z' p hZ'
  -- the cross product along `Z'` after `g_*`
  have hC := homologyMap_relativeConeKPresheafOfMap_comp_relativeConeOrientationLineCrossOf_app
    k p Z Z' L g hN hg K
  -- the changes of coefficients commute with the map of `L × g` and with `u`
  have hnat := NatTrans.congr_app (relativeConeHomologyZeroTensorIso_hom_naturality
    ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g)
    ((ContinuousMap.ofClass (L : F →L[ℝ] F)).mapsTo_prodMap_univ_prod hN)
    (preimage_prodMap_prodSupportOf_subset
      (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) hg)
    (finrank ℝ F + p) V) K
  have hright := NatTrans.congr_app (relativeConeHomologyZeroTensorIso_hom_naturality_right
    (univ ×ˢ N') (prodSupportOf {(0 : F)} Z') (finrank ℝ F + p) u) K
  have hE := e.hom.naturality (homologyMap ((relativeConeKPresheafOfMap
    ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g)
    ((ContinuousMap.ofClass (L : F →L[ℝ] F)).mapsTo_prodMap_univ_prod hN)
    (preimage_prodMap_prodSupportOf_subset
      (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) hg)
    (finrank ℝ F + p) (ModuleCat.of k k)).app K) 0)
  have hT := relativeConeOrientationLineCrossTensorIso_hom_app_comp k F N p Z e hZ K
  have hT' := relativeConeOrientationLineCrossTensorIso_hom_app_comp k F N' p Z' e' hZ' K
  -- write the components of the functors as `homologyMap`, `▷` and `◁`, as in the goal
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.flip_obj_map, Functor.flip_map_app, curriedTensor_map_app, curriedTensor_obj_map,
    Functor.comp_obj, Functor.comp_map, homologyFunctor_map, homologyFunctor_obj,
    Functor.flip_obj_obj, curriedTensor_obj_obj] at hnat hright hT hT' hE
  refine (cancel_mono ((relativeConeOrientationLineCrossOf k F N' p Z').app K ▷ P')).1 ?_
  rw [Category.assoc, tensorHom_comp_whiskerRight, hC, ← whiskerRight_comp_tensorHom,
    reassoc_of% hT, ← whiskerRight_comp_tensorHom, ← reassoc_of% hE, ← he, Category.assoc,
    Category.assoc, hT', ← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, ← reassoc_of% hnat,
    ← reassoc_of% hright, Iso.hom_inv_id_app_assoc]

end SymplecticGeometry
