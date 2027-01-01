/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.BaseChangeIsoUnit
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.ZeroDim
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.LineTwist
import SymplecticGeometry.Topology.Sheaves.Compose.ModuleCat

/-!
# The stalk and slice isomorphisms of a slice whose normal space has dimension zero

Let `C ⊆ T` be a slice cut out by a normal coordinate `ν : T → F`
(`SymplecticGeometry.IsNormalCoordinate`), and suppose that `F` has dimension zero and that `T`
and `C` are charted with corners on the same space `E`. Then `C` is open in `T`
(`SymplecticGeometry.IsNormalCoordinate.isOpen_of_subsingleton`), so the inclusion `C → T` is a
local homeomorphism
(`SymplecticGeometry.IsNormalCoordinate.isLocalHomeomorph_subtypeVal_of_finrank_eq_zero`), and
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`
identifies the pullback to `C` of the orientation sheaf of `T` with that of `C`.

This file computes the stalk isomorphism
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv`,
`(orientationSheaf k T I)_y ≃ (k ⊗ o_F) ⊗ (orientationSheaf k C I')_y`, at a point `y` of `C` in
the manifold interiors: it sends `m` to `u ⊗ ψ m`, where `u` is the element of `k ⊗ o_F` with
coordinate `1` (`TauCeti.baseChangeOrientationModuleEquivSelf`) and `ψ` is the stalk map at `y`
of the pullback isomorphism, read through `TopCat.Sheaf.stalkPullbackIso`
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_apply_of_finrank_eq_zero`).
No sign enters.

The proof compares both sides after the cross product with the orientation line, which is
injective. In dimension zero, the cross product with `u` is the map of local homology of
`d ↦ (0, d)` (`eqToHom_orientationLineCross_baseChangeOrientationModuleEquivSelf_symm_one_tmul`),
the stalk map `ψ` is the inverse of the map of local homology of the inclusion `C → T`
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior`),
and the product chart after `d ↦ (0, d)` is that inclusion
(`IsNormalSliceChart.localHomologyMap_prodMk_comp_localHomologyProductChartIso_hom`).

With the charts `SymplecticGeometry.IsNormalCoordinate.chartedSpace` on `C`, the slice isomorphism
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` is then made of canonical maps
(`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_eq_of_finrank_eq_zero`): the
identification `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit` of `Hom_k(k ⊗ o_F, -)` with the
identity, through `TauCeti.baseChangeOrientationModuleIsoUnit : k ⊗ o_F ≅ k`, followed by
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the inclusion. Both sides
are compared on stalks at interior points (`SymplecticGeometry.orientationSheaf_hom_ext`), where
`SymplecticGeometry.IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom` reads the
left side through the stalk isomorphism computed above.

Followed by the inverse of the pullback isomorphism for a local homeomorphism `ψ : C → T` equal
to the inclusion `i`, such as the footprint map of a slice over itself, the slice isomorphism is
then the removal of the unit `k ⊗ o_F ≅ k`, the pullback along `i` of
`TopCat.Sheaf.pullbackIdIso`, and `TopCat.Sheaf.pullbackCompIsoOfEq` for `i ≫ 𝟙 = ψ`
(`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_trans_symm_of_eq_subtypeVal`), by
the composition and identity laws
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq` and
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_id`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf of a manifold).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations)
  and Section 3.B (the relative cross product).
-/

public section

noncomputable section

open CategoryTheory Set Topology Manifold Module TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} [ChartedSpace H' C] (hν : IsNormalCoordinate I I' ν C)
include hν

variable (k : Type w) [CommRing k]

/-- **The stalk isomorphism of a slice whose normal space has dimension zero.** Let `C` be the
slice of a normal coordinate `ν : T → F` with `dim F = 0`, with `T` and `C` charted on the same
space `E`, so that the inclusion `C → T` is a local homeomorphism
(`SymplecticGeometry.IsNormalCoordinate.isLocalHomeomorph_subtypeVal_of_finrank_eq_zero`). At a
point `y` of `C` in the manifold interiors of `T` and of `C`, the stalk isomorphism
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` sends `m` to `u ⊗ ψ m`, where
`u ∈ k ⊗ o_F` has coordinate `1` (`TauCeti.baseChangeOrientationModuleEquivSelf`) and `ψ` is the
identification `TopCat.Sheaf.stalkPullbackIso` of the stalk at `y` of the orientation sheaf of
`T` with that of its pullback to `C`, followed by the stalk map at `y` of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the inclusion. -/
theorem orientationSheafStalkEquiv_apply_of_finrank_eq_zero (hF : finrank ℝ F = 0) (y : C)
    (hyT : (y : T) ∈ I.interior T) (hyC : y ∈ I'.interior C)
    (m : (orientationSheaf k T I).presheaf.stalk (y : T)) :
    hν.orientationSheafStalkEquiv k y hyT hyC m =
      (baseChangeOrientationModuleEquivSelf F k).symm 1 ⊗ₜ
        ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal C))
            (orientationSheaf k T I) y).hom ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I (ContinuousMap.subtypeVal C)
              (hν.isLocalHomeomorph_subtypeVal_of_finrank_eq_zero hF)).hom.hom) m := by
  have hC := hν.isLocalHomeomorph_subtypeVal_of_finrank_eq_zero hF
  set he := hν.isNormalSliceChart_chart y
  set hx := hν.mem_chart_source y
  set R := ModuleCat.of k k
  set ψ := (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal C))
      (orientationSheaf k T I) y).hom ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I (ContinuousMap.subtypeVal C)
        hC).hom.hom
  set β := (orientationSheafStalkIsoOfMemInterior k C I' ⟨y, hyC⟩).hom (ψ m)
  rw [hν.orientationSheafStalkEquiv_eq k he y hx hyT hyC]
  apply (orientationLineCrossStalkEquiv k F I' ⟨y, hyC⟩).injective
  rw [orientationLineCrossStalkEquiv_apply, orientationLineCrossStalkEquiv_apply,
    he.orientationLineCross_map_orientationSheafStalkEquiv, LinearMap.lTensor_tmul]
  -- in dimension zero the cross product with `u` is the map of `d ↦ (0, d)`, up to the degree
  have hcross : orientationLineCross k F (y : C) (finrank ℝ E)
      ((baseChangeOrientationModuleEquivSelf F k).symm 1 ⊗ₜ β) =
      (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) R
        ({((0 : F), (y : C))} : Set (F × C))) (by rw [hF, zero_add]))).hom
        (localHomologyMap R ((ContinuousMap.const C (0 : F)).prodMk (ContinuousMap.id C))
          (fun _ h ↦ congrArg Prod.snd (mem_singleton_iff.1 h)) (finrank ℝ E) β) := by
    rw [← eqToHom_orientationLineCross_baseChangeOrientationModuleEquivSelf_symm_one_tmul k hF,
      ← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl, ConcreteCategory.id_apply]
  rw [hcross]
  -- it remains to see that the product chart isomorphism carries this class to the image of `m`
  suffices key : (he.localHomologyProductChartIso k y hx hyT).hom
      ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) R
        ({((0 : F), (y : C))} : Set (F × C))) (he.finrank_eq_add hx))).hom
        (localHomologyMap R ((ContinuousMap.const C (0 : F)).prodMk (ContinuousMap.id C))
          (fun _ h ↦ congrArg Prod.snd (mem_singleton_iff.1 h)) (finrank ℝ E) β)) =
      (orientationSheafInteriorStalkIso k T I ⟨y, hyT⟩).hom m by
    rw [← key, Iso.hom_inv_id_apply]
  -- the inclusion `T° → T` is injective on local homology at `y`
  have hval : localHomologyMap R (ContinuousMap.subtypeVal (I.interior T))
      (S := {(⟨y, hyT⟩ : I.interior T)}) (T := {(y : T)})
      (by rintro _ h; exact Subtype.ext h)
      (finrank ℝ E) = (orientationSheafInteriorStalkIso k T I ⟨y, hyT⟩).inv ≫
        (orientationSheafStalkIsoOfMemInterior k T I ⟨y, hyT⟩).hom := by
    rw [orientationSheafStalkIsoOfMemInterior_hom, Iso.inv_hom_id_assoc]
  have hinj := (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono
    ((orientationSheafInteriorStalkIso k T I ⟨y, hyT⟩).inv ≫
      (orientationSheafStalkIsoOfMemInterior k T I ⟨y, hyT⟩).hom))
  rw [← hval] at hinj
  refine hinj ?_
  -- both sides are the image of `m` in `Hₙ(T, T ∖ {y})`
  have hA := ConcreteCategory.congr_hom
    (he.localHomologyMap_prodMk_comp_localHomologyProductChartIso_hom k y hx hyT) β
  have hpb := ConcreteCategory.congr_hom
    (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
      k I' I (ContinuousMap.subtypeVal C) hC ⟨y, hyC⟩) m
  have : Subsingleton F := Module.finrank_zero_iff.1 hF
  rw [localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap R _
    hν.isOpen_of_subsingleton.isOpenEmbedding_subtypeVal] at hpb
  simp only [ConcreteCategory.comp_apply] at hA hpb
  rw [hA]
  refine hpb.trans ?_
  rw [hval, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  -- the two sides write the point `y` of `T°` differently: as the restriction of the inclusion
  -- to the interiors applied to `y`, and with its membership proof `hyT`
  rfl

end IsNormalCoordinate

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} (h : IsNormalCoordinate I I' ν C)

variable (k : Type w) [CommRing k]

/-- **The slice isomorphism when the normal space has dimension zero.** Let `C` be the slice of a
normal coordinate `ν : T → F` with `dim F = 0`, with `T` and `C` charted on the same space `E`
and `C` charted by `IsNormalCoordinate.chartedSpace`, so that the inclusion `C → T` is a local
homeomorphism
(`SymplecticGeometry.IsNormalCoordinate.isLocalHomeomorph_subtypeVal_of_finrank_eq_zero`).
Then `IsNormalCoordinate.sliceOrientationSheafIso` is the identification
`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit` of `Hom_k(k ⊗ o_F, -)` with the identity, given
by `TauCeti.baseChangeOrientationModuleIsoUnit : k ⊗ o_F ≅ k`, followed by
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the inclusion. -/
theorem sliceOrientationSheafIso_eq_of_finrank_eq_zero (hF : finrank ℝ F = 0) :
    letI := h.chartedSpace
    h.sliceOrientationSheafIso k =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).app _ ≪≫
        orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I (ContinuousMap.subtypeVal C)
          (h.isLocalHomeomorph_subtypeVal_of_finrank_eq_zero hF) := by
  let := h.chartedSpace
  have hC := h.isLocalHomeomorph_subtypeVal_of_finrank_eq_zero hF
  refine Iso.ext (orientationSheaf_hom_ext k C I' fun y ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  -- the right side on stalks evaluates the linear map `k ⊗ o_F → (orientationSheaf k T I)_y` read
  -- from `s` at the generator `u` of coordinate `1`
  rw [stalkFunctor_map_sliceOrientationSheafIso_hom, Iso.trans_hom, Iso.app_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply,
    TopCat.Presheaf.stalkFunctor_map_sheafComposeIhomIsoOfIsoUnit_hom_app_hom_apply,
    baseChangeOrientationModuleIsoUnit_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  -- the left side is the `n` with `Φ (f u) = u ⊗ n`, and in dimension zero `Φ m = u ⊗ ψ m`
  have key := Invertible.apply_linearMapEquivOfEquivTensor
    (h.orientationSheafStalkEquiv k (y : C) ((h.mem_interior_iff _).1 y.property) y.property)
    (((TopCat.Presheaf.stalkCompIso 𝕆ᵥ[k] F
        (X := TopCat.of C) (y : C)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)).presheaf).hom s ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
        (orientationSheaf k T I) (y : C)).inv).hom)
    ((baseChangeOrientationModuleEquivSelf F k).symm 1)
  rw [h.orientationSheafStalkEquiv_apply_of_finrank_eq_zero k hF] at key
  -- cancel `u ⊗ -` by the coordinate of `u` and `k ⊗ N ≅ N`
  have hn := congrArg (fun z ↦ TensorProduct.lid k _
    ((baseChangeOrientationModuleEquivSelf F k).toLinearMap.rTensor _ z)) key
  simp only [LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    TensorProduct.lid_tmul, one_smul] at hn
  rw [← hn]
  -- `exact`: the stalk isomorphism of the pullback and its inverse meet only after unfolding the
  -- composites of `ModuleCat`, which `rw` cannot do here
  exact congrArg (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
      (X := TopCat.of C) (y : C)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I (ContinuousMap.subtypeVal C)
          hC).hom.hom))
    (Iso.inv_hom_id_apply (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) (y : C)) _)

/-- **The slice isomorphism against a footprint that is the inclusion, in dimension zero.** Let
`C` be the slice of a normal coordinate `ν : T → F` with `F` a single point, with `T` and `C`
charted on the same space `E` and `C` charted by `IsNormalCoordinate.chartedSpace`, and let
`ψ : C → T` be a local homeomorphism equal to the inclusion `i` of `C`. Then
`IsNormalCoordinate.sliceOrientationSheafIso` followed by the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ψ` is

* the identification `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit` of
  `Hom_k(k ⊗ o_F, i^* o_T)` with `i^* o_T`, given by
  `TauCeti.baseChangeOrientationModuleIsoUnit : k ⊗ o_F ≅ k`,
* followed by the pullback along `i` of the inverse of `TopCat.Sheaf.pullbackIdIso` at `o_T`,
* followed by `TopCat.Sheaf.pullbackCompIsoOfEq` at `o_T`, for `i ≫ 𝟙 = ψ`.

No sign appears. -/
theorem sliceOrientationSheafIso_trans_symm_of_eq_subtypeVal [Subsingleton F] (ψ : C(C, T))
    (hψ : IsLocalHomeomorph ψ) (hψC : ψ = ContinuousMap.subtypeVal C) :
    letI := h.chartedSpace
    h.sliceOrientationSheafIso k ≪≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I ψ hψ).symm =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (baseChangeOrientationModuleIsoUnit F k)).app _ ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C))).mapIso
          ((TopCat.Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of T)).symm.app
            (orientationSheaf k T I)) ≪≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) (g := 𝟙 (TopCat.of T))
          (h := TopCat.ofHom ψ) (by rw [hψC, Category.comp_id])).app
          (orientationSheaf k T I) := by
  let := h.chartedSpace
  have hF : finrank ℝ F = 0 := finrank_zero_of_subsingleton
  have hC := h.isLocalHomeomorph_subtypeVal_of_finrank_eq_zero hF
  have hid : IsLocalHomeomorph (ContinuousMap.id T) := (Homeomorph.refl _).isLocalHomeomorph
  refine Iso.ext ?_
  rw [Iso.trans_hom, Iso.symm_hom, h.sliceOrientationSheafIso_eq_of_finrank_eq_zero k hF,
    Iso.trans_hom, Category.assoc,
    orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k _ _ _ _ (ContinuousMap.id _) _ hC
      hid hψ (by rw [hψC, ContinuousMap.id_comp]),
    orientationSheafPullbackIsoOfIsLocalHomeomorph_id]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, Iso.symm_hom,
    Functor.id_obj]

end IsNormalCoordinate

end SymplecticGeometry

end
