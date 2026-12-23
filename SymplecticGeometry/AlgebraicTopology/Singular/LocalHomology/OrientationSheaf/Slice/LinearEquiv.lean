/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.LinearEquiv

/-!
# The stalk isomorphism of a normal slice chart after a linear change of the normal factor

Let `e : T → F × H'` be a normal slice chart of `(ν, C)` (`SymplecticGeometry.IsNormalSliceChart`)
and `L : F ≃L[ℝ] F'` a continuous linear equivalence. Then `e` followed by `L × id` is a normal
slice chart `e'` of `(L ∘ ν, C)` (`SymplecticGeometry.IsNormalSliceChart.trans_prodCongr_refl`),
with the same charts of `C`. At a point `x` of `C` in the source of `e` and in the manifold
interiors of `T` and of `C`, this file compares what `e` and `e'` give:

* their product charts read the local homology of `T` at `x` alike, up to the map of local
  homology of `L × id : F × C → F' × C` and the change of degree `dim F + a = dim F' + a`
  (`IsNormalSliceChart.localHomologyMap_prodMap_comp_localHomologyProductChartIso_hom`);
* their stalk isomorphisms differ by `M ⊗ id`, where `M : k ⊗ o_F ≃ k ⊗ o_F'` is the base change of
  Tau Ceti's `LinearEquiv.orientationModuleEquiv` for `L`
  (`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv_trans_prodCongr_refl_apply`).

The stalk isomorphisms of the normal coordinates `ν` and `L ∘ ν` differ by `M ⊗ id` too, for any
charts of `C` (`IsNormalCoordinate.orientationSheafStalkEquiv_continuousLinearEquiv_comp_apply`),
since each is that of any of its normal slice charts at `x`.

The product chart of `e'` is that of `e` after `L⁻¹ × id`, which gives the first statement, as in
`SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso_hom_comp_localHomologyMap` for
an automorphism `L` together with a homeomorphism of `T`. The second follows from it and from the
naturality of the cross product with the orientation line in the linear factor
(`SymplecticGeometry.eqToHom_comp_localHomologyMap_prodMap_comp_orientationLineCross`), as
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_homeomorph_apply` follows from
the automorphism case.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the slices) and Definition A.6.2 (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Set Topology Manifold TopologicalSpace Module TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalSliceChart

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F' : Type w} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (he : IsNormalSliceChart I I' ν C e)
include he

variable (k : Type w) [CommRing k] [T1Space T]

/-- **The product charts of a normal slice chart before and after a linear change of the normal
factor.** For `L : F ≃L[ℝ] F'`, let `e'` be `e` followed by `L × id`, a normal slice chart of
`(L ∘ ν, C)` (`SymplecticGeometry.IsNormalSliceChart.trans_prodCongr_refl`). At a point `x` of `C`
in the source of `e` and in the manifold interior of `T`, the map of local homology of
`L × id : F × C → F' × C` at `(0, x)`, followed by the change of degree `dim F + a = dim F' + a`
and by the local homology isomorphism of the product chart of `e'`, is the local homology
isomorphism of the product chart of `e`. -/
theorem localHomologyMap_prodMap_comp_localHomologyProductChartIso_hom (L : F ≃L[ℝ] F') (x : C)
    (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T) :
    localHomologyMap (ModuleCat.of k k)
        ((ContinuousMap.ofClass (L : F →L[ℝ] F')).prodMap (ContinuousMap.id C))
        (Set.preimage_prodMap_singleton_subset
          (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) fun _ h ↦ h)
        (finrank ℝ F + finrank ℝ E') ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F'), x)} : Set (F' × C)))
        (congrArg (· + finrank ℝ E') L.toLinearEquiv.finrank_eq)) ≫
      ((he.trans_prodCongr_refl L.toHomeomorph (map_zero L)).localHomologyProductChartIso
        k x (by simpa using hx) hxT).hom =
    (he.localHomologyProductChartIso k x hx hxT).hom := by
  have hx' : (x : T) ∈ (e.trans
      (L.toHomeomorph.prodCongr (Homeomorph.refl H')).toOpenPartialHomeomorph).source := by
    simpa using hx
  have hmpre : (ContinuousMap.ofClass (L : F →L[ℝ] F')).prodMap (ContinuousMap.id C) ⁻¹'
      {((0 : F'), x)} ⊆ {((0 : F), x)} :=
    Set.preimage_prodMap_singleton_subset
      (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) fun _ h ↦ h
  set he' := he.trans_prodCongr_refl L.toHomeomorph (map_zero L)
  have : Nonempty C := ⟨x⟩
  have hsrc : ∀ p : F × C, p ∈ he.productChart.source → (L p.1, p.2) ∈ he'.productChart.source :=
    fun p hp ↦ by simpa [he'] using hp
  -- the map `W → W'` induced by `L × id`
  let m : C(he.productChart.source, he'.productChart.source) :=
    ⟨fun p ↦ ⟨(L (p : F × C).1, (p : F × C).2), hsrc _ p.property⟩, by fun_prop⟩
  have hm_apply : ∀ p, (m p).val = (L p.val.1, p.val.2) := fun _ ↦ rfl
  have hm : m ⁻¹' {⟨((0 : F'), x), he'.mk_zero_mem_productChart_source_iff.2 ⟨hx', hxT⟩⟩} ⊆
      {⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩} := fun p hp ↦
    Subtype.ext (hmpre (congrArg Subtype.val (mem_singleton_iff.1 hp)))
  rw [← cancel_epi ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      he.productChart.open_source.isOpenEmbedding_subtypeVal
      ⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩ _).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx))),
    Category.assoc, Category.assoc,
    he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom k x hx hxT,
    ← eqToHom_naturality_assoc (fun d ↦ localHomologyMap (ModuleCat.of k k)
      ((ContinuousMap.ofClass (L : F →L[ℝ] F')).prodMap (ContinuousMap.id C)) hmpre d)
      (he.finrank_eq_add hx),
    eqToHom_trans_assoc,
    localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_assoc (ModuleCat.of k k) _
      he'.productChart.open_source.isOpenEmbedding_subtypeVal _ _ (f := m) (fun _ ↦ rfl) hm,
    he'.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom,
    localHomologyMap_comp]
  exact localHomologyMap_congr _ (ContinuousMap.ext fun p ↦ Subtype.ext (by
    rw [ContinuousMap.comp_apply, coe_productChartInterior_apply,
      coe_productChartInterior_apply, hm_apply]
    simp)) _ _

variable [T2Space T] [ChartedSpace H' C]

/-- **The stalk isomorphism of a normal slice chart after a linear change of the normal factor.**
For `L : F ≃L[ℝ] F'`, let `e'` be `e` followed by `L × id`, a normal slice chart of `(L ∘ ν, C)`
(`SymplecticGeometry.IsNormalSliceChart.trans_prodCongr_refl`). At a point `x` of `C` in the
source of `e` and in the manifold interiors of `T` and of `C`, the stalk isomorphism of `e'` sends
`s` to the image of the stalk isomorphism of `e` at `s` under `M ⊗ id`, where
`M : k ⊗ o_F ≃ k ⊗ o_F'` is the base change to `k` of the identification of the orientation lines
along `L` (`LinearEquiv.orientationModuleEquiv`). -/
theorem orientationSheafStalkEquiv_trans_prodCongr_refl_apply (L : F ≃L[ℝ] F') (x : C)
    (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C)
    (s : (orientationSheaf k T I).presheaf.stalk (x : T)) :
    (he.trans_prodCongr_refl L.toHomeomorph (map_zero L)).orientationSheafStalkEquiv k x
        (by simpa using hx) hxT hxC s =
      (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).toLinearMap.rTensor _
        (he.orientationSheafStalkEquiv k x hx hxT hxC s) := by
  have hx' : (x : T) ∈ (e.trans
      (L.toHomeomorph.prodCongr (Homeomorph.refl H')).toOpenPartialHomeomorph).source := by
    simpa using hx
  set he' := he.trans_prodCongr_refl L.toHomeomorph (map_zero L)
  set a := finrank ℝ E'
  set M := (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).toLinearMap
  set σ := (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).hom.hom
  set z := he.orientationSheafStalkEquiv k x hx hxT hxC s
  set w := (orientationSheafInteriorStalkIso k T I ⟨x, hxT⟩).hom s
  -- the cross product, after the stalk isomorphism of `C` at `x`, is injective
  have hinj := (orientationLineCrossStalkEquiv k F' I' ⟨x, hxC⟩).injective
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_orientationLineCrossStalkEquiv] at hinj
  refine hinj ?_
  simp only [LinearMap.comp_apply]
  -- the inverse local homology isomorphisms of the two product charts differ by `L × id`
  have hb := ConcreteCategory.congr_hom
    (he.localHomologyMap_prodMap_comp_localHomologyProductChartIso_hom k L x hx hxT)
    ((he.localHomologyProductChartIso k x hx hxT).inv w)
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hb
  have hb' := congrArg (he'.localHomologyProductChartIso k x hx' hxT).inv.hom hb
  rw [Iso.hom_inv_id_apply] at hb'
  -- the cross product with the orientation line under `L × id`
  have hc := LinearMap.congr_fun (eqToHom_comp_localHomologyMap_prodMap_comp_orientationLineCross
    k L (ContinuousMap.id C) (y := x) (fun _ h ↦ h) a) (σ.lTensor _ z)
  rw [show localHomologyMap (ModuleCat.of k k) (ContinuousMap.id C) (S := {x}) (T := {x})
      (fun _ h ↦ h) a = 𝟙 _ from localHomologyMap_eq_id _ rfl _ _, ModuleCat.hom_id,
    ← LinearMap.rTensor_def, LinearMap.comp_apply, LinearMap.comp_apply] at hc
  rw [he'.orientationLineCross_map_orientationSheafStalkEquiv k x hx' hxT hxC, ← hb',
    ← he.orientationLineCross_map_orientationSheafStalkEquiv k x hx hxT hxC s,
    ← LinearMap.comp_apply (σ.lTensor _), LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  exact hc

end IsNormalSliceChart

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F' : Type w} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {ν : T → F} {C : Set T} [ChartedSpace H' C] (hν : IsNormalCoordinate I I' ν C)
include hν

variable (k : Type w) [CommRing k]

/-- **The stalk isomorphism of a normal coordinate after a linear isomorphism.** For
`L : F ≃L[ℝ] F'`, `L ∘ ν` is a normal coordinate of `C`
(`SymplecticGeometry.IsNormalCoordinate.continuousLinearEquiv_comp`). For any charts of `C`, at a
point `x` of `C` in the manifold interiors of `T` and of `C`, the stalk isomorphism of `L ∘ ν`
sends `s` to the image of the stalk isomorphism of `ν` at `s` under `M ⊗ id`, where
`M : k ⊗ o_F ≃ k ⊗ o_F'` is the base change to `k` of the identification of the orientation lines
along `L` (`LinearEquiv.orientationModuleEquiv`). -/
theorem orientationSheafStalkEquiv_continuousLinearEquiv_comp_apply (L : F ≃L[ℝ] F') (x : C)
    (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C)
    (s : (orientationSheaf k T I).presheaf.stalk (x : T)) :
    (hν.continuousLinearEquiv_comp L).orientationSheafStalkEquiv k x hxT hxC s =
      (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).toLinearMap.rTensor _
        (hν.orientationSheafStalkEquiv k x hxT hxC s) := by
  have he := hν.isNormalSliceChart_chart x
  rw [(hν.continuousLinearEquiv_comp L).orientationSheafStalkEquiv_eq k
      (he.trans_prodCongr_refl L.toHomeomorph (map_zero L)) x
      (by simpa using hν.mem_chart_source x),
    hν.orientationSheafStalkEquiv_eq k he x (hν.mem_chart_source x)]
  exact he.orientationSheafStalkEquiv_trans_prodCongr_refl_apply k L x _ hxT hxC s

end IsNormalCoordinate

end SymplecticGeometry

