/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.OrientationModule
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk

/-!
# The stalk isomorphism of a slice under maps linear in the normal coordinate

Let `ν : T → F` be a normal coordinate of the slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), and give `C` any charts on `H'`, such as
`SymplecticGeometry.IsNormalCoordinate.chartedSpace`. Let `φ : T ≃ₜ T` map `C` onto `C`, with
restriction `φ_C : C ≃ₜ C`, and let `L : F ≃L[ℝ] F` satisfy `ν (φ t) = L (ν t)`. At a point `x`
of the manifold interior of `C`, this file shows that the stalk isomorphism
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv`,
`(orientationSheaf k T I)_x ≃ (k ⊗ o_F) ⊗ (orientationSheaf k C I')_x`, carries the stalk
isomorphism of `φ` (`SymplecticGeometry.orientationSheafStalkIsoOfIsHomeomorph`) to the sign of
`det L` times the stalk isomorphism of `φ_C` on the second factor
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_homeomorph_apply_eq_sign_smul`),
that is, to the action of `L` on `k ⊗ o_F` (the base change of Tau Ceti's
`LinearEquiv.orientationModuleEquiv`) tensored with the stalk isomorphism of `φ_C`
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_homeomorph_apply`).

The proof reads both stalk isomorphisms through normal slice charts. For the normal slice chart
`e` at `φ x`, the chart `t ↦ (L⁻¹ (e (φ t)).1, (e (φ t)).2)` is a normal slice chart at `x`
(`SymplecticGeometry.IsNormalSliceChart.homeomorph_trans`), so either can be used
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_eq`). Followed by `φ`, its
product chart is the product chart of `e` after `L × φ_C`
(`SymplecticGeometry.IsNormalSliceChart.apply_productChart_homeomorph_trans`), so `φ` on the
local homology of `T°` is `L × φ_C` on that of `F × C`, read through the two product charts
(`SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso_hom_comp_localHomologyMap`).
The cross product with the orientation line carries `L × φ_C` to the sign of `det L` times `φ_C`
(`SymplecticGeometry.localHomologyMap_prodMap_comp_orientationLineCross`), and the stalk
isomorphisms of `φ` and `φ_C` are their maps of local homology
(`orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom` and
`orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom`).
The argument is the stalk form, with coefficients in `k`, of the one by which Tau Ceti's
`TauCeti.localHomologyMap_uliftInt_eq_sign_det_mul_smul_of_slice` compares the action of `φ` on
the integral local homology of `T` at a fixed point with that of `φ_C`.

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
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (he : IsNormalSliceChart I I' ν C e)
include he

variable (k : Type w) [CommRing k] [T1Space T]

/-- **The product charts of a normal slice chart and of its transport along `φ`.** Let `φ : T ≃ₜ T`
map `C` onto `C` and move the normal coordinate by `L : F ≃L[ℝ] F`, let `φ_C : C → C` and
`r : T° → T°` be the restrictions of `φ`, and let `e'` be the normal slice chart
`SymplecticGeometry.IsNormalSliceChart.homeomorph_trans` that `e` gives along `φ`. At a point `x`
of `C` with `φ x` in the source of `e`, the local homology isomorphism of the product chart of `e'`
at `x`, followed by the map of `r`, is the map of `L × φ_C : F × C → F × C` followed by the
local homology isomorphism of the product chart of `e` at `φ x`. -/
theorem localHomologyProductChartIso_hom_comp_localHomologyMap (φ : T ≃ₜ T) (L : F ≃L[ℝ] F)
    (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (hint : ∀ y, φ y ∈ I.interior T ↔ y ∈ I.interior T)
    (hν : ∀ y, ν (φ y) = L (ν y)) (φC : C(C, C)) (hφC : ∀ c, (φC c : T) = φ c)
    (r : C(I.interior T, I.interior T)) (hr : ∀ y, (r y : T) = φ y)
    (x : C) (hx : (φC x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T)
    (hx' : (x : T) ∈ (φ.toOpenPartialHomeomorph.trans
      (e.trans
        (L.toHomeomorph.symm.prodCongr (Homeomorph.refl H')).toOpenPartialHomeomorph)).source)
    (hφxT : (φC x : T) ∈ I.interior T)
    (hrpre : r ⁻¹' {⟨φC x, hφxT⟩} ⊆ {⟨x, hxT⟩}) (hφCpre : φC ⁻¹' {φC x} ⊆ {x}) :
    ((he.homeomorph_trans φ L.toHomeomorph (map_zero L) hC hint hν).localHomologyProductChartIso
        k x hx' hxT).hom ≫
      localHomologyMap (ModuleCat.of k k) r hrpre (finrank ℝ E) =
    localHomologyMap (ModuleCat.of k k) ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap φC)
        (Set.preimage_prodMap_singleton_subset
          (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) hφCpre)
        (finrank ℝ F + finrank ℝ E') ≫
      (he.localHomologyProductChartIso k (φC x) hx hφxT).hom := by
  have hmpre : (ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap φC ⁻¹' {((0 : F), φC x)} ⊆
      {((0 : F), x)} :=
    Set.preimage_prodMap_singleton_subset
      (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) hφCpre
  set he' := he.homeomorph_trans φ L.toHomeomorph (map_zero L) hC hint hν
  have : Nonempty C := ⟨x⟩
  have hsrc := fun p ↦ he.mem_productChart_source_homeomorph_trans φ L.toHomeomorph (map_zero L)
    hC hint hν φC hφC (p := p)
  -- the map `W' → W` induced by `L × φ_C`
  let m : C(he'.productChart.source, he.productChart.source) :=
    ⟨fun p ↦ ⟨(L (p : F × C).1, φC (p : F × C).2), (hsrc _).1 p.property⟩, by fun_prop⟩
  have hm : m ⁻¹' {⟨((0 : F), φC x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hφxT⟩⟩} ⊆
      {⟨((0 : F), x), he'.mk_zero_mem_productChart_source_iff.2 ⟨hx', hxT⟩⟩} := fun p hp ↦
    Subtype.ext (hmpre (congrArg Subtype.val (mem_singleton_iff.1 hp)))
  rw [← cancel_epi ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      he'.productChart.open_source.isOpenEmbedding_subtypeVal
      ⟨((0 : F), x), he'.mk_zero_mem_productChart_source_iff.2 ⟨hx', hxT⟩⟩ _).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he'.finrank_eq_add hx'))),
    Category.assoc, Category.assoc,
    reassoc_of% (he'.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom
      k x hx' hxT),
    localHomologyMap_comp,
    ← eqToHom_naturality_assoc (fun d ↦ localHomologyMap (ModuleCat.of k k)
      ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap φC) hmpre d) (he'.finrank_eq_add hx'),
    localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_assoc (ModuleCat.of k k) _
      he.productChart.open_source.isOpenEmbedding_subtypeVal _ _ (f := m) (fun _ ↦ rfl) hm,
    he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom,
    localHomologyMap_comp]
  exact localHomologyMap_congr _ (ContinuousMap.ext fun p ↦ Subtype.ext (by
    simp [hr, m, hφC])) _ _

end IsNormalSliceChart

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} [ChartedSpace H' C] (h : IsNormalCoordinate I I' ν C)
include h

variable (k : Type w) [CommRing k]

/-- **The stalk isomorphism of a slice under a map linear in the normal coordinate.** Let
`φ : T ≃ₜ T` map `C` onto `C`, with restriction `φ_C : C ≃ₜ C`, and let `L : F ≃L[ℝ] F` satisfy
`ν (φ t) = L (ν t)`. At a point `x` of the manifold interior of `C`, the stalk isomorphism
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` at `φ x` sends the image of `s`
under the stalk isomorphism of `φ` to the sign of `det L` times the image, under the stalk
isomorphism of `φ_C` on the second factor, of the stalk isomorphism at `x` of `s`. -/
theorem orientationSheafStalkEquiv_homeomorph_apply_eq_sign_smul
    (φ : T ≃ₜ T) (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (L : F ≃L[ℝ] F) (hν : ∀ y, ν (φ y) = L (ν y))
    (x : C) (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C)
    (s : (orientationSheaf k T I).presheaf.stalk (x : T)) :
    h.orientationSheafStalkEquiv k (φ.subtype (fun y ↦ (hC y).symm) x)
        ((φ.isLocalHomeomorph.mem_modelWithCorners_interior_iff I I rfl _).2 hxT)
        (((φ.subtype (fun y ↦ (hC y).symm)).isLocalHomeomorph.mem_modelWithCorners_interior_iff
          I' I' rfl _).2 hxC)
        ((orientationSheafStalkIsoOfIsHomeomorph k I I φ.toContinuousMap φ.isHomeomorph x).hom s) =
      (SignType.sign (L : F →L[ℝ] F).det : ℤ) •
        TensorProduct.map LinearMap.id
          (orientationSheafStalkIsoOfIsHomeomorph k I' I'
            (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap (Homeomorph.isHomeomorph _) x).hom.hom
          (h.orientationSheafStalkEquiv k x hxT hxC s) := by
  set φC := φ.subtype (fun y ↦ (hC y).symm)
  have hφC : ∀ c, (φC c : T) = φ c := fun _ ↦ rfl
  have hint : ∀ y, φ y ∈ I.interior T ↔ y ∈ I.interior T :=
    φ.isLocalHomeomorph.mem_modelWithCorners_interior_iff I I rfl
  have hφxT : (φC x : T) ∈ I.interior T := (hint x).2 hxT
  have hφxC : φC x ∈ I'.interior C :=
    (φC.isLocalHomeomorph.mem_modelWithCorners_interior_iff I' I' rfl _).2 hxC
  set e := h.chart (φC x)
  have he := h.isNormalSliceChart_chart (φC x)
  have hx : (φC x : T) ∈ e.source := h.mem_chart_source _
  have he' := he.homeomorph_trans φ L.toHomeomorph (map_zero L) hC hint hν
  have hx' : (x : T) ∈ (φ.toOpenPartialHomeomorph.trans
      (e.trans
        (L.toHomeomorph.symm.prodCongr (Homeomorph.refl H')).toOpenPartialHomeomorph)).source := by
    simpa using (show φ x ∈ e.source from hx)
  rw [h.orientationSheafStalkEquiv_eq k he' x hx' hxT hxC,
    h.orientationSheafStalkEquiv_eq k he (φC x) hx hφxT hφxC]
  set a := finrank ℝ E'
  set z := he'.orientationSheafStalkEquiv k x hx' hxT hxC s
  set r := (φ.isHomeomorph.homeomorph φ.toContinuousMap).restrictModelWithCornersInterior I I rfl
  have hr : ∀ y, (r y : T) = φ y := fun _ ↦ rfl
  have hrpre : r.toContinuousMap ⁻¹' {⟨φC x, hφxT⟩} ⊆ {⟨x, hxT⟩} :=
    r.preimage_singleton_subset_of_apply_eq rfl
  have hφCpre : φC.toContinuousMap ⁻¹' {φC x} ⊆ {x} :=
    φC.preimage_singleton_subset_of_apply_eq rfl
  have hmpre : (ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap φC.toContinuousMap ⁻¹'
      {((0 : F), φC x)} ⊆ {((0 : F), x)} :=
    Set.preimage_prodMap_singleton_subset
      (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) hφCpre
  -- the cross product, after the stalk isomorphism of `C` at a point, is injective
  set Φ := orientationLineCross k F (φC x) a ∘ₗ TensorProduct.map LinearMap.id
    (orientationSheafStalkIsoOfMemInterior k C I' ⟨φC x, hφxC⟩).hom.hom
  have hinj : Function.Injective Φ := by
    have hΦ : ((TensorProduct.congr (LinearEquiv.refl k (k ⊗[ℤ] orientationModule F))
        (orientationSheafStalkIsoOfMemInterior k C I' ⟨φC x, hφxC⟩).toLinearEquiv).trans
        (orientationLineCrossEquiv k F (φC x) a)).toLinearMap = Φ :=
      TensorProduct.ext' fun u v ↦ by
        simp [Φ, TensorProduct.congr_tmul, coe_orientationLineCrossEquiv]
    rw [← hΦ]
    exact LinearEquiv.injective _
  refine hinj ?_
  simp only [Φ, LinearMap.comp_apply]
  -- the stalk isomorphism of `φ` on `T` is the map of local homology of `φ` on `T°`; the point
  -- `r x` of `T°` is `⟨φ x, _⟩` only by unfolding `restrictModelWithCornersInterior`, so the
  -- general lemma is applied by a term
  have hT : (orientationSheafInteriorStalkIso k T I ⟨φC x, hφxT⟩).hom
      ((orientationSheafStalkIsoOfIsHomeomorph k I I φ.toContinuousMap φ.isHomeomorph x).hom s) =
      localHomologyMap (ModuleCat.of k k) r.toContinuousMap hrpre (finrank ℝ E)
        ((orientationSheafInteriorStalkIso k T I ⟨x, hxT⟩).hom s) :=
    ConcreteCategory.congr_hom
      (orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom k I I
        φ.toContinuousMap φ.isHomeomorph ⟨x, hxT⟩) s
  -- the product charts of `e'` and `e` differ by `L × φ_C`
  have hb := he.localHomologyProductChartIso_hom_comp_localHomologyMap k φ L hC hint hν
    φC.toContinuousMap hφC r.toContinuousMap hr x hx hxT hx' hφxT hrpre hφCpre
  have hb' : ∀ w, (he.localHomologyProductChartIso k (φC x) hx hφxT).inv
      (localHomologyMap (ModuleCat.of k k) r.toContinuousMap hrpre (finrank ℝ E) w) =
      localHomologyMap (ModuleCat.of k k)
        ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap φC.toContinuousMap) hmpre
        (finrank ℝ F + a)
        ((he'.localHomologyProductChartIso k x hx' hxT).inv w) := by
    intro w
    have hbw := ConcreteCategory.congr_hom hb ((he'.localHomologyProductChartIso k x hx' hxT).inv w)
    simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hbw
    -- `exact`: `hbw` is stated at the point `φC.toContinuousMap x`, which is `φC x` only by
    -- unfolding the coercion
    exact (congrArg (he.localHomologyProductChartIso k (φC x) hx hφxT).inv.hom hbw).trans
      (Iso.hom_inv_id_apply _ _)
  -- the cross product with the orientation line under `L × φ_C`
  have hc := LinearMap.congr_fun (localHomologyMap_prodMap_comp_orientationLineCross k F L
    φC.toContinuousMap hφCpre a)
  -- the stalk isomorphism of `φ_C` on `C` is the map of local homology of `φ_C`
  have hd :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom k I'
      I' φC.toContinuousMap φC.isHomeomorph ⟨x, hxC⟩ _ rfl hφxC
  rw [eqToHom_refl, Category.id_comp] at hd
  have hz : ∀ w, (localHomologyMap (ModuleCat.of k k) φC.toContinuousMap hφCpre a).hom.lTensor
      (k ⊗[ℤ] orientationModule F)
      (TensorProduct.map LinearMap.id
        (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).hom.hom w) =
      TensorProduct.map LinearMap.id
        (orientationSheafStalkIsoOfMemInterior k C I' ⟨φC x, hφxC⟩).hom.hom
        (TensorProduct.map LinearMap.id
          (orientationSheafStalkIsoOfIsHomeomorph k I' I' φC.toContinuousMap
            φC.isHomeomorph x).hom.hom w) := by
    intro w
    have hlin : ((localHomologyMap (ModuleCat.of k k) φC.toContinuousMap hφCpre a).hom.lTensor
      (k ⊗[ℤ] orientationModule F)).comp (TensorProduct.map LinearMap.id
        (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).hom.hom) =
        (TensorProduct.map LinearMap.id
          (orientationSheafStalkIsoOfMemInterior k C I' ⟨φC x, hφxC⟩).hom.hom).comp
          (TensorProduct.map LinearMap.id
            (orientationSheafStalkIsoOfIsHomeomorph k I' I' φC.toContinuousMap
              φC.isHomeomorph x).hom.hom) := TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
      LinearMap.id_apply]
      exact congrArg (u ⊗ₜ ·) (ConcreteCategory.congr_hom hd v).symm
    exact LinearMap.congr_fun hlin w
  calc orientationLineCross k F (φC x) a
        (TensorProduct.map LinearMap.id
          (orientationSheafStalkIsoOfMemInterior k C I' ⟨φC x, hφxC⟩).hom.hom
          (he.orientationSheafStalkEquiv k (φC x) hx hφxT hφxC
            ((orientationSheafStalkIsoOfIsHomeomorph k I I φ.toContinuousMap φ.isHomeomorph x).hom
              s)))
      _ = (he.localHomologyProductChartIso k (φC x) hx hφxT).inv
          ((orientationSheafInteriorStalkIso k T I ⟨φC x, hφxT⟩).hom
            ((orientationSheafStalkIsoOfIsHomeomorph k I I φ.toContinuousMap φ.isHomeomorph x).hom
              s)) :=
        he.orientationLineCross_map_orientationSheafStalkEquiv k (φC x) hx hφxT hφxC _
      _ = localHomologyMap (ModuleCat.of k k)
          ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap φC.toContinuousMap) hmpre
          (finrank ℝ F + a)
          ((he'.localHomologyProductChartIso k x hx' hxT).inv
            ((orientationSheafInteriorStalkIso k T I ⟨x, hxT⟩).hom s)) := by
        rw [hT, hb']
      _ = localHomologyMap (ModuleCat.of k k)
          ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap φC.toContinuousMap) hmpre
          (finrank ℝ F + a)
          (orientationLineCross k F x a (TensorProduct.map LinearMap.id
            (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).hom.hom z)) := by
        rw [he'.orientationLineCross_map_orientationSheafStalkEquiv k x hx' hxT hxC]
      _ = (SignType.sign (L : F →L[ℝ] F).det : ℤ) • orientationLineCross k F (φC x) a
          ((localHomologyMap (ModuleCat.of k k) φC.toContinuousMap hφCpre a).hom.lTensor
            (k ⊗[ℤ] orientationModule F) (TensorProduct.map LinearMap.id
              (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).hom.hom z)) := hc _
      _ = _ := by
        rw [hz]
        -- `exact`: the composite applied to `w` is the composite of the two maps only by unfolding
        exact (map_zsmul (orientationLineCross k F (φC x) a ∘ₗ TensorProduct.map LinearMap.id
          (orientationSheafStalkIsoOfMemInterior k C I' ⟨φC x, hφxC⟩).hom.hom) _ _).symm

/-- **The stalk isomorphism of a slice under a map linear in the normal coordinate**, with the
action of `L` on the orientation line: as
`orientationSheafStalkEquiv_homeomorph_apply_eq_sign_smul`, with the sign of
`det L` written as the base change to `k` of Tau Ceti's `LinearEquiv.orientationModuleEquiv` for
`L`, the identification `o_F ≃ o_F` along `L`. -/
theorem orientationSheafStalkEquiv_homeomorph_apply
    (φ : T ≃ₜ T) (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (L : F ≃L[ℝ] F) (hν : ∀ y, ν (φ y) = L (ν y))
    (x : C) (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C)
    (s : (orientationSheaf k T I).presheaf.stalk (x : T)) :
    h.orientationSheafStalkEquiv k (φ.subtype (fun y ↦ (hC y).symm) x)
        ((φ.isLocalHomeomorph.mem_modelWithCorners_interior_iff I I rfl _).2 hxT)
        (((φ.subtype (fun y ↦ (hC y).symm)).isLocalHomeomorph.mem_modelWithCorners_interior_iff
          I' I' rfl _).2 hxC)
        ((orientationSheafStalkIsoOfIsHomeomorph k I I φ.toContinuousMap φ.isHomeomorph x).hom s) =
      TensorProduct.map (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).toLinearMap
        (orientationSheafStalkIsoOfIsHomeomorph k I' I'
          (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap (Homeomorph.isHomeomorph _) x).hom.hom
        (h.orientationSheafStalkEquiv k x hxT hxC s) := by
  have hbc : (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).toLinearMap =
      (SignType.sign (L : F →L[ℝ] F).det : ℤ) • LinearMap.id := by
    have hdet : LinearMap.det (L.toLinearEquiv : F →ₗ[ℝ] F) = (L : F →L[ℝ] F).det := rfl
    refine LinearMap.ext fun w ↦ ?_
    induction w using TensorProduct.inductionOn with
    | tmul a u =>
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
        LinearEquiv.orientationModuleEquiv_apply_eq_sign_det_smul, hdet, LinearMap.smul_apply,
        LinearMap.id_apply]
      exact map_zsmul (TensorProduct.mk ℤ k (orientationModule F) a) _ u
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  refine (h.orientationSheafStalkEquiv_homeomorph_apply_eq_sign_smul k φ hC L
    hν x hxT hxC s).trans ?_
  set g := (orientationSheafStalkIsoOfIsHomeomorph k I' I'
    (φ.subtype (fun y ↦ (hC y).symm)).toContinuousMap (Homeomorph.isHomeomorph _) x).hom.hom
  have hmap : TensorProduct.map
      (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).toLinearMap g =
      (SignType.sign (L : F →L[ℝ] F).det : ℤ) • TensorProduct.map LinearMap.id g :=
    TensorProduct.ext' fun w v ↦ by
      rw [TensorProduct.map_tmul, hbc, LinearMap.smul_apply, LinearMap.smul_apply,
        TensorProduct.map_tmul, LinearMap.id_apply]
      exact map_zsmul ((TensorProduct.mk k _ _).flip (g v)) _ w
  exact (LinearMap.congr_fun hmap _).symm

end IsNormalCoordinate

end SymplecticGeometry

end
