/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalCoordinate
public import SymplecticGeometry.Topology.IsLocalHomeomorph
public import TauCeti.Topology.IsLocalHomeomorph.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The stalk isomorphism of a slice under a local homeomorphism

Let `f : T' → T` be a local homeomorphism of spaces charted with corners on the same model space
`E`, let `ν : T → F` be a normal coordinate of the slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), and let `ν ∘ f` be a normal coordinate of
`C' = f⁻¹(C)` (as `SymplecticGeometry.IsNormalCoordinate.comp` shows it is), the slices being
charted on the same `H'`. Write `f_C : C' → C` for the restriction of `f`. At a point `x` of `C'`
in the manifold interiors of `T'` and of `C'`, this file shows that the stalk isomorphisms
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv`,
`(orientationSheaf k T I)_(f x) ≃ (k ⊗ o_F) ⊗ (orientationSheaf k C I')_(f x)` and its analogue
for `ν ∘ f` at `x`, correspond under the stalk maps of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `f` and for `f_C`, read
through `TopCat.Sheaf.stalkPullbackIso`, with the identity on `k ⊗ o_F`
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_pullback`).

The proof reads both stalk isomorphisms through normal slice charts. If `g : T' → T` is an open
partial homeomorphism that agrees with `f` near `x` and `e` is a normal slice chart at `f x`, then
`g.trans e` is a normal slice chart at `x` (`SymplecticGeometry.IsNormalSliceChart.trans`). Its
product chart, followed by `f`, is the product chart of `e` after `id × f_C`, so the local
homology isomorphism of the restriction of `f` to the interiors is that of `id × f_C`, read
through the two product charts, by
`IsNormalSliceChart.localHomologyProductChartIso_hom_comp_localHomologyIsoOfIsLocalHomeomorph_hom`.
The cross product with the orientation line carries the local homology isomorphism of `f_C` to
that of `id × f_C`
(`SymplecticGeometry.localHomologyIsoOfIsLocalHomeomorph_prodMap_orientationLineCross`),
and the stalk maps of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` are the
inverses of local homology isomorphisms
(`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk` and its form for
`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`). The argument follows the one for
homeomorphisms in `Slice/Equivariant.lean`
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_homeomorph_apply`), with local
homology isomorphisms of local homeomorphisms in place of maps of local homology.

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
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T1Space T]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E H₀}
  {T' : Type w} [TopologicalSpace T'] [ChartedSpace H₀ T'] [T1Space T']
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (he : IsNormalSliceChart I I' ν C e)
include he

variable (k : Type w) [CommRing k]

/-- **The product charts of a normal slice chart and of its pullback along a local
homeomorphism.** Let `f : T' → T` be a local homeomorphism, `g` an open partial homeomorphism
that agrees with `f` on its source, and suppose that `g.trans e` is a normal slice chart of
`(ν ∘ f, f⁻¹(C))` (`SymplecticGeometry.IsNormalSliceChart.trans`). At a point `x` of `f⁻¹(C)` in
the source of `g.trans e` and in the manifold interior of `T'`, the local homology isomorphism of
the product chart of `g.trans e` at `x`, followed by the local homology isomorphism of the
restriction `T'° → T°` of `f`, is the local homology isomorphism of `id × f_C` at `(0, x)`,
`f_C : f⁻¹(C) → C` the restriction of `f`, followed by the local homology isomorphism of the
product chart of `e` at `f x`. -/
theorem localHomologyProductChartIso_hom_comp_localHomologyIsoOfIsLocalHomeomorph_hom
    {f : C(T', T)} (hf : IsLocalHomeomorph f) (g : OpenPartialHomeomorph T' T)
    (hfg : ∀ y ∈ g.source, f y = g y)
    (he' : IsNormalSliceChart I₀ I' (ν ∘ f) (f ⁻¹' C) (g.trans e))
    (x : f ⁻¹' C) (hx' : (x : T') ∈ (g.trans e).source) (hxT' : (x : T') ∈ I₀.interior T')
    (hx : ((C.restrictPreimage f x : C) : T) ∈ e.source)
    (hxT : ((C.restrictPreimage f x : C) : T) ∈ I.interior T) :
    (he'.localHomologyProductChartIso k x hx' hxT').hom ≫
      (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (hf.isLocalHomeomorph_restrictModelWithCornersInterior I₀ I rfl) ⟨x, hxT'⟩
        (finrank ℝ E)).hom =
    (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (IsLocalHomeomorph.prodMap (f := (id : F → F)) IsOpenEmbedding.id.isLocalHomeomorph
          (hf.restrictPreimage C)) ((0 : F), x) (finrank ℝ F + finrank ℝ E')).hom ≫
      (he.localHomologyProductChartIso k (C.restrictPreimage f x) hx hxT).hom := by
  have : Nonempty C := ⟨C.restrictPreimage f x⟩
  have : Nonempty (f ⁻¹' C) := ⟨x⟩
  set R := ModuleCat.of k k
  set r := hf.restrictModelWithCornersInterior I₀ I rfl
  have hr := hf.isLocalHomeomorph_restrictModelWithCornersInterior I₀ I rfl
  -- the product chart of `g.trans e` lands in the source of `g`, and `f` carries it to the
  -- product chart of `e` after `id × f_C`
  have hsrc : ∀ p ∈ he'.productChart.source, (he'.productChart p) ∈ g.source ∧
      (p.1, C.restrictPreimage f p.2) ∈ he.productChart.source ∧
      f (he'.productChart p) = he.productChart (p.1, C.restrictPreimage f p.2) := by
    intro p hp
    rw [mem_productChart_source_iff] at hp
    obtain ⟨⟨⟨hpg, hpe⟩, hpT⟩, ⟨hpt, hpgt⟩⟩ := hp
    simp only [mem_preimage,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply] at hpgt hpt hpe
    have hfp : f (p.2 : T') = g p.2 := hfg _ hpg
    have hq : (p.1, (e (g p.2)).2) ∈ e.target := hpt
    refine ⟨?_, ?_, ?_⟩
    · rw [productChart_apply, OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply]
      exact g.map_target hpgt
    · rw [mem_productChart_source_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [hfp] using hpe
      · exact (hf.mem_modelWithCorners_interior_iff I₀ I rfl _).2 hpT
      · simpa [hfp] using hq
    · rw [productChart_apply, productChart_apply, OpenPartialHomeomorph.coe_trans_symm,
        OpenPartialHomeomorph.coe_trans, Function.comp_apply, Function.comp_apply,
        hfg _ (g.map_target hpgt), g.right_inv hpgt]
      simp [hfp]
  have hj := he'.isOpenEmbedding_productChartInterior
  have p0mem := he'.mk_zero_mem_productChart_source_iff.2 ⟨hx', hxT'⟩
  have q0mem := he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩
  -- the map `W' → W` induced by `id × f_C`
  let a : C(he'.productChart.source, he.productChart.source) :=
    ⟨fun p ↦ ⟨((p : F × f ⁻¹' C).1, C.restrictPreimage f (p : F × f ⁻¹' C).2),
      (hsrc p p.property).2.1⟩, by fun_prop⟩
  have hja : ∀ p, (r (he'.productChartInterior p) : T) = he.productChartInterior (a p) := fun p ↦
    -- `r` and `a` are `f` and `id × f_C` by definition
    (congrArg f (he'.coe_productChartInterior_apply p)).trans
      ((hsrc p p.property).2.2.trans (he.coe_productChartInterior_apply (a p)).symm)
  have hinj : Function.Injective (Prod.map (id : F → F) (C.restrictPreimage f) ∘
      (Subtype.val : he'.productChart.source → F × f ⁻¹' C)) := by
    intro p q hpq
    have h1 : a p = a q := Subtype.ext hpq
    have h2 : he'.productChart p = he'.productChart q := by
      refine g.injOn (hsrc p p.property).1 (hsrc q q.property).1 ?_
      rw [← hfg _ (hsrc p p.property).1, ← hfg _ (hsrc q q.property).1,
        (hsrc p p.property).2.2, (hsrc q q.property).2.2]
      exact congrArg (fun z : he.productChart.source ↦ he.productChart (z : F × C)) h1
    exact hj.injective (Subtype.ext (by
      rw [coe_productChartInterior_apply, coe_productChartInterior_apply]
      exact h2))
  have hprod := IsLocalHomeomorph.prodMap (f := (id : F → F))
    IsOpenEmbedding.id.isLocalHomeomorph (hf.restrictPreimage C)
  have hva : IsOpenEmbedding (Prod.map (id : F → F) (C.restrictPreimage f) ∘
      (Subtype.val : he'.productChart.source → F × f ⁻¹' C)) :=
    (hprod.comp he'.productChart.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      ).isOpenEmbedding_of_injective hinj
  have hapre : a ⁻¹' {⟨((0 : F), C.restrictPreimage f x), q0mem⟩} ⊆ {⟨((0 : F), x), p0mem⟩} :=
    fun p hp ↦ hinj (congrArg Subtype.val (mem_singleton_iff.1 hp))
  -- the open set of `T'°` on which `r` is injective
  set S : Set (I₀.interior T') := Subtype.val ⁻¹' g.source
  have hS : IsOpen S := g.open_source.preimage continuous_subtypeVal
  have hxS : (⟨x, hxT'⟩ : I₀.interior T') ∈ S := hx'.1
  have hrS : IsOpenEmbedding (r ∘ (Subtype.val : S → I₀.interior T')) :=
    (hr.comp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      fun p q hpq ↦ Subtype.ext (Subtype.ext (g.injOn p.property q.property (by
        rw [← hfg _ p.property, ← hfg _ q.property]; exact congrArg Subtype.val hpq)))
  let jS : C(he'.productChart.source, S) := ⟨fun p ↦ ⟨he'.productChartInterior p, by
    simpa only [S, mem_preimage, coe_productChartInterior_apply] using (hsrc p p.property).1⟩,
    by fun_prop⟩
  have hjSpre : jS ⁻¹' {⟨⟨x, hxT'⟩, hxS⟩} ⊆ {⟨((0 : F), x), p0mem⟩} := fun p hp ↦
    he'.productChartInterior_preimage_singleton hx' hxT'
      (congrArg Subtype.val (mem_singleton_iff.1 hp))
  -- both sides are the map of local homology of the product chart of `e` after `id × f_C`
  have hRHS : (localHomologyIsoOfIsOpenEmbedding R hva ⟨((0 : F), x), p0mem⟩ (finrank ℝ E)).hom =
      localHomologyMap R a hapre (finrank ℝ E) ≫ (localHomologyIsoOfIsOpenEmbedding R
        he.productChart.open_source.isOpenEmbedding_subtypeVal
        ⟨((0 : F), C.restrictPreimage f x), q0mem⟩ (finrank ℝ E)).hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal, localHomologyMap_comp,
      localHomologyIsoOfIsOpenEmbedding_hom]
    exact localHomologyMap_congr _ (ContinuousMap.ext fun _ ↦ rfl) _ _
  have hLHS : localHomologyMap R he'.productChartInterior
        (he'.productChartInterior_preimage_singleton hx' hxT')
        (finrank ℝ E) ≫
      (localHomologyIsoOfIsOpenEmbedding R hS.isOpenEmbedding_subtypeVal ⟨⟨x, hxT'⟩, hxS⟩
        (finrank ℝ E)).inv ≫
      (localHomologyIsoOfIsOpenEmbedding R hrS ⟨⟨x, hxT'⟩, hxS⟩ (finrank ℝ E)).hom =
      localHomologyMap R a hapre (finrank ℝ E) ≫ localHomologyMap R he.productChartInterior
        (T := {r ⟨x, hxT'⟩}) (he.productChartInterior_preimage_singleton hx hxT)
        (finrank ℝ E) := by
    have hjS : localHomologyMap R he'.productChartInterior
        (he'.productChartInterior_preimage_singleton hx' hxT')
        (finrank ℝ E) = localHomologyMap R jS hjSpre (finrank ℝ E) ≫
          (localHomologyIsoOfIsOpenEmbedding R hS.isOpenEmbedding_subtypeVal ⟨⟨x, hxT'⟩, hxS⟩
            (finrank ℝ E)).hom := by
      rw [localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal, localHomologyMap_comp]
      exact localHomologyMap_congr _ (ContinuousMap.ext fun _ ↦ rfl) _ _
    rw [hjS, Category.assoc, Iso.hom_inv_id_assoc, localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_comp]
    exact (localHomologyMap_congr _ (ContinuousMap.ext fun p ↦ Subtype.ext (hja p)) _ _).trans
      (localHomologyMap_comp R (j := a) he.productChartInterior _ _ _).symm
  have hdeg := he'.finrank_eq_add hx'
  have h1 : (he'.localHomologyProductChartIso k x hx' hxT').hom ≫
      (localHomologyIsoOfIsLocalHomeomorph R hr ⟨x, hxT'⟩ (finrank ℝ E)).hom =
      eqToHom (congrArg (localHomology R ({((0 : F), x)} : Set (F × f ⁻¹' C))) hdeg.symm) ≫
        (localHomologyIsoOfIsOpenEmbedding R
          he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), p0mem⟩
          (finrank ℝ E)).inv ≫
        localHomologyMap R a hapre (finrank ℝ E) ≫ localHomologyMap R he.productChartInterior
          (T := {r ⟨x, hxT'⟩}) (he.productChartInterior_preimage_singleton hx hxT)
          (finrank ℝ E) := by
    refine (cancel_epi ((localHomologyIsoOfIsOpenEmbedding R
      he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), p0mem⟩
        (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology R ({((0 : F), x)} : Set (F × f ⁻¹' C))) hdeg))).1 ?_
    rw [Category.assoc, Category.assoc,
      reassoc_of% (he'.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom
        k x hx' hxT'), eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id_assoc, localHomologyIsoOfIsLocalHomeomorph_eq_symm_trans R hr hS hrS hxS,
      Iso.trans_hom, Iso.symm_hom, hLHS]
  have h2 : (localHomologyIsoOfIsLocalHomeomorph R hprod ((0 : F), x)
        (finrank ℝ F + finrank ℝ E')).hom ≫
      (he.localHomologyProductChartIso k (C.restrictPreimage f x) hx hxT).hom =
      eqToHom (congrArg (localHomology R ({((0 : F), x)} : Set (F × f ⁻¹' C))) hdeg.symm) ≫
        (localHomologyIsoOfIsOpenEmbedding R
          he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), p0mem⟩
          (finrank ℝ E)).inv ≫
        localHomologyMap R a hapre (finrank ℝ E) ≫ localHomologyMap R he.productChartInterior
          (he.productChartInterior_preimage_singleton hx hxT) (finrank ℝ E) := by
    refine (cancel_epi ((localHomologyIsoOfIsOpenEmbedding R
      he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), p0mem⟩
        (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology R ({((0 : F), x)} : Set (F × f ⁻¹' C))) hdeg))).1 ?_
    rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id_assoc,
      localHomologyIsoOfIsLocalHomeomorph_eq_symm_trans R hprod he'.productChart.open_source hva
        p0mem, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      ← eqToHom_naturality_assoc (fun d ↦ (localHomologyIsoOfIsOpenEmbedding R
        he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), p0mem⟩ d).inv)
        hdeg, Iso.hom_inv_id_assoc,
      ← eqToHom_naturality_assoc (fun d ↦ (localHomologyIsoOfIsOpenEmbedding R hva
        ⟨((0 : F), x), p0mem⟩ d).hom) hdeg, hRHS, Category.assoc,
      he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom]
  -- the two sides differ only in how the image of `x` in `T°` is written: as the restriction
  -- of `f` to the interiors applied to `x`, and as the point `f x` with its membership proof
  exact h1.trans h2.symm

end IsNormalSliceChart

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E H₀}
  {T' : Type w} [TopologicalSpace T'] [ChartedSpace H₀ T'] [T2Space T']
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} [ChartedSpace H' C] (h : IsNormalCoordinate I I' ν C)
include h

variable (k : Type w) [CommRing k]

/-- **The stalk isomorphism of a slice under a local homeomorphism.** Let `f : T' → T` be a local
homeomorphism, and let `ν ∘ f` be a normal coordinate of `f⁻¹(C)`, with `f_C : f⁻¹(C) → C` the
restriction of `f`. At a point `x` of `f⁻¹(C)` in the manifold interiors of `T'` and of `f⁻¹(C)`,
read the stalk of the orientation sheaf of `T` at `f x` in the stalk of that of `T'` at `x`, and
the stalk of the orientation sheaf of `C` at `f x` in that of `f⁻¹(C)` at `x`, through the stalk
maps of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `f` and for `f_C`
after `TopCat.Sheaf.stalkPullbackIso`. Then the stalk isomorphism
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` of `ν ∘ f` at `x` is that of
`ν` at `f x`, followed by the identity on `k ⊗ o_F` tensored with the stalk map for `f_C`. -/
theorem orientationSheafStalkEquiv_pullback {f : C(T', T)} (hf : IsLocalHomeomorph f)
    [ChartedSpace H' (f ⁻¹' C)] (h' : IsNormalCoordinate I₀ I' (ν ∘ f) (f ⁻¹' C))
    (x : f ⁻¹' C) (hxT : (x : T') ∈ I₀.interior T') (hxC : x ∈ I'.interior (f ⁻¹' C))
    (s : (orientationSheaf k T I).presheaf.stalk (f x)) :
    h'.orientationSheafStalkEquiv k x hxT hxC
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of T') (x : T')).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom.hom
          ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) (orientationSheaf k T I)
            (x : T')).hom s)) =
      TensorProduct.map LinearMap.id
        ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (f.restrictPreimage C))
            (orientationSheaf k C I') x).hom ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (f ⁻¹' C)) x).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' (f.restrictPreimage C)
              (hf.restrictPreimage C)).hom.hom).hom
        (h.orientationSheafStalkEquiv k (C.restrictPreimage f x)
          ((hf.mem_modelWithCorners_interior_iff I₀ I rfl x).2 hxT)
          (((hf.restrictPreimage C).mem_modelWithCorners_interior_iff I' I' rfl x).2 hxC) s) := by
  set fC := f.restrictPreimage C
  have hfC : IsLocalHomeomorph fC := hf.restrictPreimage C
  have hxT0 := (hf.mem_modelWithCorners_interior_iff I₀ I rfl x).2 hxT
  have hxC0 := (hfC.mem_modelWithCorners_interior_iff I' I' rfl x).2 hxC
  -- the chart of `ν ∘ f` at `x` built from that of `ν` at `f x`
  obtain ⟨g, hxg, hfg⟩ := hf x
  set e := h.chart (C.restrictPreimage f x)
  have he := h.isNormalSliceChart_chart (C.restrictPreimage f x)
  have hx : ((fC x : C) : T) ∈ e.source := h.mem_chart_source _
  have he' : IsNormalSliceChart I₀ I' (ν ∘ f) (f ⁻¹' C) (g.trans e) := by
    have := he.trans g fun y _ ↦ by
      rw [← hfg]
      exact hf.mem_modelWithCorners_interior_iff I₀ I rfl y
    rw [hfg]
    exact this
  have hx' : (x : T') ∈ (g.trans e).source :=
    ⟨hxg, by
      rw [mem_preimage, OpenPartialHomeomorph.symm_symm, ← hfg]
      exact hx⟩
  rw [h'.orientationSheafStalkEquiv_eq k he' x hx' hxT hxC,
    h.orientationSheafStalkEquiv_eq k he (C.restrictPreimage f x) hx hxT0 hxC0]
  set a := finrank ℝ E'
  set z := he.orientationSheafStalkEquiv k (C.restrictPreimage f x) hx hxT0 hxC0 s
  set Lp := localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
    (IsLocalHomeomorph.prodMap (f := (id : F → F)) IsOpenEmbedding.id.isLocalHomeomorph hfC)
    ((0 : F), x) (finrank ℝ F + a)
  set LC := localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hfC x a
  -- the cross product, after the stalk isomorphism of `f⁻¹(C)` at `x`, is injective
  set Φ := orientationLineCross k F x a ∘ₗ TensorProduct.map LinearMap.id
    (orientationSheafStalkIsoOfMemInterior k (f ⁻¹' C) I' ⟨x, hxC⟩).hom.hom
  have hinj : Function.Injective (Lp.hom.hom ∘ₗ Φ) := by
    have hΦ : ((TensorProduct.congr (LinearEquiv.refl k (k ⊗[ℤ] orientationModule F))
        (orientationSheafStalkIsoOfMemInterior k (f ⁻¹' C) I' ⟨x, hxC⟩).toLinearEquiv).trans
        ((orientationLineCrossEquiv k F x a).trans Lp.toLinearEquiv)).toLinearMap =
        Lp.hom.hom ∘ₗ Φ :=
      TensorProduct.ext' fun u v ↦ by
        simp [Φ, TensorProduct.congr_tmul, coe_orientationLineCrossEquiv]
    rw [← hΦ]
    exact LinearEquiv.injective _
  refine hinj ?_
  set P' := he'.localHomologyProductChartIso k x hx' hxT
  set P := he.localHomologyProductChartIso k (C.restrictPreimage f x) hx hxT0
  set Lr := localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
    (hf.isLocalHomeomorph_restrictModelWithCornersInterior I₀ I rfl) ⟨x, hxT⟩ (finrank ℝ E)
  -- the stalk map of `f` is the inverse of the local homology isomorphism of `T'° → T°`
  have hT := ConcreteCategory.congr_hom
    (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk k I₀ I f hf ⟨x, hxT⟩) s
  simp only [ConcreteCategory.comp_apply] at hT
  -- the stalk map of `f_C` is the inverse of the local homology isomorphism of `f_C`
  have hCs : ∀ v, LC.hom ((orientationSheafStalkIsoOfMemInterior k (f ⁻¹' C) I' ⟨x, hxC⟩).hom
      (((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom fC) (orientationSheaf k C I') x).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (f ⁻¹' C)) x).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' fC hfC).hom.hom) v)) =
      (orientationSheafStalkIsoOfMemInterior k C I' ⟨C.restrictPreimage f x, hxC0⟩).hom v :=
    fun v ↦ ConcreteCategory.congr_hom
      (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
        k I' I' fC hfC ⟨x, hxC⟩) v
  -- the product charts of `g.trans e` and `e` differ by `id × f_C`
  have hA0 := he.localHomologyProductChartIso_hom_comp_localHomologyIsoOfIsLocalHomeomorph_hom k
    hf g (fun y _ ↦ congrFun hfg y) he' x hx' hxT hx hxT0
  have hA : ∀ w, Lp.hom (P'.inv (Lr.inv w)) = P.inv w := fun w ↦ by
    have h5 : (P'.hom ≫ Lr.hom) (P'.inv (Lr.inv w)) = w := by
      rw [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
    -- `exact`: the two sides of `hA0` are stated at the image of `x` in `T°` written in two
    -- ways, as the restriction of `f` to the interiors applied to `x` and as `f x`
    exact (Iso.hom_inv_id_apply P _).symm.trans (congrArg P.inv.hom
      ((ConcreteCategory.comp_apply _ _ _).symm.trans
        ((ConcreteCategory.congr_hom hA0 (P'.inv (Lr.inv w))).symm.trans h5)))
  -- the cross product with the orientation line under `id × f_C`
  have hB : Lp.hom.hom ∘ₗ orientationLineCross k F x a =
      orientationLineCross k F (C.restrictPreimage f x) a ∘ₗ LC.hom.hom.lTensor _ :=
    TensorProduct.ext' fun u c ↦
      localHomologyIsoOfIsLocalHomeomorph_prodMap_orientationLineCross k F hfC x a u c
  have hlin : (LC.hom.hom.lTensor (k ⊗[ℤ] orientationModule F)) ∘ₗ TensorProduct.map LinearMap.id
      (orientationSheafStalkIsoOfMemInterior k (f ⁻¹' C) I' ⟨x, hxC⟩).hom.hom ∘ₗ
      TensorProduct.map LinearMap.id
        ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom fC) (orientationSheaf k C I') x).hom ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (f ⁻¹' C)) x).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' fC hfC).hom.hom).hom =
      TensorProduct.map LinearMap.id
        (orientationSheafStalkIsoOfMemInterior k C I' ⟨C.restrictPreimage f x, hxC0⟩).hom.hom :=
    TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        LinearMap.id_apply]
      exact congrArg (u ⊗ₜ ·) (hCs v)
  have hs1 := he'.orientationLineCross_map_orientationSheafStalkEquiv k x hx' hxT hxC
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of T') (x : T')).map
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom.hom
      ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) (orientationSheaf k T I) (x : T')).hom s))
  have hT' : (orientationSheafInteriorStalkIso k T' I₀ ⟨x, hxT⟩).hom
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of T') (x : T')).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom.hom
        ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) (orientationSheaf k T I) (x : T')).hom
          s)) =
      Lr.inv ((orientationSheafInteriorStalkIso k T I
        (hf.restrictModelWithCornersInterior I₀ I rfl ⟨x, hxT⟩)).hom s) :=
    (Iso.hom_inv_id_apply Lr _).symm.trans (congrArg Lr.inv.hom hT)
  rw [hT'] at hs1
  have hs3 := (he.orientationLineCross_map_orientationSheafStalkEquiv k _ hx hxT0 hxC0 s).symm
  have hs4 : Lp.hom.hom (Φ (TensorProduct.map LinearMap.id
      ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom fC) (orientationSheaf k C I') x).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (f ⁻¹' C)) x).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' fC hfC).hom.hom).hom z)) =
      orientationLineCross k F (C.restrictPreimage f x) a (TensorProduct.map LinearMap.id
        (orientationSheafStalkIsoOfMemInterior k C I'
          ⟨C.restrictPreimage f x, hxC0⟩).hom.hom z) :=
    (LinearMap.congr_fun hB _).trans
      (congrArg (orientationLineCross k F (C.restrictPreimage f x) a) (LinearMap.congr_fun hlin z))
  -- `exact`: `hs1` and `hA` write the image of `x` in `T°` as the restriction of `f` applied to
  -- `x`, `hs3` as `f x`; the goal applies `Lp ∘ Φ` to both sides
  exact (congrArg Lp.hom.hom hs1).trans ((hA _).trans (hs3.trans hs4.symm))

end IsNormalCoordinate

end SymplecticGeometry

end
