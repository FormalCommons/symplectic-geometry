/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.SliceOfSlice

/-!
# The product chart of a slice of a slice, on local homology

Let `ν : T → F₁ × F₂` be a normal coordinate (`SymplecticGeometry.IsNormalCoordinate`) of
`C ⊆ T`, let `x` be a point of `C` that lies in the manifold interior of `T`, and let `e` be the
chart of `ν` at `x`. Cutting `C` out of `T` in two steps
(`Geometry/Manifold/LocallyFlat/SliceOfSlice.lean`) gives the first slice `C₁ ⊇ C`, the chart
`e₁` of the first step and the chart `e₂` of the second, which is a chart of the first slice; Tau
Ceti's `Homeomorph.Set.preimageVal`, as `SymplecticGeometry.IsNormalCoordinate.sndSliceHomeomorph`,
identifies the second slice with `C`, by `φ`. Write `Ψ`, `Ψ₁`, `Ψ₂` for the product charts
(`SymplecticGeometry.IsNormalSliceChart.productChart`) of `e`, `e₁` and `e₂`.

This file reads the isomorphism `SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso`
of `e`, which identifies the local homology of `(F₁ × F₂) × C` at `((0, 0), x)` with that of the
manifold interior of `T` at `x`, through that of `e₁`, which starts from the local homology of
`F₁ × C₁` at `(0, x)`. On the open set `V ⊆ F₂ × C` of the pairs `(u₂, c)` with `(u₂, φ⁻¹ c)` in
the source of `Ψ₂` (`SymplecticGeometry.IsNormalCoordinate.sndSliceProductChartSource`), let
`g : V → C₁` send `(u₂, c)` to `Ψ₂ (u₂, φ⁻¹ c)`
(`SymplecticGeometry.IsNormalCoordinate.sndSliceProductChartMap`). Then the isomorphism of `e` is
the change of degree, the map of local homology of the reassociation
`(F₁ × F₂) × C ≃ₜ F₁ × (F₂ × C)`, the inverse of excision along `F₁ × V ⊆ F₁ × (F₂ × C)`, the map
of local homology of `id × g : F₁ × V → F₁ × C₁`, and the isomorphism of `e₁`
(`SymplecticGeometry.IsNormalCoordinate.localHomologyProductChartIso_chart_hom`). The map in the
middle has the form `id × g` that
`SymplecticGeometry.localHomologyMap_comp_orientationLineCross` moves across the cross product
with the orientation line of `F₁`. The map `g` itself is read through the isomorphism
`localHomologyProductChartIso` of `e₂`: its map of local homology at `(0, x)` is excision along
`V ⊆ F₂ × C`, the map of `id × φ⁻¹`, the change of degree, that isomorphism, and the map of the
inclusion of the manifold interior of `C₁`
(`SymplecticGeometry.IsNormalCoordinate.localHomologyMap_sndSliceProductChartMap`), a case of
`IsNormalSliceChart.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_prodMap`
for `j = φ⁻¹`.

The proof restricts to the open set
`SymplecticGeometry.IsNormalCoordinate.productChartSliceSource` of `(F₁ × F₂) × C`, on which
`Ψ ((u₁, u₂), c) = Ψ₁ (u₁, Ψ₂ (u₂, φ⁻¹ c))`
(`SymplecticGeometry.IsNormalCoordinate.productChart_chart_apply_eq_productChart_fstSliceChart`),
compares there the product charts of `e` and `e₁`
(`IsNormalSliceChart.localHomologyProductChartIso_hom_comp_localHomologyMap_eq_of_le`),
and uses that local homology is natural for excision
(`TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps `ψ_IJ`,
  which needs a comparison of the orientation sheaf of the zero set of `s_(J∖I)` in `X_J^reg` over
  `X_I^reg`, a slice, with that of `X_J^reg` twisted by the orientation line of `E_(J∖I)`, here for
  a general slice; for `ψ_IJ ψ_JK = ψ_IK` it goes through a slice of a slice).
-/

public section

noncomputable section

open CategoryTheory Set Topology Manifold Module TauCeti

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F₁ : Type w} [NormedAddCommGroup F₁]
  {F₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {ν : T → F₁ × F₂} {C : Set T} (h : IsNormalCoordinate I I₂ ν C)

section LocalHomology

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] [T1Space T] (k : Type w) [CommRing k]

/-- **The product chart of a slice of a slice, on local homology.** Let `ν : T → F₁ × F₂` be a
normal coordinate of `C`, and `x` a point of `C` in the manifold interior of `T`. The isomorphism
`localHomologyProductChartIso` of the chart of `ν` at `x`, from the local homology of
`(F₁ × F₂) × C` at `((0, 0), x)`, is the change of degree, the map of local homology of the
reassociation `(F₁ × F₂) × C ≃ₜ F₁ × (F₂ × C)`, the inverse of excision along
`F₁ × V ⊆ F₁ × (F₂ × C)` for `V = IsNormalCoordinate.sndSliceProductChartSource`, the map of local
homology of `id × g : F₁ × V → F₁ × C₁` for `g = IsNormalCoordinate.sndSliceProductChartMap` into
the first slice `C₁`, and the isomorphism `localHomologyProductChartIso` of the chart of the first
step at `x`. -/
theorem localHomologyProductChartIso_chart_hom (x : C) (hxT : (x : T) ∈ I.interior T) :
    haveI : Nonempty C := ⟨x⟩
    ((h.isNormalSliceChart_chart x).localHomologyProductChartIso k x (h.mem_chart_source x)
        hxT).hom =
      eqToHom (congrArg (localHomology (ModuleCat.of k k)
          ({((0 : F₁ × F₂), x)} : Set ((F₁ × F₂) × C)))
          (by rw [finrank_prod, finrank_prod, add_assoc])) ≫
        localHomologyMap (ModuleCat.of k k)
          (Homeomorph.prodAssoc F₁ F₂ C).toContinuousMap
          (T := {((0 : F₁), (0 : F₂), x)})
          (fun _ hp ↦ (Homeomorph.prodAssoc F₁ F₂ C).injective (mem_singleton_iff.1 hp))
          (finrank ℝ F₁ + finrank ℝ (F₂ × E₂)) ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (IsOpenEmbedding.id.prodMap
            (h.sndSliceProductChartSource x).isOpen.isOpenEmbedding_subtypeVal)
          ((0 : F₁), ⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hxT⟩) _).inv ≫
        localHomologyMap (ModuleCat.of k k)
          ((ContinuousMap.id F₁).prodMap (h.sndSliceProductChartMap x))
          (ContinuousMap.preimage_id_prodMap_singleton_subset _ 0
            (h.sndSliceProductChartMap_preimage_singleton hxT)) _ ≫
        ((h.isNormalSliceChart_fstSliceChart x).localHomologyProductChartIso k
          ⟨x, h.subset_fstSlice x.property⟩ (by simpa using h.mem_chart_source x) hxT).hom := by
  have : Nonempty C := ⟨x⟩
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  have he := h.isNormalSliceChart_chart x
  have he₁ := h.isNormalSliceChart_fstSliceChart x
  have hx := h.mem_chart_source x
  have hx₁ : ((⟨x, h.subset_fstSlice x.property⟩ : h.fstSlice) : T) ∈
      (h.fstSliceChart x).source := by simpa using hx
  set U₀ := h.productChartSliceSource x
  have hU₀ : ((0 : F₁ × F₂), x) ∈ U₀ := h.mk_zero_mem_productChartSliceSource hxT
  have hUs : (U₀ : Set ((F₁ × F₂) × C)) ⊆ he.productChart.source := fun p hp ↦
    ((h.mem_productChartSliceSource_iff x p).1 hp).1
  set V := h.sndSliceProductChartSource x
  have hV (p : U₀) : ((p : (F₁ × F₂) × C).1.2, (p : (F₁ × F₂) × C).2) ∈ V :=
    h.mk_mem_sndSliceProductChartSource_of_mem_productChartSliceSource x p.property
  -- the reassociation, restricted to `U₀ → F₁ × V`
  let A : C(U₀, F₁ × V) :=
    ⟨fun p ↦ ((p : (F₁ × F₂) × C).1.1, ⟨_, hV p⟩), by fun_prop⟩
  -- the map `U₀ → W₁` to the source of the product chart of the first step
  let B : C(U₀, he₁.productChart.source) :=
    ⟨fun p ↦ ⟨((p : (F₁ × F₂) × C).1.1, h.sndSliceProductChartMap x ⟨_, hV p⟩), by
      rw [sndSliceProductChartMap_apply]
      exact h.mem_productChart_fstSliceChart_source x (p : (F₁ × F₂) × C).2 (hUs p.property)
        ((h.mem_productChartSliceSource_iff x p).1 p.property).2⟩, by fun_prop⟩
  -- the base point of the source of the product chart of the first step
  let q₁ : he₁.productChart.source :=
    ⟨((0 : F₁), ⟨x, h.subset_fstSlice x.property⟩),
      he₁.mk_zero_mem_productChart_source_iff.2 ⟨hx₁, hxT⟩⟩
  have hA : A ⁻¹' {((0 : F₁), ⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hxT⟩)} ⊆
      {⟨((0 : F₁ × F₂), x), hU₀⟩} := fun p hp ↦ by
    have h1 : (p : (F₁ × F₂) × C).1.1 = 0 := congrArg Prod.fst hp
    have h2 : ((p : (F₁ × F₂) × C).1.2, (p : (F₁ × F₂) × C).2) = ((0 : F₂), x) :=
      congrArg (fun q ↦ (q.2 : F₂ × C)) hp
    have h3 : (p : (F₁ × F₂) × C).1.2 = 0 := congrArg Prod.fst h2
    have h4 : (p : (F₁ × F₂) × C).2 = x := congrArg Prod.snd h2
    exact Subtype.ext (Prod.ext (Prod.ext h1 h3) h4)
  have hB : B ⁻¹' {q₁} ⊆ {⟨((0 : F₁ × F₂), x), hU₀⟩} :=
    fun p hp ↦ by
    replace hp := mem_singleton_iff.1 (mem_preimage.1 hp)
    have h1 : (p : (F₁ × F₂) × C).1.1 = 0 :=
      congrArg (fun q : he₁.productChart.source ↦ (q : F₁ × h.fstSlice).1) hp
    have h2 := h.sndSliceProductChartMap_preimage_singleton hxT (a := ⟨_, hV p⟩)
      (congrArg (fun q : he₁.productChart.source ↦ (q : F₁ × h.fstSlice).2) hp)
    have h3 : (p : (F₁ × F₂) × C).1.2 = 0 := congrArg (fun q : V ↦ (q : F₂ × C).1) h2
    have h4 : (p : (F₁ × F₂) × C).2 = x := congrArg (fun q : V ↦ (q : F₂ × C).2) h2
    exact Subtype.ext (Prod.ext (Prod.ext h1 h3) h4)
  -- the maps in the middle, read on `U₀`, are the map `B` followed by excision onto `W₁`
  have key (m : ℕ) (hm : finrank ℝ E = m) :
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) U₀.isOpen.isOpenEmbedding_subtypeVal
          ⟨((0 : F₁ × F₂), x), hU₀⟩ (finrank ℝ E)).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k)
          ({((0 : F₁ × F₂), x)} : Set ((F₁ × F₂) × C))) hm) ≫
        localHomologyMap (ModuleCat.of k k) (Homeomorph.prodAssoc F₁ F₂ C).toContinuousMap
          (T := {((0 : F₁), (0 : F₂), x)})
          (fun _ hp ↦ (Homeomorph.prodAssoc F₁ F₂ C).injective (mem_singleton_iff.1 hp)) m ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (IsOpenEmbedding.id.prodMap V.isOpen.isOpenEmbedding_subtypeVal)
          ((0 : F₁), ⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hxT⟩) m).inv ≫
        localHomologyMap (ModuleCat.of k k)
          ((ContinuousMap.id F₁).prodMap (h.sndSliceProductChartMap x))
          (ContinuousMap.preimage_id_prodMap_singleton_subset _ 0
            (h.sndSliceProductChartMap_preimage_singleton hxT)) m =
      localHomologyMap (ModuleCat.of k k) B
          (T := {q₁})
          hB (finrank ℝ E) ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          he₁.productChart.open_source.isOpenEmbedding_subtypeVal
          q₁ (finrank ℝ E)).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k)
          {(q₁ : F₁ × h.fstSlice)}) hm) := by
    subst hm
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
    -- excision onto `U₀` followed by the reassociation is `A` followed by excision onto `F₁ × V`
    have hA' : (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          U₀.isOpen.isOpenEmbedding_subtypeVal ⟨((0 : F₁ × F₂), x), hU₀⟩ (finrank ℝ E)).hom ≫
        localHomologyMap (ModuleCat.of k k) (Homeomorph.prodAssoc F₁ F₂ C).toContinuousMap
          (T := {((0 : F₁), (0 : F₂), x)})
          (fun _ hp ↦ (Homeomorph.prodAssoc F₁ F₂ C).injective (mem_singleton_iff.1 hp))
          (finrank ℝ E) =
        localHomologyMap (ModuleCat.of k k) A hA (finrank ℝ E) ≫
          (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
            (IsOpenEmbedding.id.prodMap V.isOpen.isOpenEmbedding_subtypeVal)
            ((0 : F₁), ⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hxT⟩)
            (finrank ℝ E)).hom :=
      localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap (ModuleCat.of k k)
        U₀.isOpen.isOpenEmbedding_subtypeVal
        (IsOpenEmbedding.id.prodMap V.isOpen.isOpenEmbedding_subtypeVal) _ _
        (F := (Homeomorph.prodAssoc F₁ F₂ C).toContinuousMap) (fun _ ↦ rfl) hA
        (fun _ hp ↦ (Homeomorph.prodAssoc F₁ F₂ C).injective (mem_singleton_iff.1 hp)) _
    rw [reassoc_of% hA', Iso.hom_inv_id_assoc, localHomologyMap_comp,
      localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp]
    -- by the definitions of `A` and `B`, both maps send `((u₁, u₂), c)` to `(u₁, g (u₂, c))`
    exact localHomologyMap_congr _ (ContinuousMap.ext fun _ ↦ rfl) _ _
  -- on `U₀`, the product chart of `x` is that of the first step after `B`
  have hc := he.localHomologyProductChartIso_hom_comp_localHomologyMap_eq_of_le k he₁ x hx hxT
    ⟨x, h.subset_fstSlice x.property⟩ hx₁ hxT U₀.isOpen hU₀ hUs B hB (ContinuousMap.id _)
    -- a proof by `rw`, so that `localHomologyMap_eq_id` below can rewrite the map of `id`
    (by rw [ContinuousMap.coe_id, Set.preimage_id]) fun p ↦ by
      rw [ContinuousMap.id_apply, IsNormalSliceChart.coe_productChartInterior_apply]
      exact (h.productChart_chart_apply_eq_productChart_fstSliceChart x (p : (F₁ × F₂) × C).2
        (p : (F₁ × F₂) × C).1.1 ((h.mem_productChartSliceSource_iff x p).1 p.property).2).trans
        (congrArg (fun z ↦ he₁.productChart ((p : (F₁ × F₂) × C).1.1, z))
          (h.sndSliceProductChartMap_apply x ⟨_, hV p⟩).symm)
  rw [localHomologyMap_eq_id (hj := rfl), Category.comp_id] at hc
  have hn : finrank ℝ E = finrank ℝ F₁ + finrank ℝ (F₂ × E₂) := by
    rw [he.finrank_eq_add hx, finrank_prod, finrank_prod, add_assoc]
  -- excision onto `U₀`, followed by the change of degree, is an isomorphism
  rw [← cancel_epi ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      U₀.isOpen.isOpenEmbedding_subtypeVal ⟨((0 : F₁ × F₂), x), hU₀⟩ (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k)
        ({((0 : F₁ × F₂), x)} : Set ((F₁ × F₂) × C))) (he.finrank_eq_add hx))),
    Category.assoc, hc]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [reassoc_of% (key _ hn)]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] in
/-- **The second factor, through the product chart of the second step.** For a point `x` of `C`
in the manifold interior of `T`, and a point `y` of the second slice `C₂` equal to `φ⁻¹ x`, with
`φ` the homeomorphism `IsNormalCoordinate.sndSliceHomeomorph` from `C₂` onto `C`, the map of local
homology at `(0, x)` of `IsNormalCoordinate.sndSliceProductChartMap`, from `V ⊆ F₂ × C` to the
first slice `C₁`, is excision along `V ⊆ F₂ × C`, the map of local homology of
`id × φ⁻¹ : F₂ × C → F₂ × C₂`, the change of degree, the isomorphism
`localHomologyProductChartIso` of the chart of the second step at `y`, into the local homology of
the manifold interior `C₁°` of `C₁`, and the map of local homology of the inclusion `C₁° → C₁`.
The point `y` may be given in any form equal to `φ⁻¹ x`, such as the point `x` of `C₂`. -/
theorem localHomologyMap_sndSliceProductChartMap (x : C) (hxT : (x : T) ∈ I.interior T) :
    haveI : Nonempty C := ⟨x⟩
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    ∀ (y : h.sndSlice) (hy : h.sndSliceHomeomorph.symm x = y)
      (hy₂ : (y : h.fstSlice) ∈ (h.sndSliceChart x).source)
      (hyT : (y : h.fstSlice) ∈ (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice),
      localHomologyMap (ModuleCat.of k k) (h.sndSliceProductChartMap x)
          (h.sndSliceProductChartMap_preimage_singleton hxT) (finrank ℝ (F₂ × E₂)) =
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
            (h.sndSliceProductChartSource x).isOpen.isOpenEmbedding_subtypeVal
            ⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hxT⟩
            (finrank ℝ (F₂ × E₂))).hom ≫
          localHomologyMap (ModuleCat.of k k)
            ((ContinuousMap.id F₂).prodMap
              h.sndSliceHomeomorph.symm.toContinuousMap)
            (S := {((0 : F₂), x)}) (T := {((0 : F₂), y)})
            (ContinuousMap.preimage_id_prodMap_singleton_subset _ 0
              (fun _ hp ↦ h.sndSliceHomeomorph.symm.injective
                (hp.trans hy.symm)))
            (finrank ℝ (F₂ × E₂)) ≫
          eqToHom (congrArg (localHomology (ModuleCat.of k k)
              ({((0 : F₂), y)} : Set (F₂ × h.sndSlice)))
            ((h.isNormalSliceChart_sndSliceChart x).finrank_eq_add hy₂)) ≫
          ((h.isNormalSliceChart_sndSliceChart x).localHomologyProductChartIso k y hy₂ hyT).hom ≫
          localHomologyMap (ModuleCat.of k k)
            (ContinuousMap.subtypeVal ((𝓘(ℝ, F₂).prod I₂).interior h.fstSlice))
            (T := {⟨x, h.subset_fstSlice x.property⟩})
            (fun _ hp ↦ by
              subst hy; rw [mem_preimage, mem_singleton_iff] at hp
              exact Subtype.ext (hp.trans (by simp)))
            (finrank ℝ (F₂ × E₂)) := by
  rintro _ rfl hx₂ hxT₂
  have : Nonempty C := ⟨x⟩
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  have he₂ := h.isNormalSliceChart_sndSliceChart x
  have hUj : ∀ p ∈ h.sndSliceProductChartSource x,
      (p.1, h.sndSliceHomeomorph.symm p.2) ∈ he₂.productChart.source :=
    fun p hp ↦ (h.mem_sndSliceProductChartSource_iff_mem_productChart_source x _).1 hp
  -- the product chart of the second step after `id × φ⁻¹`, on `V`
  let g : C(h.sndSliceProductChartSource x, (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice) :=
    he₂.productChartInterior.comp ⟨fun p ↦ ⟨_, hUj p p.property⟩, by fun_prop⟩
  have key := he₂.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_prodMap k _ hx₂
    hxT₂ h.sndSliceHomeomorph.symm.toContinuousMap
    (fun _ hp ↦ h.sndSliceHomeomorph.symm.injective hp)
    (h.sndSliceProductChartSource x).isOpen (h.mk_zero_mem_sndSliceProductChartSource hxT) hUj g
    (fun _ ↦ he₂.coe_productChartInterior_apply _) =≫
    localHomologyMap (ModuleCat.of k k)
      (ContinuousMap.subtypeVal ((𝓘(ℝ, F₂).prod I₂).interior h.fstSlice))
      (T := {⟨x, h.subset_fstSlice x.property⟩})
      (fun y hy ↦ Subtype.ext (Subtype.ext
        (by simpa using congrArg Subtype.val (mem_singleton_iff.1 hy))))
      (finrank ℝ (F₂ × E₂))
  simp only [Category.assoc] at key
  -- both maps send `(u₂, c)` to the product chart of the second step at `(u₂, φ⁻¹ c)`
  refine (localHomologyMap_congr (ModuleCat.of k k) (ContinuousMap.ext fun p ↦ ?_ :
    h.sndSliceProductChartMap x = (ContinuousMap.subtypeVal _).comp g) _ _).trans
    ((localHomologyMap_comp _ _ _ _ _ _).symm.trans key.symm)
  exact (h.sndSliceProductChartMap_apply x p).trans
    (he₂.coe_productChartInterior_apply ⟨_, hUj p p.property⟩).symm

end LocalHomology

end IsNormalCoordinate

end SymplecticGeometry

end
