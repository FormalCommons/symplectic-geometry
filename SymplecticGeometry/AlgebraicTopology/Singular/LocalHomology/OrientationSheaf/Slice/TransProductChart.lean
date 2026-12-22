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
Ceti's `Homeomorph.Set.preimageVal` identifies the second slice with `C`, by `φ`. Write `Ψ`,
`Ψ₁`, `Ψ₂` for the product charts (`SymplecticGeometry.IsNormalSliceChart.productChart`) of `e`,
`e₁` and `e₂`.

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
(`SymplecticGeometry.IsNormalCoordinate.localHomologyMap_sndSliceProductChartMap`).

The proof restricts to the open set
`SymplecticGeometry.IsNormalCoordinate.productChartSliceSource` of `(F₁ × F₂) × C`, on which
`Ψ ((u₁, u₂), c) = Ψ₁ (u₁, Ψ₂ (u₂, φ⁻¹ c))`
(`SymplecticGeometry.IsNormalCoordinate.productChart_chart_apply_eq_productChart_fstSliceChart`),
and uses that local homology is natural for excision
(`TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3.
-/

public section

noncomputable section

open CategoryTheory Set Topology Manifold TopologicalSpace Module TauCeti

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

section ProductChart

variable [Nonempty C]

/-- The open set of the pairs `(u₂, c)` of `F₂ × C` for which `(u₂, c)`, with `c` carried to the
second slice, lies in the source of the product chart of the chart of `ν` at `x` read on the first
slice. -/
def sndSliceProductChartSource (x : C) : Opens (F₂ × C) :=
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  ⟨(fun p ↦ (p.1, (Homeomorph.Set.preimageVal h.subset_fstSlice).symm p.2)) ⁻¹'
      (h.isNormalSliceChart_sndSliceChart x).productChart.source,
    (h.isNormalSliceChart_sndSliceChart x).productChart.open_source.preimage (by fun_prop)⟩

/-- A pair `(u₂, c)` lies in `IsNormalCoordinate.sndSliceProductChartSource` exactly when `c` is an
interior point of `T` in the source of the chart `e` of `ν` at `x` and `((0, u₂), (e c).2)` lies in
the target of `e`. -/
theorem mem_sndSliceProductChartSource_iff (x : C) (p : F₂ × C) :
    p ∈ h.sndSliceProductChartSource x ↔
      (p.2 : T) ∈ (h.chart x).source ∩ I.interior T ∧
        ((0, p.1), (h.chart x p.2).2) ∈ (h.chart x).target :=
  h.mem_productChart_sndSliceChart_source_iff x p.2 p.1

/-- An interior point `x` of `T` in the slice gives the point `(0, x)` of
`IsNormalCoordinate.sndSliceProductChartSource`. -/
theorem mk_zero_mem_sndSliceProductChartSource {x : C} (hx : (x : T) ∈ I.interior T) :
    ((0 : F₂), x) ∈ h.sndSliceProductChartSource x := by
  rw [mem_sndSliceProductChartSource_iff]
  refine ⟨⟨h.mem_chart_source x, hx⟩, ?_⟩
  dsimp only
  rw [Prod.mk_zero_zero, (h.isNormalSliceChart_chart x).mk_zero_snd_eq (h.mem_chart_source x)
    x.property]
  exact (h.chart x).map_source (h.mem_chart_source x)

/-- The product chart of the chart of `ν` at `x` read on the first slice, as a map from
`IsNormalCoordinate.sndSliceProductChartSource` to the first slice: it sends `(u₂, c)` to the image
of `(u₂, c)`, with `c` carried to the second slice. -/
def sndSliceProductChartMap (x : C) : C(h.sndSliceProductChartSource x, h.fstSlice) :=
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  ⟨fun p ↦ (h.isNormalSliceChart_sndSliceChart x).productChart
      ((p : F₂ × C).1, (Homeomorph.Set.preimageVal h.subset_fstSlice).symm (p : F₂ × C).2),
    (h.isNormalSliceChart_sndSliceChart x).productChart.continuousOn.comp_continuous
      (by fun_prop) fun p ↦ p.property⟩

theorem sndSliceProductChartMap_apply (x : C) (p : h.sndSliceProductChartSource x) :
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    h.sndSliceProductChartMap x p = (h.isNormalSliceChart_sndSliceChart x).productChart
      ((p : F₂ × C).1, (Homeomorph.Set.preimageVal h.subset_fstSlice).symm (p : F₂ × C).2) :=
  (rfl)

/-- `IsNormalCoordinate.sndSliceProductChartMap` sends no point but `(0, x)` to `x`. -/
theorem sndSliceProductChartMap_preimage_singleton {x : C} (hx : (x : T) ∈ I.interior T) :
    h.sndSliceProductChartMap x ⁻¹' {⟨x, h.subset_fstSlice x.property⟩} ⊆
      {⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hx⟩} := by
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  intro p hp
  have hp := mem_singleton_iff.1 (mem_preimage.1 hp)
  have h0 := h.mk_zero_mem_sndSliceProductChartSource hx
  -- the product chart of the second step sends `(0, x)` to `x`, and is injective on its source
  have hx0 : (h.isNormalSliceChart_sndSliceChart x).productChart
      ((0 : F₂), (Homeomorph.Set.preimageVal h.subset_fstSlice).symm x) =
        ⟨x, h.subset_fstSlice x.property⟩ :=
    (h.isNormalSliceChart_sndSliceChart x).productChart_apply_zero
      (d := (Homeomorph.Set.preimageVal h.subset_fstSlice).symm x) (by
      simpa using h.mem_chart_source x) |>.trans (Subtype.ext (by simp))
  have hinj := (h.isNormalSliceChart_sndSliceChart x).productChart.injOn p.property h0
    (hp.trans hx0.symm)
  have h1 : (p : F₂ × C).1 = 0 := congrArg Prod.fst hinj
  have h2 := (Homeomorph.Set.preimageVal h.subset_fstSlice).symm.injective (congrArg Prod.snd hinj)
  exact mem_singleton_iff.2 (Subtype.ext (Prod.ext h1 h2))

end ProductChart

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
          (Set.preimage_prodMap_singleton_subset (x := (0 : F₁)) (fun _ h ↦ h)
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
  have hpre : (he.productChartInterior.comp (ContinuousMap.inclusion hUs)) ⁻¹' {⟨x, hxT⟩} ⊆
      {⟨((0 : F₁ × F₂), x), hU₀⟩} := fun p hp ↦
    Subtype.ext (congrArg Subtype.val
      (mem_singleton_iff.1 (he.productChartInterior_preimage_singleton hx hxT hp)) :)
  set V := h.sndSliceProductChartSource x
  have hV (p : U₀) : ((p : (F₁ × F₂) × C).1.2, (p : (F₁ × F₂) × C).2) ∈ V := by
    obtain ⟨h1, h2⟩ := (h.mem_productChartSliceSource_iff x p).1 p.property
    rw [he.productChart_source] at h1
    exact (h.mem_sndSliceProductChartSource_iff x _).2 ⟨h1.1, h2⟩
  -- the reassociation, restricted to `U₀ → F₁ × V`
  let A : C(U₀, F₁ × V) :=
    ⟨fun p ↦ ((p : (F₁ × F₂) × C).1.1, ⟨_, hV p⟩), by fun_prop⟩
  -- the map `U₀ → W₁` to the source of the product chart of the first step
  let B : C(U₀, he₁.productChart.source) :=
    ⟨fun p ↦ ⟨((p : (F₁ × F₂) × C).1.1, h.sndSliceProductChartMap x ⟨_, hV p⟩),
      h.mem_productChart_fstSliceChart_source x (p : (F₁ × F₂) × C).2 (hUs p.property)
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
          (Set.preimage_prodMap_singleton_subset (x := (0 : F₁)) (fun _ h ↦ h)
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
    -- `erw`: the sets of the maps in the middle are written as points, such as `{(0, (0, x))}`, and
    -- in the lemmas as images of base points under the embeddings, equal only after unfolding
    erw [localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_assoc (ModuleCat.of k k)
        U₀.isOpen.isOpenEmbedding_subtypeVal
        (IsOpenEmbedding.id.prodMap V.isOpen.isOpenEmbedding_subtypeVal) ⟨((0 : F₁ × F₂), x), hU₀⟩
        ((0 : F₁), ⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hxT⟩) (f := A)
        (F := (Homeomorph.prodAssoc F₁ F₂ C).toContinuousMap) (fun _ ↦ rfl) hA,
      Iso.hom_inv_id_assoc, localHomologyMap_comp, localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_comp]
    -- by the definitions of `A` and `B`, both maps send `((u₁, u₂), c)` to `(u₁, g (u₂, c))`
    exact localHomologyMap_congr _ (ContinuousMap.ext fun _ ↦ rfl) _ _
  have hn : finrank ℝ E = finrank ℝ F₁ + finrank ℝ (F₂ × E₂) := by
    rw [he.finrank_eq_add hx, finrank_prod, finrank_prod, add_assoc]
  -- excision onto `U₀`, followed by the change of degree, is an isomorphism
  rw [← cancel_epi ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      U₀.isOpen.isOpenEmbedding_subtypeVal ⟨((0 : F₁ × F₂), x), hU₀⟩ (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k)
        ({((0 : F₁ × F₂), x)} : Set ((F₁ × F₂) × C))) (he.finrank_eq_add hx))),
    Category.assoc,
    he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom_of_le k x hx
      hxT U₀.isOpen hU₀ hUs hpre]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [reassoc_of% (key _ hn)]
  rw [he₁.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom k _ hx₁
    hxT]
  rw [localHomologyMap_comp]
  -- on `U₀`, the product chart of `x` is that of the first step after `B`
  refine localHomologyMap_congr _ (ContinuousMap.ext fun p ↦ Subtype.ext ?_) _ _
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    IsNormalSliceChart.coe_productChartInterior_apply,
    IsNormalSliceChart.coe_productChartInterior_apply]
  exact h.productChart_chart_apply_eq_productChart_fstSliceChart x (p : (F₁ × F₂) × C).2
    (p : (F₁ × F₂) × C).1.1 ((h.mem_productChartSliceSource_iff x p).1 p.property).2

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] in
/-- **The second factor, through the product chart of the second step.** For a point `x` of `C`
in the manifold interior of `T`, the map of local homology at `(0, x)` of
`IsNormalCoordinate.sndSliceProductChartMap`, from `V ⊆ F₂ × C` to the first slice `C₁`, is
excision along `V ⊆ F₂ × C`, the map of local homology of `id × φ⁻¹ : F₂ × C → F₂ × C₂`, with `φ`
the homeomorphism `Homeomorph.Set.preimageVal` from the second slice `C₂` onto `C`, the change of
degree, the isomorphism `localHomologyProductChartIso` of the chart of the second step at `φ⁻¹ x`,
into the local homology of the manifold interior `C₁°` of `C₁`, and the map of local homology of
the inclusion `C₁° → C₁`. -/
theorem localHomologyMap_sndSliceProductChartMap (x : C) (hxT : (x : T) ∈ I.interior T) :
    haveI : Nonempty C := ⟨x⟩
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    haveI hx₂ : (((Homeomorph.Set.preimageVal h.subset_fstSlice).symm x : h.sndSlice) :
        h.fstSlice) ∈ (h.sndSliceChart x).source := by simpa using h.mem_chart_source x
    haveI hxT₂ : (((Homeomorph.Set.preimageVal h.subset_fstSlice).symm x : h.sndSlice) :
        h.fstSlice) ∈ (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice :=
      (h.isNormalCoordinate_fstSlice.mem_interior_iff _).2 (by simpa using hxT)
    localHomologyMap (ModuleCat.of k k) (h.sndSliceProductChartMap x)
        (h.sndSliceProductChartMap_preimage_singleton hxT) (finrank ℝ (F₂ × E₂)) =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (h.sndSliceProductChartSource x).isOpen.isOpenEmbedding_subtypeVal
          ⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hxT⟩
          (finrank ℝ (F₂ × E₂))).hom ≫
        localHomologyMap (ModuleCat.of k k)
          ((ContinuousMap.id F₂).prodMap
            (Homeomorph.Set.preimageVal h.subset_fstSlice).symm.toContinuousMap)
          (T := {((0 : F₂), (Homeomorph.Set.preimageVal h.subset_fstSlice).symm x)})
          (Set.preimage_prodMap_singleton_subset (fun _ h ↦ h)
            (fun _ hp ↦ (Homeomorph.Set.preimageVal h.subset_fstSlice).symm.injective hp))
          (finrank ℝ (F₂ × E₂)) ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k)
            ({((0 : F₂), (Homeomorph.Set.preimageVal h.subset_fstSlice).symm x)} :
              Set (F₂ × h.sndSlice)))
          ((h.isNormalSliceChart_sndSliceChart x).finrank_eq_add hx₂)) ≫
        ((h.isNormalSliceChart_sndSliceChart x).localHomologyProductChartIso k
          ((Homeomorph.Set.preimageVal h.subset_fstSlice).symm x) hx₂ hxT₂).hom ≫
        localHomologyMap (ModuleCat.of k k)
          (ContinuousMap.subtypeVal ((𝓘(ℝ, F₂).prod I₂).interior h.fstSlice))
          (T := {⟨x, h.subset_fstSlice x.property⟩})
          (fun y hy ↦ Subtype.ext (Subtype.ext
            (by simpa using congrArg Subtype.val (mem_singleton_iff.1 hy))))
          (finrank ℝ (F₂ × E₂)) := by
  have : Nonempty C := ⟨x⟩
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  have he₂ := h.isNormalSliceChart_sndSliceChart x
  have hx₂ : (((Homeomorph.Set.preimageVal h.subset_fstSlice).symm x : h.sndSlice) :
      h.fstSlice) ∈ (h.sndSliceChart x).source := by simpa using h.mem_chart_source x
  have hxT₂ : (((Homeomorph.Set.preimageVal h.subset_fstSlice).symm x : h.sndSlice) :
      h.fstSlice) ∈ (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice :=
    (h.isNormalCoordinate_fstSlice.mem_interior_iff _).2 (by simpa using hxT)
  -- the map `id × φ⁻¹`, restricted to `V → W₂`
  let r : C(h.sndSliceProductChartSource x, he₂.productChart.source) :=
    ⟨fun p ↦ ⟨((p : F₂ × C).1, (Homeomorph.Set.preimageVal h.subset_fstSlice).symm
      (p : F₂ × C).2), p.property⟩, by fun_prop⟩
  have hr : r ⁻¹' {⟨((0 : F₂), (Homeomorph.Set.preimageVal h.subset_fstSlice).symm x),
      he₂.mk_zero_mem_productChart_source_iff.2 ⟨hx₂, hxT₂⟩⟩} ⊆
        {⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hxT⟩} := fun p hp ↦ by
    replace hp := mem_singleton_iff.1 (mem_preimage.1 hp)
    have h1 : (p : F₂ × C).1 = 0 :=
      congrArg (fun q : he₂.productChart.source ↦ (q : F₂ × h.sndSlice).1) hp
    have h2 : (p : F₂ × C).2 = x := (Homeomorph.Set.preimageVal h.subset_fstSlice).symm.injective
      (congrArg (fun q : he₂.productChart.source ↦ (q : F₂ × h.sndSlice).2) hp)
    exact Subtype.ext (Prod.ext h1 h2)
  -- `erw`: the sets of the maps are written as points, and in the lemmas as images of base points
  -- under the embeddings, equal only after unfolding
  erw [localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_assoc (ModuleCat.of k k)
      (h.sndSliceProductChartSource x).isOpen.isOpenEmbedding_subtypeVal
      he₂.productChart.open_source.isOpenEmbedding_subtypeVal _
      ⟨((0 : F₂), (Homeomorph.Set.preimageVal h.subset_fstSlice).symm x),
        he₂.mk_zero_mem_productChart_source_iff.2 ⟨hx₂, hxT₂⟩⟩ (f := r)
      (F := (ContinuousMap.id F₂).prodMap
        (Homeomorph.Set.preimageVal h.subset_fstSlice).symm.toContinuousMap) (fun _ ↦ rfl) hr,
    reassoc_of% (he₂.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom
      k _ hx₂ hxT₂),
    localHomologyMap_comp, localHomologyMap_comp]
  -- both maps send `(u₂, c)` to the product chart of the second step at `(u₂, φ⁻¹ c)`
  refine localHomologyMap_congr (ModuleCat.of k k) (ContinuousMap.ext fun p ↦ ?_ :
    h.sndSliceProductChartMap x =
      ((ContinuousMap.subtypeVal _).comp he₂.productChartInterior).comp r) _ _
  exact (he₂.coe_productChartInterior_apply (r p)).symm

end LocalHomology

end IsNormalCoordinate

end SymplecticGeometry

end
