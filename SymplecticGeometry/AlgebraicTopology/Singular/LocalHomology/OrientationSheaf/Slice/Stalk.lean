/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorStalk
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Line
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalProduct
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The stalk isomorphism of a normal slice chart, and its independence of the chart

Let `T` be a Hausdorff space charted on `H` with a model with corners `I` on a finite-dimensional
real normed space `E`, and let `e : T → F × H'` be a normal slice chart
(`SymplecticGeometry.IsNormalSliceChart`) of the slice `C ⊆ T` cut out by the normal coordinate
`ν : T → F`, with `F` finite-dimensional and `I'` a model with corners on a finite-dimensional
`E'`. Give `C` charts on `H'`, such as `SymplecticGeometry.IsNormalCoordinate.chartedSpace`. At a
point `x` of `C` in the source of `e` that lies in the manifold interior `T°` of `T` and in the
manifold interior `C°` of `C` (for `IsNormalCoordinate.chartedSpace` the two conditions agree,
`SymplecticGeometry.IsNormalCoordinate.mem_interior_iff`), this file builds the `k`-linear
isomorphism

`(orientationSheaf k T I)_x ≃ (k ⊗ o_F) ⊗ (orientationSheaf k C I')_x`

(`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv`), where `o_F` is the integral
orientation line of `F` (`TauCeti.orientationModule`). Write `n = dim E`, `b = dim F` and
`a = dim E'`; invariance of dimension for `e` gives `n = b + a`
(`SymplecticGeometry.IsNormalSliceChart.finrank_eq_add`). The isomorphism is the composite of

* `SymplecticGeometry.orientationSheafInteriorStalkIso` for `T`, from the stalk to
  `Hₙ(T°, T° ∖ {x})`;
* the inverse of `SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso`, an
  isomorphism `H_(b+a)(F × C, F × C ∖ {(0, x)}) ≅ Hₙ(T°, T° ∖ {x})`. It is made of the change of
  degree, the inverse of excision along the source `W ⊆ F × C` of the product chart
  `SymplecticGeometry.IsNormalSliceChart.productChart`
  (`TauCeti.localHomologyIsoOfIsOpenEmbedding`),
  and the map of local homology of the product chart, an open embedding `W → T°` that sends
  `(0, x)` to `x` (`SymplecticGeometry.IsNormalSliceChart.productChartInterior`), which is an
  isomorphism by `TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding`;
* the inverse of the cross product with the orientation line
  (`SymplecticGeometry.orientationLineCrossEquiv`), to `(k ⊗ o_F) ⊗ Hₐ(C, C ∖ {x})`;
* on the second factor, the inverse of `SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`
  for `C`: the stalk of the orientation sheaf of a manifold at an interior point, read as the
  local homology of the interior (`SymplecticGeometry.orientationSheafInteriorStalkIso`) and then
  of the manifold, by excision along the open interior.

The source `W` of the product chart is the set of `(u, d)` with `d` an interior point of `T` in
the source of `e` and `(u, (e d).2)` in the target of `e`, so its second coordinates lie in `C°`
when `C` has the charts `IsNormalCoordinate.chartedSpace`.

The normal factor `F` comes first, as in `SymplecticGeometry.orientationLineCross` and in the
normal slice charts, and no sign enters beyond the one of the cross product.
`SymplecticGeometry.IsNormalSliceChart.orientationLineCross_map_orientationSheafStalkEquiv_germ`
says what the isomorphism does to the germ at `x` of a section over an open `U ∋ x`, without
inverses but that of `localHomologyProductChartIso`, which
`localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom`
reads without inverses.

The isomorphism does not depend on the normal slice chart: two normal slice charts `e` and `e₂`
of `(ν, C)` with `x` in both sources give the same isomorphism
(`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv_eq`), because their product
charts give the same isomorphism of local homology
(`SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso_eq`). Both product charts
send `(0, c)` to `c` and have `ν` as first coordinate, so near `(0, x)` the map
`(t, v, c) ↦ e₂⁻¹(v, (e₂ (e⁻¹(t v, (e c).2))).2)` is a homotopy from the product chart of `e₂`
(at `t = 0`) to that of `e` (at `t = 1`) through maps that send no point but `(0, x)` to `x`, and
homotopic maps induce the same map of local homology
(`TauCeti.localHomologyMap_eq_of_homotopy`). The homotopy is the one that
`TauCeti.localHomologyMap_uliftInt_slice_eq_smul` uses to compare a map that preserves the normal
coordinate with its restriction to the slice, here for the identity of `T` read through two
charts. So for a normal coordinate `ν` of `C`, the isomorphism of the normal slice chart
`SymplecticGeometry.IsNormalCoordinate.chart` that `ν` gives at `x` is a chart-free isomorphism
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv`), equal to that of every
normal slice chart at `x` (`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_eq`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the slices) and Definition A.6.2 (the orientation sheaf).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the relative cross
  product).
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

variable (k : Type w) [CommRing k]

section LocalHomology

variable [T1Space T]

/-- **The local homology of `T` at a point of the slice, read through the product chart.** For a
point `x` of `C` in the source of `e` and in the manifold interior `T°` of `T`, the isomorphism
`H_(b+a)(F × C, F × C ∖ {(0, x)}; k) ≅ Hₙ(T°, T° ∖ {x}; k)`, with `b = dim F`, `a = dim E'` and
`n = dim E = b + a`: the change of degree, the inverse of excision along the source `W ⊆ F × C`
of the product chart, and the map of local homology of the product chart, an open embedding
`W → T°` that sends `(0, x)` to `x`. -/
def localHomologyProductChartIso (x : C) (hx : (x : T) ∈ e.source)
    (hxT : (x : T) ∈ I.interior T) :
    localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C))
        (finrank ℝ F + finrank ℝ E') ≅
      localHomology (ModuleCat.of k k) ({⟨x, hxT⟩} : Set (I.interior T)) (finrank ℝ E) :=
  haveI : Nonempty C := ⟨x⟩
  have hΨ := isIso_localHomologyMap_singleton_of_isOpenEmbedding (ModuleCat.of k k)
    he.productChartInterior he.isOpenEmbedding_productChartInterior
    (he.productChartInterior_mk_zero hx hxT)
    (he.productChartInterior_preimage_singleton hx hxT) (finrank ℝ E)
  eqToIso (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
      (he.finrank_eq_add hx).symm) ≪≫
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      he.productChart.open_source.isOpenEmbedding_subtypeVal
      ⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩ _).symm ≪≫
    @asIso _ _ _ _ _ hΨ

/-- `localHomologyProductChartIso` read without inverses: excision along the source `W ⊆ F × C`
of the product chart, followed by the change of degree and by `localHomologyProductChartIso`, is
the map of local homology of the product chart `W → T°`. -/
theorem localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom (x : C)
    (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T) :
    haveI : Nonempty C := ⟨x⟩
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        he.productChart.open_source.isOpenEmbedding_subtypeVal
        ⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩ _).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx)) ≫ (he.localHomologyProductChartIso k x hx hxT).hom =
      localHomologyMap (ModuleCat.of k k) he.productChartInterior
        (he.productChartInterior_preimage_singleton hx hxT) (finrank ℝ E) := by
  simp only [localHomologyProductChartIso, Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Iso.symm_hom, Iso.hom_inv_id_assoc, asIso_hom]

end LocalHomology

section ChartIndependence

variable [T1Space T]

/-- Excision onto an open neighbourhood `U ⊆ W` of `(0, x)` in the source `W` of the product chart,
followed by the change of degree and by `localHomologyProductChartIso`, is the map of local
homology of the product chart restricted to `U`. -/
private theorem localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom_of_le
    (x : C) (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T) {U : Set (F × C)}
    (hU : IsOpen U) (hxU : ((0 : F), x) ∈ U)
    (hUs : haveI : Nonempty C := ⟨x⟩; U ⊆ he.productChart.source)
    (hpre : haveI : Nonempty C := ⟨x⟩
      (he.productChartInterior.comp (ContinuousMap.inclusion hUs)) ⁻¹' {⟨x, hxT⟩} ⊆
        {⟨((0 : F), x), hxU⟩}) :
    haveI : Nonempty C := ⟨x⟩
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hU.isOpenEmbedding_subtypeVal
        ⟨((0 : F), x), hxU⟩ (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx)) ≫ (he.localHomologyProductChartIso k x hx hxT).hom =
      localHomologyMap (M := U) (N := I.interior T) (S := {⟨((0 : F), x), hxU⟩})
        (T := {⟨x, hxT⟩}) (ModuleCat.of k k)
        (he.productChartInterior.comp (ContinuousMap.inclusion hUs)) hpre (finrank ℝ E) := by
  have : Nonempty C := ⟨x⟩
  have hincl : ((ContinuousMap.inclusion hUs) : C(U, he.productChart.source)) ⁻¹'
      {⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩} ⊆
        {⟨((0 : F), x), hxU⟩} := fun w hw ↦
    Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 (mem_preimage.1 hw)) :)
  -- excision onto `U` is the inclusion `U ⊆ W` followed by excision onto `W`
  have h : (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hU.isOpenEmbedding_subtypeVal
      ⟨((0 : F), x), hxU⟩ (finrank ℝ E)).hom =
      localHomologyMap (ModuleCat.of k k) _ hincl _ ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          he.productChart.open_source.isOpenEmbedding_subtypeVal
          ⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩ _).hom := by
    simp only [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp]
    exact localHomologyMap_congr _ (ContinuousMap.ext fun _ ↦ rfl) _ _
  rw [h, Category.assoc,
    he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom,
    localHomologyMap_comp]

variable {e₂ : OpenPartialHomeomorph T (F × H')} (he₂ : IsNormalSliceChart I I' ν C e₂)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T1Space T] in
/-- The straight-line homotopy between the product charts of two normal slice charts `e` and `e₂`
near `(0, x)`: on an open neighbourhood `U` of `(0, x)` in the sources of both, the map
`(t, v, c) ↦ e₂⁻¹(v, (e₂ (e⁻¹(t v, (e c).2))).2)` runs from the product chart of `e₂` to that of
`e`, and sends no point but `(0, x)` to `x`. -/
private theorem exists_productChart_homotopy (x : C) (hx : (x : T) ∈ e.source)
    (hx₂ : (x : T) ∈ e₂.source) (hxT : (x : T) ∈ I.interior T) :
    haveI : Nonempty C := ⟨x⟩
    ∃ (U : Set (F × C)) (_ : IsOpen U) (_ : ((0 : F), x) ∈ U)
      (hU₁ : U ⊆ he.productChart.source) (hU₂ : U ⊆ he₂.productChart.source)
      (G : C(unitInterval × U, I.interior T)),
      (∀ w, G (0, w) = he₂.productChartInterior ⟨w, hU₂ w.property⟩) ∧
      (∀ w, G (1, w) = he.productChartInterior ⟨w, hU₁ w.property⟩) ∧
      ∀ t w, G (t, w) = ⟨x, hxT⟩ → (w : F × C) = ((0 : F), x) := by
  have : Nonempty C := ⟨x⟩
  set Ψ := he.productChart
  -- `A (t, v, c) = (t v, c)`, and `Q (t, v, c) = (v, (e₂ (Ψ (t v, c))).2)`
  let A : unitInterval × (F × C) → F × C := fun p ↦ ((p.1 : ℝ) • p.2.1, p.2.2)
  have hA : Continuous A :=
    ((continuous_subtypeVal.comp continuous_fst).smul continuous_snd.fst).prodMk
      continuous_snd.snd
  let Q : unitInterval × (F × C) → F × H' := fun p ↦ (p.2.1, (e₂ (Ψ (A p))).2)
  let S₀ : Set (unitInterval × (F × C)) := A ⁻¹' (Ψ.source ∩ Ψ ⁻¹' e₂.source)
  have hS₀ : IsOpen S₀ :=
    (Ψ.continuousOn.isOpen_inter_preimage Ψ.open_source e₂.open_source).preimage hA
  have hQ : ContinuousOn Q S₀ :=
    continuous_snd.fst.continuousOn.prodMk ((e₂.continuousOn.comp
      (Ψ.continuousOn.comp hA.continuousOn fun _ (hp : _ ∈ S₀) ↦ hp.1)
        fun _ (hp : _ ∈ S₀) ↦ hp.2).snd)
  let S : Set (unitInterval × (F × C)) := S₀ ∩ Q ⁻¹' e₂.target
  have hS : IsOpen S := hQ.isOpen_inter_preimage hS₀ e₂.open_target
  -- `U` is the set of `w` with `(t, w) ∈ S` for every `t`, open since `[0, 1]` is compact
  let U : Set (F × C) := {w | ∀ t, (t, w) ∈ S}
  have hU : IsOpen U := by
    have hc := isClosedMap_snd_of_compactSpace (X := unitInterval) _ hS.isClosed_compl
    rw [← isClosed_compl_iff]
    convert hc using 1
    ext w
    simp only [U, mem_compl_iff, mem_ofPred_eq, not_forall, mem_image, Prod.exists,
      exists_eq_right]
  have hA0 (w : F × C) : A (0, w) = ((0 : F), w.2) := by simp [A]
  have hA1 (w : F × C) : A (1, w) = w := by simp [A]
  have hΨ0 {c : C} (hc : ((0 : F), c) ∈ Ψ.source) : Ψ ((0 : F), c) = c :=
    he.productChart_apply_zero (he.mk_zero_mem_productChart_source_iff.1 hc).1
  have hxS (t : unitInterval) : (t, ((0 : F), x)) ∈ S := by
    have hA' : A (t, ((0 : F), x)) = ((0 : F), x) := by simp [A]
    have hs := he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [hA'] using hs
    · simpa [hA', hΨ0 hs] using hx₂
    · simp only [Q, mem_preimage, hA', hΨ0 hs]
      rw [he₂.mk_zero_snd_eq hx₂ x.property]
      exact e₂.map_source hx₂
  have hU₁ : U ⊆ Ψ.source := fun w hw ↦ by simpa [hA1] using (hw 1).1.1
  have hU₂ : U ⊆ he₂.productChart.source := fun w hw ↦ by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw 0
    simp only [mem_preimage, hA0] at h1 h2
    rw [hΨ0 h1] at h2
    rw [he₂.productChart_source]
    refine ⟨⟨h2, (he.mk_zero_mem_productChart_source_iff.1 h1).2⟩, ?_⟩
    simpa [Q, hA0, hΨ0 h1] using h3
  -- the homotopy takes its values in the interior of `T`
  have hGT (p : unitInterval × U) : e₂.symm (Q (p.1, p.2)) ∈ I.interior T := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := p.2.property p.1
    rw [he₂.mem_interior_iff _ (e₂.map_target h3), e₂.right_inv h3,
      ← he₂.mem_interior_iff _ h2]
    exact he.productChart_mem_interior h1
  have hGc : Continuous fun p : unitInterval × U ↦ e₂.symm (Q (p.1, p.2)) := by
    refine e₂.continuousOn_symm.comp_continuous
      (hQ.comp_continuous (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
        fun p ↦ (p.2.property p.1).1) fun p ↦ (p.2.property p.1).2
  refine ⟨U, hU, hxS, hU₁, hU₂, ⟨fun p ↦ ⟨_, hGT p⟩, hGc.subtype_mk _⟩, fun w ↦ ?_, fun w ↦ ?_,
    fun t w hw ↦ ?_⟩
  · -- at `t = 0`, the map is the product chart of `e₂`
    obtain ⟨⟨h1, -⟩, -⟩ := w.property 0
    simp only [hA0] at h1
    refine Subtype.ext ?_
    simp only [ContinuousMap.coe_mk, coe_productChartInterior_apply, productChart_apply]
    simp only [Q, hA0, hΨ0 h1]
  · -- at `t = 1`, it is the product chart of `e`, whose first coordinate `e₂` keeps
    obtain ⟨⟨h1, h2⟩, -⟩ := w.property 1
    simp only [mem_preimage, hA1] at h1 h2
    refine Subtype.ext ?_
    simp only [ContinuousMap.coe_mk, coe_productChartInterior_apply, Q, hA1]
    have hΨe : Ψ w ∈ e.source := ((he.productChart_target ▸ Ψ.map_source h1) : _).1.1
    have hfst : (e₂ (Ψ w)).1 = (w : F × C).1 := by
      rw [he₂.fst_eq _ h2, ← he.fst_eq _ hΨe, ← he.productChart_symm_apply_fst, Ψ.left_inv h1]
    rw [← hfst, Prod.mk.eta, e₂.left_inv h2]
  · -- only `(0, x)` goes to `x`
    obtain ⟨⟨h1, h2⟩, h3⟩ := w.property t
    have hw' : e₂.symm (Q (t, w)) = x := congrArg Subtype.val hw
    have hQx : Q (t, w) = e₂ x := by rw [← hw', e₂.right_inv h3]
    have hv : (w : F × C).1 = 0 := by
      have := congrArg Prod.fst hQx
      simp only [Q] at this
      rw [this, he₂.fst_eq _ hx₂, ← (he₂.mem_iff hx₂).1 x.property]
    have hA' : A (t, w) = ((0 : F), (w : F × C).2) := by simp [A, hv]
    simp only [mem_preimage, hA'] at h1 h2
    rw [hΨ0 h1] at h2
    have hc : e₂ x = e₂ (w : F × C).2 := by
      rw [← hQx, ← he₂.mk_zero_snd_eq h2 (w : F × C).2.property]
      simp only [Q, hA', hΨ0 h1, hv]
    have hcx : (w : F × C).2 = x := Subtype.ext (e₂.injOn h2 hx₂ hc.symm)
    exact Prod.ext hv hcx

/-- **The product chart isomorphism does not depend on the normal slice chart.** For two normal
slice charts `e` and `e₂` of the same slice `C` with the same normal coordinate `ν`, and a point
`x` of `C` in both sources and in the manifold interior of `T`, the isomorphisms
`H_(b+a)(F × C, F × C ∖ {(0, x)}) ≅ Hₙ(T°, T° ∖ {x})` that their product charts give are equal.
Near `(0, x)` the product charts `(v, c) ↦ e⁻¹(v, (e c).2)` and `(v, c) ↦ e₂⁻¹(v, (e₂ c).2)` both
send `(0, c)` to `c` and have `ν` as first coordinate, and the straight-line homotopy
`(t, v, c) ↦ e₂⁻¹(v, (e₂ (e⁻¹(t v, (e c).2))).2)` joins them through maps that send no point but
`(0, x)` to `x`. -/
theorem localHomologyProductChartIso_eq (x : C) (hx : (x : T) ∈ e.source)
    (hx₂ : (x : T) ∈ e₂.source) (hxT : (x : T) ∈ I.interior T) :
    he.localHomologyProductChartIso k x hx hxT = he₂.localHomologyProductChartIso k x hx₂ hxT := by
  have : Nonempty C := ⟨x⟩
  obtain ⟨U, hU, hxU, hU₁, hU₂, G, hG₀, hG₁, hGx⟩ :=
    he.exists_productChart_homotopy he₂ x hx hx₂ hxT
  have hpre {e' : OpenPartialHomeomorph T (F × H')} (he' : IsNormalSliceChart I I' ν C e')
      (hx' : (x : T) ∈ e'.source) (hU' : U ⊆ he'.productChart.source) :
      (he'.productChartInterior.comp (ContinuousMap.inclusion hU')) ⁻¹'
        {⟨x, hxT⟩} ⊆ {⟨((0 : F), x), hxU⟩} := fun w hw ↦ by
    have h := mem_singleton_iff.1 (he'.productChartInterior_preimage_singleton hx' hxT hw)
    exact Subtype.ext (congrArg Subtype.val h :)
  refine Iso.ext ?_
  rw [← cancel_epi ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      hU.isOpenEmbedding_subtypeVal ⟨((0 : F), x), hxU⟩ (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx))), Category.assoc,
    localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom_of_le he k x
      hx hxT hU hxU hU₁ (hpre he hx hU₁), Category.assoc,
    localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom_of_le he₂ k x
      hx₂ hxT hU hxU hU₂ (hpre he₂ hx₂ hU₂)]
  refine (localHomologyMap_eq_of_homotopy (ModuleCat.of k k)
    { toContinuousMap := G, map_zero_left := hG₀, map_one_left := hG₁ }
    (fun t w hw hGw ↦ hw (Subtype.ext (hGx t w hGw))) _ _ _).symm

end ChartIndependence

variable [T2Space T] [ChartedSpace H' C]

/-- **The stalk isomorphism of a normal slice chart.** At a point `x` of `C` in the source of the
normal slice chart `e`, in the manifold interior of `T` and in that of `C` (for the charts
`SymplecticGeometry.IsNormalCoordinate.chartedSpace` of `C` the last two conditions agree), the
`k`-linear isomorphism between the stalk at `x` of the orientation sheaf of `T` and the tensor
product of the orientation line `k ⊗ o_F` of `F` with the stalk at `x` of the orientation sheaf of
`C`. It reads both stalks as local homology of the interiors
(`SymplecticGeometry.orientationSheafInteriorStalkIso`), the local homology of `T` at `x` through
the product chart (`SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso`), and splits
off the orientation line by the inverse of the cross product
(`SymplecticGeometry.orientationLineCrossEquiv`). The normal factor `F` comes first, as in the
cross product and in the normal slice chart; no sign enters beyond that of the cross product. -/
def orientationSheafStalkEquiv (x : C) (hx : (x : T) ∈ e.source)
    (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C) :
    (orientationSheaf k T I).presheaf.stalk (x : T) ≃ₗ[k]
      (k ⊗[ℤ] orientationModule F) ⊗[k] (orientationSheaf k C I').presheaf.stalk x :=
  (orientationSheafInteriorStalkIso k T I ⟨x, hxT⟩ ≪≫
      (he.localHomologyProductChartIso k x hx hxT).symm).toLinearEquiv ≪≫ₗ
    (orientationLineCrossEquiv k F x (finrank ℝ E')).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl k _)
      (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).toLinearEquiv.symm

/-- **The stalk isomorphism of a normal slice chart on germs.** Let `s` be a section of the
orientation sheaf of `T` over an open `U ∋ x`. Map the image of its germ at `x` under
`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv` to
`(k ⊗ o_F) ⊗ Hₐ(C, C ∖ {x}; k)` by `SymplecticGeometry.orientationSheafStalkIsoOfMemInterior` on
the second factor, and then by the cross product with the orientation line to
`H_(b+a)(F × C, F × C ∖ {(0, x)}; k)`. The result is the class that the product chart
(`SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso`) carries to the component of
`s` at `x`, in `Hₙ(T°, T° ∖ {x}; k)`. -/
theorem orientationLineCross_map_orientationSheafStalkEquiv_germ (x : C)
    (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C)
    (U : Opens T) (hxU : (x : T) ∈ U)
    (s : (orientationSheaf k T I).presheaf.obj (Opposite.op U)) :
    orientationLineCross k F x (finrank ℝ E')
        (TensorProduct.map LinearMap.id
          (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).hom.hom
          (he.orientationSheafStalkEquiv k x hx hxT hxC
            ((orientationSheaf k T I).presheaf.germ U x hxU s))) =
      (he.localHomologyProductChartIso k x hx hxT).inv
        ((eqToHom (congrArg (fun P ↦ P.obj (Opposite.op U)) (orientationSheaf_presheaf k T I)) ≫
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.kRestrict
            ((Opens.map (Opens.inclusion' (X := TopCat.of T) (I.interiorOpens T))).obj U)
            {⟨x, hxT⟩} (Set.singleton_subset_iff.2 hxU) ≫
          eqToHom (congrArg
            (fun P ↦ P.obj (Opposite.op ({⟨x, hxT⟩} : Compacts (TopCat.of (I.interior T)))))
            (orientationKSheaf_obj (ModuleCat.of k k) (I.interior T) E))) s) := by
  have h := ConcreteCategory.congr_hom
    (germ_orientationSheafInteriorStalkIso_hom k T I ⟨x, hxT⟩ U hxU) s
  rw [ConcreteCategory.comp_apply] at h
  refine Eq.trans ?_ (congrArg (he.localHomologyProductChartIso k x hx hxT).inv h)
  rw [orientationSheafStalkEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  -- on the second factor, `orientationSheafStalkIsoOfMemInterior` undoes its inverse
  have key (z : (k ⊗[ℤ] orientationModule F) ⊗[k]
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({x} : Set C) (finrank ℝ E')) :
      TensorProduct.map LinearMap.id
          (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).hom.hom
          (TensorProduct.congr (LinearEquiv.refl k _)
            (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).toLinearEquiv.symm z) = z :=
    -- `TensorProduct.congr` of two equivalences is `TensorProduct.map` of their maps
    (TensorProduct.congr (LinearEquiv.refl k _)
      (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).toLinearEquiv).apply_symm_apply z
  rw [key, ← coe_orientationLineCrossEquiv, LinearEquiv.apply_symm_apply]
  rw [Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply]

/-- **The stalk isomorphism does not depend on the normal slice chart.** Two normal slice charts
`e` and `e₂` of the same slice `C` with the same normal coordinate `ν`, at a point `x` of `C` in
both sources, in the manifold interior of `T` and in that of `C`, give the same isomorphism
`(orientationSheaf k T I)_x ≃ (k ⊗ o_F) ⊗ (orientationSheaf k C I')_x`: their product charts give
the same isomorphism of local homology
(`SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso_eq`). -/
theorem orientationSheafStalkEquiv_eq {e₂ : OpenPartialHomeomorph T (F × H')}
    (he₂ : IsNormalSliceChart I I' ν C e₂) (x : C) (hx : (x : T) ∈ e.source)
    (hx₂ : (x : T) ∈ e₂.source) (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C) :
    he.orientationSheafStalkEquiv k x hx hxT hxC =
      he₂.orientationSheafStalkEquiv k x hx₂ hxT hxC := by
  rw [orientationSheafStalkEquiv, orientationSheafStalkEquiv,
    he.localHomologyProductChartIso_eq k he₂ x hx hx₂ hxT]

end IsNormalSliceChart

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} [ChartedSpace H' C] (hν : IsNormalCoordinate I I' ν C)
include hν

variable (k : Type w) [CommRing k]

/-- **The normal factor of a slice on stalks.** For a slice `C` cut out by the normal coordinate
`ν : T → F`, at a point `x` of `C` in the manifold interior of `T` and in that of `C`, the
`k`-linear isomorphism `(orientationSheaf k T I)_x ≃ (k ⊗ o_F) ⊗ (orientationSheaf k C I')_x` of
`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv` for the normal slice chart
`SymplecticGeometry.IsNormalCoordinate.chart` that `ν` gives at `x`. Any other normal slice chart
at `x` gives the same isomorphism
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_eq`). -/
def orientationSheafStalkEquiv (x : C) (hxT : (x : T) ∈ I.interior T)
    (hxC : x ∈ I'.interior C) :
    (orientationSheaf k T I).presheaf.stalk (x : T) ≃ₗ[k]
      (k ⊗[ℤ] orientationModule F) ⊗[k] (orientationSheaf k C I').presheaf.stalk x :=
  (hν.isNormalSliceChart_chart x).orientationSheafStalkEquiv k x (hν.mem_chart_source x) hxT hxC

/-- The normal factor of a slice on stalks is the stalk isomorphism of any normal slice chart `e`
of `(ν, C)` whose source contains `x`. -/
theorem orientationSheafStalkEquiv_eq {e : OpenPartialHomeomorph T (F × H')}
    (he : IsNormalSliceChart I I' ν C e) (x : C) (hx : (x : T) ∈ e.source)
    (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C) :
    hν.orientationSheafStalkEquiv k x hxT hxC = he.orientationSheafStalkEquiv k x hx hxT hxC :=
  (hν.isNormalSliceChart_chart x).orientationSheafStalkEquiv_eq k he x _ hx hxT hxC

end IsNormalCoordinate

end SymplecticGeometry

end
