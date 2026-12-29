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

The last two steps, read forwards, need no slice: at an interior point `x` of any manifold `M`,
applying `SymplecticGeometry.orientationSheafStalkIsoOfMemInterior` on the second factor of
`(k ⊗ o_F) ⊗ (orientationSheaf k M I)_x` and then the cross product with the orientation line is
an isomorphism (`SymplecticGeometry.orientationLineCrossStalkEquiv`), and the slice isomorphism
ends with its inverse. The proofs about the slice isomorphism in `Slice/Equivariant.lean`,
`Slice/LocalHomeomorph.lean` and `Slice/Trans/Stalk.lean` use its injectivity.

The source `W` of the product chart is the set of `(u, d)` with `d` an interior point of `T` in
the source of `e` and `(u, (e d).2)` in the target of `e`, so its second coordinates lie in `C°`
when `C` has the charts `IsNormalCoordinate.chartedSpace`.

The normal factor `F` comes first, as in `SymplecticGeometry.orientationLineCross` and in the
normal slice charts, and no sign enters beyond the one of the cross product.
`SymplecticGeometry.IsNormalSliceChart.orientationLineCross_map_orientationSheafStalkEquiv_germ`
says what the isomorphism does to the germ at `x` of a section over an open `U ∋ x`, without
inverses but that of `localHomologyProductChartIso`
(`SymplecticGeometry.IsNormalSliceChart.orientationLineCross_map_orientationSheafStalkEquiv` says
the same for any element of the stalk, read in `Hₙ(T°, T° ∖ {x})`), which
`localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom`
reads without inverses. More generally, for a continuous `φ : X → F × C` that sends only one
point `x₀` to `(0, x)` and an open neighbourhood `U` of `x₀` that `φ` maps into `W`, the product
chart after `φ`, on `U`, has the map of local homology made of excision along `U`, the map
induced by `φ`, the change of degree and `localHomologyProductChartIso`
(`IsNormalSliceChart.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_productChart`).
On the slice itself, the map of `d ↦ (0, d)` followed by
`localHomologyProductChartIso` and the inclusion `T° → T` is the map of the inclusion `C → T`
(`IsNormalSliceChart.localHomologyMap_prodMk_comp_localHomologyProductChartIso_hom`), the case
`φ = (0, id)` on `C`.

For the charts `IsNormalCoordinate.chartedSpace` of `C`, the same isomorphism can also be read
through the product chart on the open set `W' ⊆ F × C°` of the pairs `(u, y)` with `(u, y)` in
`W`, which the twisted slice isomorphism uses: at a point `y` of `C°` in the source of `e`, the
map of local homology of that product chart is excision along `W' ⊆ F × C°`, the map induced by
`id × Subtype.val : F × C° → F × C`, the change of degree and `localHomologyProductChartIso`
(`SymplecticGeometry.IsNormalSliceChart.localHomologyMap_productChartInteriorSlice`). This is a
case of the statement for `φ = id × j`, with any continuous `j : X → C` that sends only one
point to `x`, and any open `U ⊆ F × X` that `id × j` maps into `W`
(`IsNormalSliceChart.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_prodMap`).
Read through `W'`, the stalk isomorphism sends the class that the product chart on `W'` makes of
the cross product `l × c` of `l ∈ k ⊗ o_F` with `c ∈ Hₐ(C°, C° ∖ {y})` to `l ⊗ c`, with `c` read
in the stalk of the orientation sheaf of `C`
(`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv_productChartInteriorSlice`);
the proof moves `id × Subtype.val` across the cross product
(`SymplecticGeometry.localHomologyMap_subtypeVal_comp_orientationLineCross`).

Two normal slice charts `e` and `e₂` of slices `C` and `C₂` of `T` can be compared through maps
`g : F × C → F₂ × C₂` and `r : T° → T°` with `Ψ₂ ∘ g = r ∘ Ψ` on the source of the product chart
`Ψ` of `e`, where `Ψ₂` is that of `e₂`: then `localHomologyProductChartIso` of `e`, followed by
the map of `r`, is the map of `g`, followed by the change of degree and
`localHomologyProductChartIso` of `e₂`
(`SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso_hom_comp_localHomologyMap_eq`).
The comparison also holds for a map `m` defined only on an open neighbourhood `U` of `(0, x)` in
the source of `Ψ`, after excision onto `U`
(`IsNormalSliceChart.localHomologyProductChartIso_hom_comp_localHomologyMap_eq_of_le`).

The isomorphism does not depend on the normal slice chart: two normal slice charts `e` and `e₂`
of `(ν, C)` with `x` in both sources give the same isomorphism
(`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv_eq`), because their product
charts give the same isomorphism of local homology
(`SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso_eq`). The same holds for two
normal slice charts of `(ν, C)` for two models of the slice, on vector spaces `E'` and `E₂` of the
same dimension, up to the change of degree `dim F + dim E' = dim F + dim E₂`
(`SymplecticGeometry.IsNormalSliceChart.eqToHom_comp_localHomologyProductChartIso_hom`). Both
product charts send `(0, c)` to `c` and have `ν` as first coordinate, so near `(0, x)` the map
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
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps `ψ_IJ`,
  which needs a comparison of the orientation sheaf of the zero set of `s_(J∖I)` in `X_J^reg` over
  `X_I^reg`, a slice, with that of `X_J^reg` twisted by the orientation line of `E_(J∖I)`, here for
  a general slice) and Definition A.6.2 (the orientation sheaf of a manifold).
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

section CrossStalk

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- **The cross product with the orientation line, on a stalk of the orientation sheaf.** At a
point `x` of the manifold interior of `M`, the `k`-linear isomorphism
`(k ⊗ o_F) ⊗ (orientationSheaf k M I)_x ≃ H_(b+a)(F × M, F × M ∖ {(0, x)}; k)`, with `a = dim E`
and `b = dim F`: it reads the stalk at `x` as `Hₐ(M, M ∖ {x}; k)` by
`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior` on the second factor, and then takes
the cross product with the orientation line of `F`
(`SymplecticGeometry.orientationLineCrossEquiv`). -/
def orientationLineCrossStalkEquiv (x : I.interior M) :
    (k ⊗[ℤ] orientationModule F) ⊗[k] (orientationSheaf k M I).presheaf.stalk (x : M) ≃ₗ[k]
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({((0 : F), (x : M))} : Set (F × M))
        (finrank ℝ F + finrank ℝ E) :=
  (orientationSheafStalkIsoOfMemInterior k M I x).toLinearEquiv.lTensor _ ≪≫ₗ
    orientationLineCrossEquiv k F (x : M) (finrank ℝ E)

/-- The linear map underlying `SymplecticGeometry.orientationLineCrossStalkEquiv` is
`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior` on the second factor followed by the
cross product with the orientation line (`SymplecticGeometry.orientationLineCross`). -/
theorem toLinearMap_orientationLineCrossStalkEquiv (x : I.interior M) :
    (orientationLineCrossStalkEquiv k F I x : _ →ₗ[k] _) =
      orientationLineCross k F (x : M) (finrank ℝ E) ∘ₗ
        (orientationSheafStalkIsoOfMemInterior k M I x).hom.hom.lTensor _ :=
  TensorProduct.ext' fun u v ↦ by simp [orientationLineCrossStalkEquiv]

/-- `SymplecticGeometry.orientationLineCrossStalkEquiv` sends `z` to the cross product with the
orientation line of the image of `z` under
`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior` on the second factor. -/
@[simp]
theorem orientationLineCrossStalkEquiv_apply (x : I.interior M)
    (z : (k ⊗[ℤ] orientationModule F) ⊗[k] (orientationSheaf k M I).presheaf.stalk (x : M)) :
    orientationLineCrossStalkEquiv k F I x z =
      orientationLineCross k F (x : M) (finrank ℝ E)
        ((orientationSheafStalkIsoOfMemInterior k M I x).hom.hom.lTensor _ z) :=
  LinearMap.congr_fun (toLinearMap_orientationLineCrossStalkEquiv k F I x) z

end CrossStalk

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

/-- **A map into the source of the product chart, read on local homology.** Let `x` be a point of
`C` in the source of `e` and in the manifold interior `T°` of `T`, let `φ : X → F × C` be a
continuous map that sends no point other than `x₀` to `(0, x)`, and let `U ⊆ X` be an open
neighbourhood of `x₀` that `φ` maps into the source of the product chart. Let `g : U → T°` be the
product chart after `φ`, sending no point other than `x₀` to `x`. Then the map of local homology of
`g` at `x₀` is excision along `U ⊆ X`, followed by the map of local homology of `φ`, the change of
degree, and `localHomologyProductChartIso`. -/
theorem localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_productChart
    (x : C) (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T) {X : Type w}
    [TopologicalSpace X] [T1Space X] (φ : C(X, F × C)) {x₀ : X}
    (hφ : φ ⁻¹' {((0 : F), x)} ⊆ {x₀}) {U : Set X} (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hUφ : haveI : Nonempty C := ⟨x⟩; ∀ p ∈ U, φ p ∈ he.productChart.source)
    (g : C(U, I.interior T))
    (hgφ : haveI : Nonempty C := ⟨x⟩; ∀ p : U, (g p : T) = he.productChart (φ p))
    (hg : g ⁻¹' {⟨x, hxT⟩} ⊆ {⟨x₀, hx₀U⟩}) :
    haveI : Nonempty C := ⟨x⟩
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hU.isOpenEmbedding_subtypeVal
        ⟨x₀, hx₀U⟩ (finrank ℝ E)).hom ≫
      localHomologyMap (ModuleCat.of k k) φ (S := {x₀}) (T := {((0 : F), x)}) hφ (finrank ℝ E) ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx)) ≫
      (he.localHomologyProductChartIso k x hx hxT).hom =
      localHomologyMap (ModuleCat.of k k) g (S := {⟨x₀, hx₀U⟩}) (T := {⟨x, hxT⟩}) hg
        (finrank ℝ E) := by
  have : Nonempty C := ⟨x⟩
  -- the map `U → W` induced by `φ`
  let f : C(U, he.productChart.source) := ⟨fun p ↦ ⟨φ p, hUφ p p.property⟩, by fun_prop⟩
  have hf : f ⁻¹' {⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩} ⊆
      {⟨x₀, hx₀U⟩} := fun p hp ↦ Subtype.ext (hφ (congrArg Subtype.val (mem_singleton_iff.1 hp)))
  -- excision onto `U` followed by `φ` is `f` followed by excision onto `W`
  rw [reassoc_of% (localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap (ModuleCat.of k k)
      hU.isOpenEmbedding_subtypeVal he.productChart.open_source.isOpenEmbedding_subtypeVal _ _
      (F := φ) (fun _ ↦ rfl) hf hφ _),
    he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom k x hx hxT,
    localHomologyMap_comp]
  -- on `U`, `g` is the product chart after `f`
  exact localHomologyMap_congr _ (ContinuousMap.ext fun p ↦ Subtype.ext
    ((he.coe_productChartInterior_apply (f p)).trans (hgφ p).symm) :
      he.productChartInterior.comp f = g) _ _

/-- **The product chart isomorphism on the slice itself.** For a point `x` of `C` in the source
of `e` and in the manifold interior `T°`, the map of local homology of `C → F × C`, `d ↦ (0, d)`,
followed by the change of degree, `localHomologyProductChartIso` and the map of the inclusion
`T° → T`, is the map of local homology of the inclusion `C → T`, all in degree `n = dim E`. The
product chart sends `(0, d)` to `d`. -/
theorem localHomologyMap_prodMk_comp_localHomologyProductChartIso_hom (x : C)
    (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T) :
    localHomologyMap (ModuleCat.of k k)
        ((ContinuousMap.const C (0 : F)).prodMk (ContinuousMap.id C))
        (S := {x}) (T := {((0 : F), x)})
        (fun _ h ↦ congrArg Prod.snd (mem_singleton_iff.1 h)) (finrank ℝ E) ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx)) ≫ (he.localHomologyProductChartIso k x hx hxT).hom ≫
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal (I.interior T))
        (S := {(⟨x, hxT⟩ : I.interior T)}) (T := {(x : T)}) (by rintro _ h; exact Subtype.ext h)
        (finrank ℝ E) =
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal C)
        (S := {x}) (T := {(x : T)}) (by rintro _ h; exact Subtype.ext h)
        (finrank ℝ E) := by
  have : Nonempty C := ⟨x⟩
  -- the open set `V ⊆ C` of the points `d` with `(0, d)` in the source `W` of the product chart,
  -- and the product chart after `d ↦ (0, d)`, a map `V → T°`
  set V : Set C := (fun d ↦ ((0 : F), d)) ⁻¹' he.productChart.source
  have hV : IsOpen V := he.productChart.open_source.preimage (by fun_prop)
  have hxV : x ∈ V := he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩
  let g : C(V, I.interior T) :=
    he.productChartInterior.comp ⟨fun d ↦ ⟨((0 : F), d), d.property⟩, by fun_prop⟩
  have hg : g ⁻¹' {⟨x, hxT⟩} ⊆ {⟨x, hxV⟩} := fun d hd ↦ Subtype.ext
    (congrArg (fun q : he.productChart.source ↦ (q : F × C).2)
      (he.productChartInterior_preimage_singleton hx hxT hd))
  rw [← cancel_epi (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      hV.isOpenEmbedding_subtypeVal ⟨x, hxV⟩ (finrank ℝ E)).hom,
    reassoc_of% (he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_productChart k x
      hx hxT ((ContinuousMap.const C (0 : F)).prodMk (ContinuousMap.id C))
      (fun _ h ↦ congrArg Prod.snd (mem_singleton_iff.1 h)) hV hxV (fun _ hd ↦ hd) g
      (fun _ ↦ he.coe_productChartInterior_apply _) hg),
    localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal, localHomologyMap_comp, localHomologyMap_comp]
  -- on `V`, the product chart after `d ↦ (0, d)` is the inclusion
  exact localHomologyMap_congr _ (ContinuousMap.ext fun d ↦
    ((he.coe_productChartInterior_apply _).trans
      (he.productChart_apply_zero (he.mk_zero_mem_productChart_source_iff.1 d.property).1))) _ _

/-- **The product chart read through `id × j`.** Let `x` be a point of `C` in the source of `e`
and in the manifold interior `T°` of `T`, let `j : X → C` be a continuous map that sends no point
other than `x₀` to `x`, and let `U ⊆ F × X` be an open neighbourhood of `(0, x₀)` that `id × j`
maps into the source of the product chart. Let `g : U → T°` be the product chart after `id × j`.
Then the map of local homology of `g` at `(0, x₀)` is excision along `U ⊆ F × X`, followed by the
map of local homology of `id × j : F × X → F × C`, the change of degree, and
`localHomologyProductChartIso`. -/
theorem localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_prodMap (x : C)
    (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T) {X : Type w} [TopologicalSpace X]
    [T1Space X] (j : C(X, C)) {x₀ : X} (hj : j ⁻¹' {x} ⊆ {x₀}) {U : Set (F × X)} (hU : IsOpen U)
    (hx₀U : ((0 : F), x₀) ∈ U)
    (hUj : haveI : Nonempty C := ⟨x⟩; ∀ p ∈ U, (p.1, j p.2) ∈ he.productChart.source)
    (g : C(U, I.interior T))
    (hgj : haveI : Nonempty C := ⟨x⟩
      ∀ p : U, (g p : T) = he.productChart ((p : F × X).1, j (p : F × X).2)) :
    haveI : Nonempty C := ⟨x⟩
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hU.isOpenEmbedding_subtypeVal
        ⟨((0 : F), x₀), hx₀U⟩ (finrank ℝ E)).hom ≫
      localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id F).prodMap j)
        (S := {((0 : F), x₀)}) (T := {((0 : F), x)})
        (ContinuousMap.preimage_id_prodMap_singleton_subset j 0 hj)
        (finrank ℝ E) ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx)) ≫
      (he.localHomologyProductChartIso k x hx hxT).hom =
      localHomologyMap (ModuleCat.of k k) g
        (he.preimage_singleton_subset_of_coe_eq_productChart hx hxT j hj hx₀U hUj g hgj)
        (finrank ℝ E) := by
  have : Nonempty C := ⟨x⟩
  exact he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_productChart
    k x hx hxT ((ContinuousMap.id F).prodMap j) _ hU hx₀U hUj g hgj _

/-- **The product charts over `C°` and over `C` read the local homology of `T` alike.** Let `ν`
be a normal coordinate of `C`, give `C` the charts `IsNormalCoordinate.chartedSpace`, and let `y`
be a point of the manifold interior `C°` whose image `x` in `T` lies in the source of `e` (a point
of `V_e`, `IsNormalCoordinate.interiorSliceSource`) and in the manifold interior `T°`. Then the map
of local homology at `(0, y)` of the product chart `W' → T°` on `W' ⊆ F × C°`
(`IsNormalSliceChart.productChartInteriorSlice`) is excision along `W' ⊆ F × C°`, followed by the
map of local homology of `id × Subtype.val : F × C° → F × C`, the change of degree, and
`localHomologyProductChartIso`, which reads the local homology of `T` at `x` through the product
chart on `W ⊆ F × C`. -/
theorem localHomologyMap_productChartInteriorSlice (h : IsNormalCoordinate I I' ν C)
    (y : letI := h.chartedSpace; I'.interior C)
    (hx : ((y : C) : T) ∈ e.source) (hxT : ((y : C) : T) ∈ I.interior T) :
    letI := h.chartedSpace
    haveI : Nonempty C := ⟨y⟩
    localHomologyMap (ModuleCat.of k k) (productChartInteriorSlice h he)
        (productChartInteriorSlice_preimage_singleton h he y hx hxT) (finrank ℝ E) =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (productChartInteriorSource h he).isOpenEmbedding'
          ⟨((0 : F), y), mk_zero_mem_productChartInteriorSource h he y
            ((h.mem_interiorSliceSource_iff y).2 hx)⟩ (finrank ℝ E)).hom ≫
        localHomologyMap (ModuleCat.of k k)
          ((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal (I'.interior C)))
          (ContinuousMap.preimage_id_prodMap_singleton_subset _ 0
            (ContinuousMap.preimage_subtypeVal_singleton _ y).le)
          (finrank ℝ E) ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), (y : C))} : Set (F × C)))
          (he.finrank_eq_add hx)) ≫
        (he.localHomologyProductChartIso k y hx hxT).hom := by
  let := h.chartedSpace
  have : Nonempty C := ⟨y⟩
  exact (he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_prodMap k y hx hxT
    (ContinuousMap.subtypeVal (I'.interior C)) (ContinuousMap.preimage_subtypeVal_singleton _ y).le
    (productChartInteriorSource h he).isOpen _
    (fun p hp ↦ (mem_productChartInteriorSource_iff h he p).1 hp)
    (productChartInteriorSlice h he) (coe_productChartInteriorSlice_apply h he)).symm

end LocalHomology

section ChartIndependence

variable [T1Space T]

/-- Excision onto an open neighbourhood `U ⊆ W` of `(0, x)` in the source `W` of the product chart,
followed by the change of degree and by `localHomologyProductChartIso`, is the map of local
homology of the product chart restricted to `U`. -/
theorem localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom_of_le
    (x : C) (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T) {U : Set (F × C)}
    (hU : IsOpen U) (hxU : ((0 : F), x) ∈ U)
    (hUs : haveI : Nonempty C := ⟨x⟩; U ⊆ he.productChart.source) :
    haveI : Nonempty C := ⟨x⟩
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hU.isOpenEmbedding_subtypeVal
        ⟨((0 : F), x), hxU⟩ (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx)) ≫ (he.localHomologyProductChartIso k x hx hxT).hom =
      localHomologyMap (M := U) (N := I.interior T) (S := {⟨((0 : F), x), hxU⟩})
        (T := {⟨x, hxT⟩}) (ModuleCat.of k k)
        (he.productChartInterior.comp (ContinuousMap.inclusion hUs))
        (he.preimage_singleton_subset_of_coe_eq_productChart hx hxT id (fun _ h ↦ h) hxU
          (fun _ hp ↦ hUs hp) _ (fun _ ↦ he.coe_productChartInterior_apply _))
        (finrank ℝ E) := by
  have : Nonempty C := ⟨x⟩
  rw [localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal_of_subset _ _
      he.productChart.open_source.isOpenEmbedding_subtypeVal hUs, Category.assoc,
    he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom,
    localHomologyMap_comp]

/-- **Comparing the product charts of two normal slice charts, on an open set.** Let `e₂` be a
second normal slice chart of a slice `C₂` of `T`, with normal coordinate `ν₂ : T → F₂`, and let
`x` and `x₂` be points of `C` and `C₂` in the sources of `e` and `e₂` and in the manifold interior
`T°`. Let `U ⊆ W` be an open neighbourhood of `(0, x)` in the source `W` of the product chart `Ψ`
of `e`, let `m : U → W₂` be a continuous map into the source `W₂` of the product chart `Ψ₂` of
`e₂` that sends no point other than `(0, x)` to `(0, x₂)`, and let `r : T° → T°` be a continuous
map that sends no point other than `x` to `x₂`, with `Ψ₂ ∘ m = r ∘ Ψ` on `U`. Then excision onto
`U`, followed by the change of degree, the local homology isomorphism of `Ψ` at `x` and the map
of `r`, is the map of `m`, followed by excision onto `W₂`, the change of degree and the local
homology isomorphism of `Ψ₂` at `x₂`. -/
theorem localHomologyProductChartIso_hom_comp_localHomologyMap_eq_of_le
    {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {F₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {ν₂ : T → F₂} {C₂ : Set T} {e₂ : OpenPartialHomeomorph T (F₂ × H₂)}
    (he₂ : IsNormalSliceChart I I₂ ν₂ C₂ e₂)
    (x : C) (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T)
    (x₂ : C₂) (hx₂ : (x₂ : T) ∈ e₂.source) (hx₂T : (x₂ : T) ∈ I.interior T)
    {U : Set (F × C)} (hU : IsOpen U) (hxU : ((0 : F), x) ∈ U)
    (hUs : haveI : Nonempty C := ⟨x⟩; U ⊆ he.productChart.source)
    (m : haveI : Nonempty C₂ := ⟨x₂⟩; C(U, he₂.productChart.source))
    (hm : haveI : Nonempty C₂ := ⟨x₂⟩
      m ⁻¹' {⟨((0 : F₂), x₂), he₂.mk_zero_mem_productChart_source_iff.2 ⟨hx₂, hx₂T⟩⟩} ⊆
        {⟨((0 : F), x), hxU⟩})
    (r : C(I.interior T, I.interior T)) (hr : r ⁻¹' {⟨x₂, hx₂T⟩} ⊆ {⟨x, hxT⟩})
    (hmr : haveI : Nonempty C := ⟨x⟩; haveI : Nonempty C₂ := ⟨x₂⟩
      ∀ p : U, (r (he.productChartInterior (ContinuousMap.inclusion hUs p)) : T) =
        he₂.productChart (m p)) :
    haveI : Nonempty C := ⟨x⟩
    haveI : Nonempty C₂ := ⟨x₂⟩
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hU.isOpenEmbedding_subtypeVal
        ⟨((0 : F), x), hxU⟩ (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx)) ≫ (he.localHomologyProductChartIso k x hx hxT).hom ≫
        -- the points are given explicitly: inferring them from `hr` and `hm` here times out
        localHomologyMap (S := {(⟨x, hxT⟩ : I.interior T)}) (T := {(⟨x₂, hx₂T⟩ : I.interior T)})
          (ModuleCat.of k k) r hr (finrank ℝ E) =
      localHomologyMap (S := {(⟨((0 : F), x), hxU⟩ : U)})
          (T := {(⟨((0 : F₂), x₂), he₂.mk_zero_mem_productChart_source_iff.2 ⟨hx₂, hx₂T⟩⟩ :
            he₂.productChart.source)}) (ModuleCat.of k k) m hm (finrank ℝ E) ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          he₂.productChart.open_source.isOpenEmbedding_subtypeVal
          (⟨((0 : F₂), x₂), he₂.mk_zero_mem_productChart_source_iff.2 ⟨hx₂, hx₂T⟩⟩ :
            he₂.productChart.source) (finrank ℝ E)).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F₂), x₂)} : Set (F₂ × C₂)))
          (he₂.finrank_eq_add hx₂)) ≫ (he₂.localHomologyProductChartIso k x₂ hx₂ hx₂T).hom := by
  have : Nonempty C := ⟨x⟩
  have : Nonempty C₂ := ⟨x₂⟩
  rw [reassoc_of%
      (he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom_of_le
        k x hx hxT hU hxU hUs),
    he₂.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom,
    localHomologyMap_comp, localHomologyMap_comp]
  exact localHomologyMap_congr _ (ContinuousMap.ext fun p : U ↦ Subtype.ext
    ((hmr p).trans (he₂.coe_productChartInterior_apply (m p)).symm)) _ _

/-- **Comparing the product charts of two normal slice charts.** Let `e₂` be a second normal slice
chart of a slice `C₂` of `T`, with normal coordinate `ν₂ : T → F₂`, let `x` and `x₂` be points of
`C` and `C₂` in the sources of `e` and `e₂` and in the manifold interior `T°`, and let
`g : F × C → F₂ × C₂` and `r : T° → T°` be continuous maps that send no point other than `(0, x)`
and `x` to `(0, x₂)` and `x₂`. Suppose that `g` maps the source of the product chart `Ψ` of `e`
into that of the product chart `Ψ₂` of `e₂`, with `Ψ₂ ∘ g = r ∘ Ψ` there. Then the local homology
isomorphism of `Ψ` at `x` followed by the map of `r` is the map of `g` at `(0, x)`, followed by
the change of degree `dim F + dim E' = dim F₂ + dim E₂` (both are `dim E`) and the local homology
isomorphism of `Ψ₂` at `x₂`. -/
theorem localHomologyProductChartIso_hom_comp_localHomologyMap_eq
    {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {F₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {ν₂ : T → F₂} {C₂ : Set T} {e₂ : OpenPartialHomeomorph T (F₂ × H₂)}
    (he₂ : IsNormalSliceChart I I₂ ν₂ C₂ e₂)
    (x : C) (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T)
    (x₂ : C₂) (hx₂ : (x₂ : T) ∈ e₂.source) (hx₂T : (x₂ : T) ∈ I.interior T)
    (g : C(F × C, F₂ × C₂)) (hg : g ⁻¹' {((0 : F₂), x₂)} ⊆ {((0 : F), x)})
    (r : C(I.interior T, I.interior T)) (hr : r ⁻¹' {⟨x₂, hx₂T⟩} ⊆ {⟨x, hxT⟩})
    (hgs : haveI : Nonempty C := ⟨x⟩; haveI : Nonempty C₂ := ⟨x₂⟩
      ∀ p ∈ he.productChart.source, g p ∈ he₂.productChart.source)
    (hgr : haveI : Nonempty C := ⟨x⟩; haveI : Nonempty C₂ := ⟨x₂⟩
      ∀ p : he.productChart.source, (r (he.productChartInterior p) : T) = he₂.productChart (g p)) :
    (he.localHomologyProductChartIso k x hx hxT).hom ≫
        localHomologyMap (ModuleCat.of k k) r hr (finrank ℝ E) =
      localHomologyMap (ModuleCat.of k k) g hg (finrank ℝ F + finrank ℝ E') ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F₂), x₂)} : Set (F₂ × C₂)))
          ((he.finrank_eq_add hx).symm.trans (he₂.finrank_eq_add hx₂))) ≫
        (he₂.localHomologyProductChartIso k x₂ hx₂ hx₂T).hom := by
  have : Nonempty C := ⟨x⟩
  have : Nonempty C₂ := ⟨x₂⟩
  -- the map `W → W₂` between the sources of the product charts induced by `g`
  let m : C(he.productChart.source, he₂.productChart.source) :=
    ⟨fun p ↦ ⟨g p, hgs _ p.property⟩, by fun_prop⟩
  have hm : m ⁻¹' {⟨((0 : F₂), x₂), he₂.mk_zero_mem_productChart_source_iff.2 ⟨hx₂, hx₂T⟩⟩} ⊆
      {⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩} := fun p hp ↦
    Subtype.ext (hg (congrArg Subtype.val (mem_singleton_iff.1 hp)))
  rw [← cancel_epi ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      he.productChart.open_source.isOpenEmbedding_subtypeVal
      ⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩ _).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx))),
    Category.assoc, Category.assoc,
    he.localHomologyProductChartIso_hom_comp_localHomologyMap_eq_of_le
      k he₂ x hx hxT x₂ hx₂ hx₂T he.productChart.open_source _ subset_rfl m hm r hr hgr,
    ← eqToHom_naturality_assoc (fun d ↦ localHomologyMap (ModuleCat.of k k) g hg d)
      (he.finrank_eq_add hx),
    eqToHom_trans_assoc,
    localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_assoc (ModuleCat.of k k) _
      he₂.productChart.open_source.isOpenEmbedding_subtypeVal _ _ (f := m) (fun _ ↦ rfl) hm]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T1Space T] in
/-- The homotopy between the product chart `Ψ` of `e` and that of a second chart `e₂`, read in
`e₂`: `(t, v, c) ↦ (v, (e₂ (Ψ (t v, c))).2)`. -/
private def chartHomotopyRead [Nonempty C] {H₂ : Type*} [TopologicalSpace H₂]
    (e₂ : OpenPartialHomeomorph T (F × H₂)) (p : unitInterval × (F × C)) : F × H₂ :=
  (p.2.1, (e₂ (he.productChart ((p.1 : ℝ) • p.2.1, p.2.2))).2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T1Space T] in
/-- The set of `(t, v, c)` on which `chartHomotopyRead` is defined and lands in the target
of `e₂`. -/
private def chartHomotopyDomain [Nonempty C] {H₂ : Type*} [TopologicalSpace H₂]
    (e₂ : OpenPartialHomeomorph T (F × H₂)) :
    Set (unitInterval × (F × C)) :=
  (fun p ↦ ((p.1 : ℝ) • p.2.1, p.2.2)) ⁻¹'
      (he.productChart.source ∩ he.productChart ⁻¹' e₂.source) ∩
    he.chartHomotopyRead e₂ ⁻¹' e₂.target

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T1Space T] in
private theorem isOpen_chartHomotopyDomain_and_continuousOn [Nonempty C] {H₂ : Type*}
    [TopologicalSpace H₂] (e₂ : OpenPartialHomeomorph T (F × H₂)) :
    IsOpen (he.chartHomotopyDomain e₂) ∧
      ContinuousOn (he.chartHomotopyRead e₂) (he.chartHomotopyDomain e₂) := by
  unfold chartHomotopyDomain chartHomotopyRead
  set Ψ := he.productChart
  let A : unitInterval × (F × C) → F × C := fun p ↦ ((p.1 : ℝ) • p.2.1, p.2.2)
  have hA : Continuous A :=
    ((continuous_subtypeVal.comp continuous_fst).smul continuous_snd.fst).prodMk
      continuous_snd.snd
  let S₀ : Set (unitInterval × (F × C)) := A ⁻¹' (Ψ.source ∩ Ψ ⁻¹' e₂.source)
  have hS₀ : IsOpen S₀ :=
    (Ψ.continuousOn.isOpen_inter_preimage Ψ.open_source e₂.open_source).preimage hA
  have hQ : ContinuousOn (fun p : unitInterval × (F × C) ↦ (p.2.1, (e₂ (Ψ (A p))).2)) S₀ :=
    continuous_snd.fst.continuousOn.prodMk ((e₂.continuousOn.comp
      (Ψ.continuousOn.comp hA.continuousOn fun _ (hp : _ ∈ S₀) ↦ hp.1)
        fun _ (hp : _ ∈ S₀) ↦ hp.2).snd)
  exact ⟨hQ.isOpen_inter_preimage hS₀ e₂.open_target, hQ.mono inter_subset_left⟩

section Homotopy

variable {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {e₂ : OpenPartialHomeomorph T (F × H₂)} (he₂ : IsNormalSliceChart I I₂ ν C e₂)
include he₂

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T1Space T] in
private theorem mk_mk_zero_mem_chartHomotopyDomain [Nonempty C] {x : C}
    (hx : (x : T) ∈ e.source) (hx₂ : (x : T) ∈ e₂.source) (hxT : (x : T) ∈ I.interior T)
    (t : unitInterval) : (t, ((0 : F), x)) ∈ he.chartHomotopyDomain e₂ := by
  have hΨ := he.productChart_apply_zero hx
  simp only [chartHomotopyDomain, chartHomotopyRead, mem_inter_iff, mem_preimage, smul_zero, hΨ]
  refine ⟨⟨he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩, hx₂⟩, ?_⟩
  rw [he₂.mk_zero_snd_eq hx₂ x.property]
  exact e₂.map_source hx₂

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T1Space T] in
/-- At `t = 0` the homotopy is the product chart of `e₂`. -/
private theorem chartHomotopy_zero [Nonempty C] {w : F × C}
    (hw : ((0 : unitInterval), w) ∈ he.chartHomotopyDomain e₂) :
    w ∈ he₂.productChart.source ∧
      e₂.symm (he.chartHomotopyRead e₂ (0, w)) = he₂.productChart w := by
  simp only [chartHomotopyDomain, chartHomotopyRead, mem_inter_iff, mem_preimage,
    Icc.coe_zero, zero_smul] at hw ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw
  have hd := he.mk_zero_mem_productChart_source_iff.1 h1
  rw [he.productChart_apply_zero hd.1] at h2 h3 ⊢
  rw [he₂.mem_productChart_source_iff, he₂.productChart_apply]
  exact ⟨⟨⟨h2, hd.2⟩, h3⟩, rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T1Space T] in
/-- At `t = 1` the homotopy is the product chart of `e`, whose first coordinate `e₂` keeps. -/
private theorem chartHomotopy_one [Nonempty C] {w : F × C}
    (hw : ((1 : unitInterval), w) ∈ he.chartHomotopyDomain e₂) :
    w ∈ he.productChart.source ∧
      e₂.symm (he.chartHomotopyRead e₂ (1, w)) = he.productChart w := by
  simp only [chartHomotopyDomain, chartHomotopyRead, mem_inter_iff, mem_preimage,
    Icc.coe_one, one_smul, Prod.mk.eta] at hw ⊢
  obtain ⟨⟨h1, h2⟩, -⟩ := hw
  refine ⟨h1, ?_⟩
  rw [← he.apply_productChart_fst h1, he.fst_eq _ (he.productChart_mem_source h1),
    ← he₂.fst_eq _ h2, Prod.mk.eta, e₂.left_inv h2]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T1Space T] in
/-- The homotopy takes its values in the manifold interior of `T`. -/
private theorem chartHomotopy_mem_interior [Nonempty C] {p : unitInterval × (F × C)}
    (hp : p ∈ he.chartHomotopyDomain e₂) :
    e₂.symm (he.chartHomotopyRead e₂ p) ∈ I.interior T := by
  simp only [chartHomotopyDomain, chartHomotopyRead, mem_inter_iff, mem_preimage] at hp ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  rw [he₂.mem_interior_iff _ (e₂.map_target h3), e₂.right_inv h3, ← he₂.mem_interior_iff _ h2]
  exact he.productChart_mem_interior h1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T1Space T] in
/-- The homotopy sends no point but `(t, 0, x)` to a point `x` of the slice. -/
private theorem chartHomotopy_eq_mk_zero [Nonempty C] {x : C} (hx₂ : (x : T) ∈ e₂.source)
    {p : unitInterval × (F × C)} (hp : p ∈ he.chartHomotopyDomain e₂)
    (hpx : e₂.symm (he.chartHomotopyRead e₂ p) = x) : p.2 = ((0 : F), x) := by
  simp only [chartHomotopyDomain, chartHomotopyRead, mem_inter_iff, mem_preimage] at hp hpx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have hQx : (p.2.1, (e₂ (he.productChart ((p.1 : ℝ) • p.2.1, p.2.2))).2) = e₂ x := by
    rw [← hpx, e₂.right_inv h3]
  have hv : p.2.1 = 0 := by
    rw [congrArg Prod.fst hQx, he₂.fst_eq _ hx₂]
    exact (he₂.mem_iff hx₂).1 x.property
  simp only [hv, smul_zero] at h1 h2 hQx
  rw [he.productChart_apply_zero (he.mk_zero_mem_productChart_source_iff.1 h1).1] at h2 hQx
  have hc : e₂ x = e₂ p.2.2 := by rw [← hQx, ← he₂.mk_zero_snd_eq h2 p.2.2.property]
  exact Prod.ext hv (Subtype.ext (e₂.injOn h2 hx₂ hc.symm))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T1Space T] in
/-- The homotopy between the product charts of two normal slice charts `e` and `e₂` near
`(0, x)`: on an open neighbourhood `U` of `(0, x)` in the sources of both, the map
`(t, v, c) ↦ e₂⁻¹(v, (e₂ (e⁻¹(t v, (e c).2))).2)`, which scales the normal coordinate by `t`
inside the product chart of `e`, runs from the product chart of `e₂` to that of `e`, and sends no
point but `(0, x)` to `x`. -/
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
  obtain ⟨hD, hR⟩ := he.isOpen_chartHomotopyDomain_and_continuousOn e₂
  -- `U` is the set of `w` with `(t, w)` in the domain for every `t`, open since `[0, 1]` is compact
  let U : Set (F × C) := {w | ∀ t, (t, w) ∈ he.chartHomotopyDomain e₂}
  have hU : IsOpen U := by
    have hc := isClosedMap_snd_of_compactSpace (X := unitInterval) _ hD.isClosed_compl
    rw [← isClosed_compl_iff]
    convert hc using 1
    ext w
    simp only [U, mem_compl_iff, mem_ofPred_eq, not_forall, mem_image, Prod.exists,
      exists_eq_right]
  have hGc : Continuous fun p : unitInterval × U ↦ e₂.symm (he.chartHomotopyRead e₂ (p.1, p.2)) :=
    e₂.continuousOn_symm.comp_continuous
      (hR.comp_continuous (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
        fun p ↦ p.2.property p.1) fun p ↦ (p.2.property p.1).2
  refine ⟨U, hU, he.mk_mk_zero_mem_chartHomotopyDomain he₂ hx hx₂ hxT,
    fun w hw ↦ (he.chartHomotopy_one he₂ (hw 1)).1,
    fun w hw ↦ (he.chartHomotopy_zero he₂ (hw 0)).1,
    ⟨fun p ↦ ⟨_, he.chartHomotopy_mem_interior he₂ (p.2.property p.1)⟩, hGc.subtype_mk _⟩,
    fun w ↦ Subtype.ext ((he.chartHomotopy_zero he₂ (w.property 0)).2.trans
      (he₂.coe_productChartInterior_apply ⟨w, _⟩).symm),
    fun w ↦ Subtype.ext ((he.chartHomotopy_one he₂ (w.property 1)).2.trans
      (he.coe_productChartInterior_apply ⟨w, _⟩).symm),
    fun t w hw ↦ he.chartHomotopy_eq_mk_zero he₂ hx₂ (w.property t) (congrArg Subtype.val hw)⟩

/-- **The product chart isomorphism does not depend on the normal slice chart, nor on the model
of the slice.** Let `e` and `e₂` be normal slice charts of the same slice `C` with the same normal
coordinate `ν`, for models `I'` on `E'` and `I₂` on `E₂` of the slice, and let `x` be a point of
`C` in both sources and in the manifold interior of `T`. Then the isomorphism
`H_(b+a)(F × C, F × C ∖ {(0, x)}) ≅ Hₙ(T°, T° ∖ {x})` of the product chart of `e`, with
`a = dim E'`, is the change of degree `dim F + dim E' = dim F + dim E₂` (both are `dim E`)
followed by that of the product chart of `e₂`. -/
theorem eqToHom_comp_localHomologyProductChartIso_hom [FiniteDimensional ℝ E₂] (x : C)
    (hx : (x : T) ∈ e.source) (hx₂ : (x : T) ∈ e₂.source) (hxT : (x : T) ∈ I.interior T) :
    eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        ((he.finrank_eq_add hx).symm.trans (he₂.finrank_eq_add hx₂))) ≫
      (he₂.localHomologyProductChartIso k x hx₂ hxT).hom =
    (he.localHomologyProductChartIso k x hx hxT).hom := by
  have : Nonempty C := ⟨x⟩
  obtain ⟨U, hU, hxU, hU₁, hU₂, G, hG₀, hG₁, hGx⟩ :=
    he.exists_productChart_homotopy he₂ x hx hx₂ hxT
  rw [← cancel_epi ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      hU.isOpenEmbedding_subtypeVal ⟨((0 : F), x), hxU⟩ (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        (he.finrank_eq_add hx))), Category.assoc, eqToHom_trans_assoc, Category.assoc,
    localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom_of_le he k x
      hx hxT hU hxU hU₁,
    localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom_of_le he₂ k x
      hx₂ hxT hU hxU hU₂]
  exact localHomologyMap_eq_of_homotopy (ModuleCat.of k k)
    { toContinuousMap := G, map_zero_left := hG₀, map_one_left := hG₁ }
    (fun t w hw hGw ↦ hw (Subtype.ext (hGx t w hGw))) _ _ _

end Homotopy

/-- **The product chart isomorphism does not depend on the normal slice chart.** For two normal
slice charts `e` and `e₂` of the same slice `C` with the same normal coordinate `ν`, and a point
`x` of `C` in both sources and in the manifold interior of `T`, the isomorphisms
`H_(b+a)(F × C, F × C ∖ {(0, x)}) ≅ Hₙ(T°, T° ∖ {x})` that their product charts give are equal. -/
theorem localHomologyProductChartIso_eq {e₂ : OpenPartialHomeomorph T (F × H')}
    (he₂ : IsNormalSliceChart I I' ν C e₂) (x : C) (hx : (x : T) ∈ e.source)
    (hx₂ : (x : T) ∈ e₂.source) (hxT : (x : T) ∈ I.interior T) :
    he.localHomologyProductChartIso k x hx hxT = he₂.localHomologyProductChartIso k x hx₂ hxT :=
  Iso.ext (by
    rw [← he.eqToHom_comp_localHomologyProductChartIso_hom k he₂ x hx hx₂ hxT, eqToHom_refl,
      Category.id_comp])

end ChartIndependence

section Stalk

variable [T2Space T] [ChartedSpace H' C]

/-- **The stalk isomorphism of a normal slice chart.** At a point `x` of `C` in the source of the
normal slice chart `e`, in the manifold interior of `T` and in that of `C` (for the charts
`SymplecticGeometry.IsNormalCoordinate.chartedSpace` of `C` the last two conditions agree), the
`k`-linear isomorphism between the stalk at `x` of the orientation sheaf of `T` and the tensor
product of the orientation line `k ⊗ o_F` of `F` with the stalk at `x` of the orientation sheaf of
`C`. It reads both stalks as local homology of the interiors
(`SymplecticGeometry.orientationSheafInteriorStalkIso`), the local homology of `T` at `x` through
the product chart (`SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso`), and splits
off the orientation line by the inverse of the cross product, read on the stalk of `C`
(`SymplecticGeometry.orientationLineCrossStalkEquiv`). The normal factor `F` comes first, as in the
cross product and in the normal slice chart; no sign enters beyond that of the cross product. -/
def orientationSheafStalkEquiv (x : C) (hx : (x : T) ∈ e.source)
    (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C) :
    (orientationSheaf k T I).presheaf.stalk (x : T) ≃ₗ[k]
      (k ⊗[ℤ] orientationModule F) ⊗[k] (orientationSheaf k C I').presheaf.stalk x :=
  (orientationSheafInteriorStalkIso k T I ⟨x, hxT⟩ ≪≫
      (he.localHomologyProductChartIso k x hx hxT).symm).toLinearEquiv ≪≫ₗ
    (orientationLineCrossStalkEquiv k F I' ⟨x, hxC⟩).symm

/-- **The stalk isomorphism of a normal slice chart, read in local homology.** For `s` in the stalk
at `x` of the orientation sheaf of `T`, map its image under
`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv` to
`(k ⊗ o_F) ⊗ Hₐ(C, C ∖ {x}; k)` by `SymplecticGeometry.orientationSheafStalkIsoOfMemInterior` on
the second factor, and then by the cross product with the orientation line. The result is the
class that `SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso` carries to the
image of `s` in `Hₙ(T°, T° ∖ {x}; k)` under
`SymplecticGeometry.orientationSheafInteriorStalkIso`. -/
theorem orientationLineCross_map_orientationSheafStalkEquiv (x : C) (hx : (x : T) ∈ e.source)
    (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C)
    (s : (orientationSheaf k T I).presheaf.stalk (x : T)) :
    orientationLineCross k F x (finrank ℝ E')
        ((orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).hom.hom.lTensor _
          (he.orientationSheafStalkEquiv k x hx hxT hxC s)) =
      (he.localHomologyProductChartIso k x hx hxT).inv
        ((orientationSheafInteriorStalkIso k T I ⟨x, hxT⟩).hom s) := by
  refine (orientationLineCrossStalkEquiv_apply k F I' ⟨x, hxC⟩ _).symm.trans ?_
  rw [orientationSheafStalkEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply]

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
        ((orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).hom.hom.lTensor _
          (he.orientationSheafStalkEquiv k x hx hxT hxC
            ((orientationSheaf k T I).presheaf.germ U x hxU s))) =
      (he.localHomologyProductChartIso k x hx hxT).inv
        (haveI := ChartedSpace.locallyCompactSpace E (I.interior T);
          (eqToHom (congrArg (fun F ↦ F.presheaf.obj (Opposite.op U))
            (orientationSheaf_def k T I)) ≫
          eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj
            (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior T)))
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)) U) ≫
          orientationKSheafKRestrictSingleton k (I.interior T) ⟨x, hxT⟩
            ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior T)))).obj U)
            (Opens.mem_map.2 hxU)) s) := by
  have h := ConcreteCategory.congr_hom
    (germ_orientationSheafInteriorStalkIso_hom k T I ⟨x, hxT⟩ U hxU) s
  rw [ConcreteCategory.comp_apply] at h
  exact (he.orientationLineCross_map_orientationSheafStalkEquiv k x hx hxT hxC _).trans
    (congrArg (he.localHomologyProductChartIso k x hx hxT).inv.hom h)

/-- **The stalk isomorphism does not depend on the normal slice chart.** Two normal slice charts
`e` and `e₂` of the same slice `C` with the same normal coordinate `ν`, at a point `x` of `C` in
both sources, in the manifold interior of `T` and in that of `C`, give the same isomorphism
`(orientationSheaf k T I)_x ≃ (k ⊗ o_F) ⊗ (orientationSheaf k C I')_x`. -/
theorem orientationSheafStalkEquiv_eq {e₂ : OpenPartialHomeomorph T (F × H')}
    (he₂ : IsNormalSliceChart I I' ν C e₂) (x : C) (hx : (x : T) ∈ e.source)
    (hx₂ : (x : T) ∈ e₂.source) (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C) :
    he.orientationSheafStalkEquiv k x hx hxT hxC =
      he₂.orientationSheafStalkEquiv k x hx₂ hxT hxC := by
  rw [orientationSheafStalkEquiv, orientationSheafStalkEquiv,
    he.localHomologyProductChartIso_eq k he₂ x hx hx₂ hxT]

end Stalk

/-- **The stalk isomorphism of a normal slice chart, read through the product chart over `C°`.**
Let `ν` be a normal coordinate of `C`, give `C` the charts `IsNormalCoordinate.chartedSpace`, and
let `y` be a point of the manifold interior `C°` whose image in `T` lies in the source of `e` and
in the manifold interior `T°`. For `l ∈ k ⊗ o_F` and `c ∈ Hₐ(C°, C° ∖ {y}; k)`, `a = dim E'`, take
the cross product `l × c` in `H_(b+a)(F × C°, F × C° ∖ {(0, y)}; k)`
(`SymplecticGeometry.orientationLineCross`), change its degree to `n = dim E = b + a`, pull it
back by the inverse of excision to the open set `W' ⊆ F × C°` of
`SymplecticGeometry.IsNormalSliceChart.productChartInteriorSource`, carry it to
`Hₙ(T°, T° ∖ {y}; k)` by the product chart `W' → T°`
(`SymplecticGeometry.IsNormalSliceChart.productChartInteriorSlice`), and read the result in
the stalk at `y` of the orientation sheaf of `T`
(`SymplecticGeometry.orientationSheafInteriorStalkIso`). Then
`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv` sends it to `l ⊗ c'`, where
`c'` is the element of the stalk at `y` of the orientation sheaf of `C` that corresponds to `c`
under `SymplecticGeometry.orientationSheafInteriorStalkIso`. -/
theorem orientationSheafStalkEquiv_productChartInteriorSlice [T2Space T]
    (h : IsNormalCoordinate I I' ν C)
    (y : letI := h.chartedSpace; I'.interior C)
    (hx : ((y : C) : T) ∈ e.source) (hxT : ((y : C) : T) ∈ I.interior T) :
    letI := h.chartedSpace
    haveI : Nonempty C := ⟨y⟩
    ∀ (l : k ⊗[ℤ] orientationModule F)
      (c : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set (I'.interior C))
        (finrank ℝ E')),
      he.orientationSheafStalkEquiv k y hx hxT y.property
          ((orientationSheafInteriorStalkIso k T I ⟨y, hxT⟩).inv
            (localHomologyMap (ModuleCat.of k k) (productChartInteriorSlice h he)
                (productChartInteriorSlice_preimage_singleton h he y hx hxT) (finrank ℝ E)
              ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
                  (productChartInteriorSource h he).isOpenEmbedding'
                  ⟨((0 : F), y), mk_zero_mem_productChartInteriorSource h he y
                    ((h.mem_interiorSliceSource_iff y).2 hx)⟩
                  (finrank ℝ E)).inv
                (eqToHom (congrArg (localHomology (ModuleCat.of k k)
                    ({((0 : F), y)} : Set (F × I'.interior C))) (he.finrank_eq_add hx).symm)
                  (orientationLineCross k F y (finrank ℝ E') (l ⊗ₜ c)))))) =
        l ⊗ₜ (orientationSheafInteriorStalkIso k C I' y).inv c := by
  let := h.chartedSpace
  have : Nonempty C := ⟨y⟩
  intro l c
  have hmap := he.localHomologyMap_productChartInteriorSlice k h y hx hxT
  have hcross := LinearMap.congr_fun
    (localHomologyMap_subtypeVal_comp_orientationLineCross k F (I'.interior C) y (finrank ℝ E'))
    (l ⊗ₜ c)
  have hdeg := (eqToHom_naturality (fun d ↦ localHomologyMap (ModuleCat.of k k)
    ((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal (I'.interior C)))
    (ContinuousMap.preimage_id_prodMap_singleton_subset _ 0
      (ContinuousMap.preimage_subtypeVal_singleton _ y).le) d)
    (he.finrank_eq_add hx).symm).symm
  rw [orientationSheafStalkEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply,
    Iso.inv_hom_id_apply, hmap]
  -- cancel excision along `W'` and the product chart isomorphism, and move `id × Subtype.val`
  -- across the change of degree
  simp only [← ConcreteCategory.comp_apply, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hdeg, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id,
    Category.comp_id]
  -- move `id × Subtype.val` across the cross product, and cancel the cross product
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul] at hcross
  rw [hcross, LinearEquiv.symm_apply_eq, orientationLineCrossStalkEquiv_apply,
    LinearMap.lTensor_tmul]
  -- on the second factor, `orientationSheafStalkIsoOfMemInterior` is
  -- `orientationSheafInteriorStalkIso` followed by `Subtype.val_*`
  congr 2
  rw [orientationSheafStalkIsoOfMemInterior_hom, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]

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
