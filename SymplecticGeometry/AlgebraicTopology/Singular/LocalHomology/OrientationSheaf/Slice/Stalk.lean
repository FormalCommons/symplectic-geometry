/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Line
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalProduct
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.Geometry.Manifold.ModelDimension

/-!
# The stalk isomorphism of a normal slice chart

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
(`OpenPartialHomeomorph.finrank_eq_of_chartedSpace`). The isomorphism is the composite of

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

section Interior

variable (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- At a point `x` of the manifold interior `M°` of `M`, the stalk of the orientation sheaf of `M`
is the local homology `Hₙ(M, M ∖ {x}; k)` of `M` itself, `n = dim E`: the isomorphism
`SymplecticGeometry.orientationSheafInteriorStalkIso` to `Hₙ(M°, M° ∖ {x}; k)`, followed by the
excision isomorphism `TauCeti.localHomologyIsoOfIsOpenEmbedding` of the inclusion of the open set
`M° ⊆ M`. -/
def orientationSheafStalkIsoOfMemInterior (x : I.interior M) :
    (orientationSheaf k M I).presheaf.stalk x.val ≅
      localHomology (ModuleCat.of k k) ({x.val} : Set M) (finrank ℝ E) :=
  orientationSheafInteriorStalkIso k M I x ≪≫
    localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) (I.isOpenEmbedding_subtypeVal_interior M)
      x _

/-- The forward map of `orientationSheafStalkIsoOfMemInterior` is that of
`orientationSheafInteriorStalkIso` followed by the map of local homology induced by the inclusion
`M° → M`. -/
theorem orientationSheafStalkIsoOfMemInterior_hom (x : I.interior M) :
    (orientationSheafStalkIsoOfMemInterior k M I x).hom =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
          (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset
          (finrank ℝ E) := by
  rw [orientationSheafStalkIsoOfMemInterior, Iso.trans_hom,
    localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal]

end Interior

namespace IsNormalSliceChart

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace H T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (he : IsNormalSliceChart I I' ν C e)
include he

/-- The product chart `(u, d) ↦ e.symm (u, (e d).2)` of a normal slice chart, as a continuous map
from its source to the manifold interior of `T`; it is an open embedding
(`SymplecticGeometry.IsNormalSliceChart.isOpenEmbedding_productChart`). -/
def productChartInterior [Nonempty C] : C(he.productChart.source, I.interior T) :=
  ⟨fun p ↦ ⟨he.productChart p, he.productChart_mem_interior p.property⟩,
    he.isOpenEmbedding_productChart.continuous⟩

omit [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E'] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
@[simp]
theorem coe_productChartInterior_apply [Nonempty C] (p : he.productChart.source) :
    (he.productChartInterior p : T) = he.productChart p :=
  (rfl)

omit [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E'] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- The product chart sends the point `(0, x)` of its source to `x`. -/
theorem productChartInterior_mk_zero [Nonempty C] {x : C} (hx : (x : T) ∈ e.source)
    (hxT : (x : T) ∈ I.interior T) :
    he.productChartInterior ⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩ =
      ⟨x, hxT⟩ :=
  Subtype.ext ((he.coe_productChartInterior_apply _).trans (he.productChart_apply_zero hx))

omit [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E'] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- The only point of the source of the product chart that it sends to `x` is `(0, x)`. -/
theorem productChartInterior_preimage_singleton [Nonempty C] {x : C} (hx : (x : T) ∈ e.source)
    (hxT : (x : T) ∈ I.interior T) :
    he.productChartInterior ⁻¹' {⟨x, hxT⟩} ⊆
      {⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩} := fun _ hq ↦
  he.isOpenEmbedding_productChart.injective
    ((mem_singleton_iff.1 hq).trans (he.productChartInterior_mk_zero hx hxT).symm)

variable (k : Type w) [CommRing k]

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
    he.productChartInterior he.isOpenEmbedding_productChart (he.productChartInterior_mk_zero hx hxT)
    (he.productChartInterior_preimage_singleton hx hxT) (finrank ℝ E)
  eqToIso (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
      (by rw [OpenPartialHomeomorph.finrank_eq_of_chartedSpace e I (𝓘(ℝ, F).prod I') ⟨x, hx⟩,
        Module.finrank_prod])) ≪≫
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      he.productChart.open_source.isOpenEmbedding_subtypeVal
      ⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩ _).symm ≪≫
    @asIso _ _ _ _ _ hΨ

/-- `localHomologyProductChartIso` read without inverses: excision along the source `W ⊆ F × C`
of the product chart, followed by the change of degree and by `localHomologyProductChartIso`, is
the map of local homology of the product chart `W → T°`. -/
theorem localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom (x : C)
    (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T)
    (hn : finrank ℝ E = finrank ℝ F + finrank ℝ E') :
    haveI : Nonempty C := ⟨x⟩
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        he.productChart.open_source.isOpenEmbedding_subtypeVal
        ⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩ _).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
        hn) ≫ (he.localHomologyProductChartIso k x hx hxT).hom =
      localHomologyMap (ModuleCat.of k k) he.productChartInterior
        (he.productChartInterior_preimage_singleton hx hxT) (finrank ℝ E) := by
  simp only [localHomologyProductChartIso, Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Iso.symm_hom, Iso.hom_inv_id_assoc, asIso_hom]

variable [ChartedSpace H' C]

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
            (orientationSheafStalkIsoOfMemInterior k C I' ⟨x, hxC⟩).toLinearEquiv.symm z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [key, ← coe_orientationLineCrossEquiv, LinearEquiv.apply_symm_apply]
  rw [Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply]

end IsNormalSliceChart

end SymplecticGeometry

end
