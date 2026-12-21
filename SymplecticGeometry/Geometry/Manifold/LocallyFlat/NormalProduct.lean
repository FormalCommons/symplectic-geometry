/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalCoordinate
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart

/-!
# The product neighbourhood of a normal slice chart

Let `e : T → F × H'` be a normal slice chart (`SymplecticGeometry.IsNormalSliceChart`) of the
slice `C ⊆ T` cut out by the normal coordinate `ν : T → F`. This file gives the point-set topology
of `T` near an interior point of the slice that the chart sees.

* `SymplecticGeometry.IsNormalSliceChart.isOpen_source_inter_interior`: the interior points of `T`
  in the source of `e` form an open set, with no finiteness assumption, since they are cut out by
  the second coordinate of `e`.
* `SymplecticGeometry.IsNormalSliceChart.productChart`: the open partial homeomorphism
  `(u, d) ↦ e.symm (u, (e d).2)` from `F × C` to `T`, defined on the pairs `(u, d)` for which `d`
  is an interior point of `T` in the source of `e` and `(u, (e d).2)` lies in the target of `e`
  (`SymplecticGeometry.IsNormalSliceChart.productChart_source`). For the charts
  `SymplecticGeometry.IsNormalCoordinate.chartedSpace` of the slice, these `d` are the points of
  the manifold interior of `C` in the source of `e`
  (`SymplecticGeometry.IsNormalCoordinate.interior_eq`). It sends `(0, d)` to `d`
  (`SymplecticGeometry.IsNormalSliceChart.productChart_apply_zero`), its values are interior points
  of `T` (`SymplecticGeometry.IsNormalSliceChart.productChart_mem_interior`), and it is an open
  embedding of its source into the manifold interior of `T`
  (`SymplecticGeometry.IsNormalSliceChart.isOpenEmbedding_productChart`).
* `SymplecticGeometry.IsNormalSliceChart.finrank_eq_add`: over `ℝ`, with `E`, `F` and `E'` finite
  dimensional, a normal slice chart whose source contains an interior point of `T` forces
  `finrank ℝ E = finrank ℝ F + finrank ℝ E'`. Near that point, `T` has open embeddings into `E`,
  through its extended chart, and into `F × E'`, through the chart followed by `I'`; Tau Ceti's
  invariance of dimension `Topology.IsOpenEmbedding.finrank_eq` concludes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3,
  for the slices.
-/

public section

open Set Topology Manifold Module

namespace SymplecticGeometry

namespace IsNormalSliceChart

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {F : Type*} [TopologicalSpace F] [Zero F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (he : IsNormalSliceChart I I' ν C e)
include he

/-- The interior points of `T` in the source of a normal slice chart form an open set: there they
are the points whose second coordinate `I'` sends into the interior of its range. -/
theorem isOpen_source_inter_interior : IsOpen (e.source ∩ I.interior T) := by
  have : e.source ∩ I.interior T = e.source ∩ e ⁻¹' (univ ×ˢ (I' ⁻¹' interior (range I'))) :=
    Set.ext fun y ↦ and_congr_right fun hy ↦ by simp [he.mem_interior_iff y hy]
  rw [this]
  exact e.continuousOn.isOpen_inter_preimage e.open_source
    (isOpen_univ.prod (isOpen_interior.preimage I'.continuous))

/-- On the source of a normal slice chart, a point of the slice is read on `{0} × H'`. -/
theorem mk_zero_snd_eq {y : T} (hy : y ∈ e.source) (hyC : y ∈ C) : ((0 : F), (e y).2) = e y :=
  Prod.ext (by rw [he.fst_eq y hy, (he.mem_iff hy).1 hyC]) rfl

variable [Nonempty C]

/-- **The product chart of a normal slice chart**: the open partial homeomorphism
`(u, d) ↦ e.symm (u, (e d).2)` from `F × C` to `T`, defined where `d` is an interior point of `T`
in the source of `e` and `(u, (e d).2)` lies in the target of `e`
(`SymplecticGeometry.IsNormalSliceChart.productChart_source`). It moves a point `d` of the slice
off the slice along the normal coordinate `u`. -/
noncomputable def productChart : OpenPartialHomeomorph (F × C) T :=
  (((OpenPartialHomeomorph.refl F).prod he.isSliceChart_trans_prodComm.subtypeChart).trans
    e.symm).restrOpen (Prod.snd ⁻¹' (Subtype.val ⁻¹' (e.source ∩ I.interior T)))
    ((he.isOpen_source_inter_interior.preimage continuous_subtypeVal).preimage continuous_snd)

@[simp]
theorem productChart_apply (p : F × C) : he.productChart p = e.symm (p.1, (e p.2).2) := by
  simp [productChart]

/-- The source of the product chart: the pairs `(u, d)` for which `d` is an interior point of `T`
in the source of `e` and `(u, (e d).2)` lies in the target of `e`. -/
theorem productChart_source :
    he.productChart.source =
      {p : F × C | (p.2 : T) ∈ e.source ∩ I.interior T ∧ (p.1, (e p.2).2) ∈ e.target} := by
  ext p
  simp only [productChart, OpenPartialHomeomorph.restrOpen_source,
    OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source,
    TauCeti.IsSliceChart.subtypeChart_source, OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.refl_apply, TauCeti.IsSliceChart.subtypeChart_apply,
    OpenPartialHomeomorph.symm_source, mem_inter_iff, mem_prod, mem_univ, mem_preimage,
    true_and, mem_ofPred_eq]
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_prodComm, Prod.fst_swap, id_eq,
    Homeomorph.toOpenPartialHomeomorph_source]
  tauto

/-- The product chart sends a point `(0, d)` with `d` in the source of `e` to `d`. -/
theorem productChart_apply_zero {d : C} (hd : (d : T) ∈ e.source) :
    he.productChart (0, d) = d := by
  rw [productChart_apply, he.mk_zero_snd_eq hd d.property, e.left_inv hd]

/-- A point `(0, d)` lies in the source of the product chart exactly when `d` is an interior point
of `T` in the source of `e`. -/
theorem mk_zero_mem_productChart_source_iff {d : C} :
    ((0 : F), d) ∈ he.productChart.source ↔ (d : T) ∈ e.source ∩ I.interior T := by
  rw [productChart_source, mem_ofPred_eq, and_iff_left_iff_imp]
  rintro ⟨hd, -⟩
  rw [he.mk_zero_snd_eq hd d.property]
  exact e.map_source hd

/-- The product chart takes its values on its source in the manifold interior of `T`: interiority
is decided by the second coordinate of `e`, which the product chart keeps from a point of the
interior. -/
theorem productChart_mem_interior {p : F × C} (hp : p ∈ he.productChart.source) :
    he.productChart p ∈ I.interior T := by
  rw [productChart_source] at hp
  obtain ⟨⟨hs, hi⟩, ht⟩ := hp
  rw [productChart_apply, he.mem_interior_iff _ (e.map_target ht), e.right_inv ht]
  exact (he.mem_interior_iff _ hs).1 hi

/-- **The product chart is an open embedding** of its source into the manifold interior of `T`. -/
theorem isOpenEmbedding_productChart :
    IsOpenEmbedding (fun p : he.productChart.source ↦
      (⟨he.productChart p, he.productChart_mem_interior p.property⟩ : I.interior T)) := by
  have h := he.productChart.isOpenEmbedding_restrict
  exact .of_isEmbedding_isOpenMap (h.isEmbedding.codRestrict _ _) (h.isOpenMap.codRestrict _)

end General

section Real

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {T : Type*} [TopologicalSpace T]
  [ChartedSpace H T] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}

/-- **The dimension count of a normal slice chart.** If the source of a normal slice chart
`e : T → F × H'` contains an interior point of `T`, the dimension of the model of `T` is that of
the normal factor `F` plus that of the model of the slice. -/
theorem finrank_eq_add (he : IsNormalSliceChart I I' ν C e) {x : T} (hx : x ∈ e.source)
    (hxi : x ∈ I.interior T) : finrank ℝ E = finrank ℝ F + finrank ℝ E' := by
  let A := e.trans ((OpenPartialHomeomorph.refl F).prod I'.interiorChart)
  let B := (chartAt H x).trans I.interiorChart
  have hxA : x ∈ A.source := by
    simpa [A, hx] using (he.mem_interior_iff x hx).1 hxi
  have hxB : x ∈ B.source := by
    rw [ModelWithCorners.interior, mem_ofPred_eq, ModelWithCorners.IsInteriorPoint, extChartAt_coe,
      Function.comp_apply] at hxi
    simpa [B] using hxi
  have hopen : IsOpen (A.source ∩ B.source) := A.open_source.inter B.open_source
  have : Nonempty ↥(A.source ∩ B.source) := ⟨⟨x, hxA, hxB⟩⟩
  have hA := A.isOpenEmbedding_restrict.comp (IsOpenEmbedding.inclusion inter_subset_left
    (hopen.preimage continuous_subtypeVal))
  have hB := B.isOpenEmbedding_restrict.comp (IsOpenEmbedding.inclusion inter_subset_right
    (hopen.preimage continuous_subtypeVal))
  rw [hB.finrank_eq hA, finrank_prod]

end Real

end IsNormalSliceChart

end SymplecticGeometry

end
