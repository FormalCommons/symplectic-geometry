/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.ProjOpen
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Moduli
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.FibreCoordinate
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.FibreCoordinate
import SymplecticGeometry.Data.Fin.Tuple.Injective
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Topology.Maps.DomRestrict

/-!
# The smooth locus of the universal curve and its product charts

This file starts the smooth structure of the universal curve `proj h : Moduli (Option L) →
Moduli L` off its node locus. Its charts are of product form: a point of `Moduli (Option L)` is
read through its image in `Moduli L` and one fibre coordinate, the cross ratio of the new mark
`none` with the marks of three labels `t : Fin 3 ↪ L`, that is, the value at the quadruple
`some (t 0), some (t 1), some (t 2), none`. The topological half comes first: this pair is a
homeomorphism from an open set of `Moduli (Option L)` onto an open set of `Moduli L × ℂ`.

The open set is `uniqueCoordLocus t` (`ProjOpen.lean`), the points at which at most one label
has the coordinate of the new mark, cut down to the points where the coordinate is finite. On
`uniqueCoordLocus t` a point is the only point of its fibre with its coordinate
(`eq_of_proj_eq_of_apply_snocNone_eq`), which gives injectivity, and there the map
`y ↦ (proj h y, y q)` into `Moduli L × OnePoint ℂ` sends neighbourhoods to neighbourhoods
(`image_prodMk_proj_apply_snocNone_mem_nhds`), which gives openness.

Every point off the node locus is in the source of the chart for a suitable triple. It lies in
`uniqueCoordLocus t` for some `t` (`exists_mem_uniqueCoordLocus_of_notMem_nodeLocus`), so it is
a stable tree `C` with the new mark at a point `z` of a component `v` that is not a flag point,
where the marks of `t` project onto `v` at distinct points; reorder `t` so that the label sent to
`∞` does not project to `z`.

The smooth half follows. On the overlap of the sources for two triples `t` and `t'`, the marks
of `t'` are apart on the component of the new mark, where those of `t` are
(`injective_normalizedCoords_proj_of_mem_uniqueCoordLocus`, in `ProjOpen.lean`), so the fibre
coordinate for `t'` is a cross ratio of the fibre coordinate for `t` whose coefficients are
normalized coordinates of the base point (`coe_snd_fibreCoordChart_eq_crossRatio`).

The smooth locus `curveSmoothLocus L`, the subtype of the complement of `nodeLocus L`, is made a
manifold in two stages, by Tau Ceti's `TauCeti.isManifold_of_hasGroupoid_contMDiffGroupoid`.
First it is charted over the manifold `Moduli L × ℂ` by the restrictions
`curveSmoothLocusFibreChart x` of `fibreCoordChart` for a triple chosen at `x`
(`curveSmoothLocusChartedSpace`). The transition maps of these charts are the identity on the
first factor and, on the second, the change of fibre coordinate, which is smooth
(`Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords`), so they lie in the groupoid
`TauCeti.contMDiffGroupoid` of `Moduli L × ℂ` (`hasGroupoid_curveSmoothLocus`). The proof
follows Tau Ceti's `TauCeti.ContMDiffFiberBundle.hasGroupoid`, which does this for the
trivializations of a fibre bundle. The charts over the model space are then the composites
`ChartedSpace.comp`: the chart at `x` is the product chart `curveSmoothLocusChart x`, the chart
`curveSmoothLocusFibreChart x` followed by the chart of `Moduli L` at `proj h x` on the first
factor (`chartAt_curveSmoothLocus`). In these charts the projection is the first projection,
so it is a submersion, and a section of a mark has the base point as first coordinate and as
fibre coordinate a constant or a cross ratio of the base point, so it is smooth. As in
`Smooth/Moduli.lean`, the instances on the base are scoped, and the structure on
`curveSmoothLocus L` is given directly rather than through charts of `Moduli (Option L)`. The
hypothesis `3 ≤ Fintype.card L` is a `Fact` instance: for two labels the smooth locus is a single
point, which has no chart of this model.

## Main definitions

* `SymplecticGeometry.StableCurve.fibreCoordChart h t`: the open partial homeomorphism
  `y ↦ (proj h y, y q)` of `Moduli (Option L)` with `Moduli L × ℂ`, where `q` is the quadruple
  `some (t 0), some (t 1), some (t 2), none` and the value is read in `ℂ`.
* `SymplecticGeometry.StableCurve.curveSmoothLocus L`: the points of `Moduli (Option L)` off
  the node locus.
* `SymplecticGeometry.StableCurve.curveSmoothLocusFibreChart x`,
  `SymplecticGeometry.StableCurve.curveSmoothLocusChartedSpace`: the charts of the smooth locus
  with values in `Moduli L × ℂ`, and the charted space structure over `Moduli L × ℂ` that they
  form, which is not an instance.
* `SymplecticGeometry.StableCurve.curveSmoothLocusChart x`: the product chart of the smooth
  locus at `x`, and the `ChartedSpace` instance whose chart at `x` it is.
* `SymplecticGeometry.StableCurve.curveSmoothLocusMarkSection i`: the section `markSection i`, as
  a map into the smooth locus.

## Main results

* `SymplecticGeometry.StableCurve.fibreCoordChart_source`: its source is the part of
  `uniqueCoordLocus t` where the coordinate is finite.
* `SymplecticGeometry.StableCurve.fibreCoordChart_source_subset_compl_nodeLocus`: the source
  avoids the node locus.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_addMark_mem_fibreCoordChart_source_iff`: the
  points of the source in each fibre, read on a stable tree.
* `SymplecticGeometry.StableCurve.exists_mem_fibreCoordChart_source`: every point off the node
  locus lies in the source of the chart of some triple of labels.
* `SymplecticGeometry.StableCurve.coe_snd_fibreCoordChart_eq_crossRatio`: the change of fibre
  coordinate between two product charts.
* `SymplecticGeometry.StableCurve.hasGroupoid_curveSmoothLocus`: the transition maps of the
  charts over `Moduli L × ℂ` are smooth.
* `SymplecticGeometry.StableCurve.curveSmoothLocusChart_apply`,
  `SymplecticGeometry.StableCurve.curveSmoothLocusChart_source`: the product chart at a point.
* `SymplecticGeometry.StableCurve.isManifold_curveSmoothLocus`: the smooth locus is a smooth
  manifold modelled on `EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ`.
* `SymplecticGeometry.StableCurve.isSubmersion_proj_curveSmoothLocus`: on the smooth locus, the
  projection to `Moduli L` is a smooth submersion; in the product charts it is the first
  projection.
* `SymplecticGeometry.StableCurve.contMDiff_markSection_curveSmoothLocus`: the sections of the
  marks are smooth maps into the smooth locus.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the description of the space of stable curves by cross ratios.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry.StableCurve

open TauCeti NodalGluing Manifold

variable {L : Type*} [Fintype L]

/-- The map `y ↦ (proj h y, y q)` as an open partial homeomorphism with source
`uniqueCoordLocus t`, before the coordinate is read in `ℂ`. -/
private noncomputable def projCoordOpenPartialHomeomorph (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L) :
    OpenPartialHomeomorph (Moduli (Option L)) (Moduli L × OnePoint ℂ) :=
  haveI : Nonempty (Moduli (Option L)) :=
    Moduli.nonempty_iff.2 (by rw [Fintype.card_option]; omega)
  .ofContinuousOpenRestrict
    (InjOn.toPartialEquiv
      (fun y : Moduli (Option L) ↦ (proj h y, (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone))
      (uniqueCoordLocus t)
      fun _ hw _ _ hy ↦ (eq_of_proj_eq_of_apply_snocNone_eq t h hw (congrArg Prod.fst hy).symm
        (congrArg Prod.snd hy).symm).symm)
    ((continuous_proj h).prodMk (Moduli.continuous_coe_apply _)).continuousOn
    (TauCeti.isOpenMap_domRestrict_iff.2 fun _ hw _ hU ↦
      image_prodMk_proj_apply_snocNone_mem_nhds t h hw
        (inter_mem hU ((isOpen_uniqueCoordLocus t).mem_nhds hw)))
    (isOpen_uniqueCoordLocus t)

private theorem projCoordOpenPartialHomeomorph_apply (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L)
    (y : Moduli (Option L)) :
    projCoordOpenPartialHomeomorph h t y = (proj h y, (y : (Fin 4 ↪ Option L) → OnePoint ℂ)
      t.snocNone) :=
  rfl

private theorem projCoordOpenPartialHomeomorph_source (h : 3 ≤ Fintype.card L)
    (t : Fin 3 ↪ L) : (projCoordOpenPartialHomeomorph h t).source = uniqueCoordLocus t :=
  rfl

/-- **The product chart of the universal curve off the nodes.** For three distinct labels `t`,
the map `y ↦ (proj h y, y q)` from `Moduli (Option L)` to `Moduli L × ℂ`, where `q` is the
quadruple `some (t 0), some (t 1), some (t 2), none` and the value `y q` is read in `ℂ` by
`OnePoint.affineChart`, as an open partial homeomorphism. Its source is the set of points of
`uniqueCoordLocus t` at which `y q` is finite (`fibreCoordChart_source`), which avoids the node
locus (`fibreCoordChart_source_subset_compl_nodeLocus`). -/
noncomputable def fibreCoordChart (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L) :
    OpenPartialHomeomorph (Moduli (Option L)) (Moduli L × ℂ) :=
  (projCoordOpenPartialHomeomorph h t).trans
    ((OpenPartialHomeomorph.refl (Moduli L)).prod OnePoint.affineChart)

variable (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L)

/-- The value of `fibreCoordChart h t` at a point: its image under `proj h`, and its value at the
quadruple `some (t 0), some (t 1), some (t 2), none` read in `ℂ`. -/
theorem fibreCoordChart_apply (y : Moduli (Option L)) :
    fibreCoordChart h t y =
      (proj h y, OnePoint.affineChart ((y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone)) := by
  simp [fibreCoordChart, projCoordOpenPartialHomeomorph_apply]

/-- The first component of `fibreCoordChart h t` is the projection `proj h`. -/
@[simp]
theorem fst_fibreCoordChart (y : Moduli (Option L)) : (fibreCoordChart h t y).1 = proj h y := by
  rw [fibreCoordChart_apply]

/-- The source of `fibreCoordChart h t`: the points of `uniqueCoordLocus t` at which the value at
the quadruple `some (t 0), some (t 1), some (t 2), none` is finite. -/
theorem fibreCoordChart_source : (fibreCoordChart h t).source = uniqueCoordLocus t ∩
    {y | (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone ≠ OnePoint.infty} := by
  ext y
  simp [fibreCoordChart, projCoordOpenPartialHomeomorph_source,
    projCoordOpenPartialHomeomorph_apply]

/-- A point lies in the source of `fibreCoordChart h t` exactly when it lies in
`uniqueCoordLocus t` and its value at the quadruple `some (t 0), some (t 1), some (t 2), none` is
finite. -/
theorem mem_fibreCoordChart_source_iff {y : Moduli (Option L)} :
    y ∈ (fibreCoordChart h t).source ↔ y ∈ uniqueCoordLocus t ∧
      (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone ≠ OnePoint.infty := by
  simp [fibreCoordChart_source]

/-- On its source, the second component of `fibreCoordChart h t` is the value at the quadruple
`some (t 0), some (t 1), some (t 2), none`. -/
theorem coe_snd_fibreCoordChart {y : Moduli (Option L)} (hy : y ∈ (fibreCoordChart h t).source) :
    ((fibreCoordChart h t y).2 : OnePoint ℂ) =
      (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone := by
  rw [fibreCoordChart_apply, OnePoint.coe_affineChart_of_ne_infty
    ((mem_fibreCoordChart_source_iff h t).1 hy).2]

/-- **The source of the product chart avoids the node locus.** -/
theorem fibreCoordChart_source_subset_compl_nodeLocus :
    (fibreCoordChart h t).source ⊆ (nodeLocus L)ᶜ :=
  fun _ hy ↦ uniqueCoordLocus_subset_compl_nodeLocus t ((mem_fibreCoordChart_source_iff h t).1 hy).1

/-- On the target of `fibreCoordChart h t`, its inverse lies over the first component. -/
theorem proj_fibreCoordChart_symm {p : Moduli L × ℂ} (hp : p ∈ (fibreCoordChart h t).target) :
    proj h ((fibreCoordChart h t).symm p) = p.1 := by
  rw [← fst_fibreCoordChart h t, (fibreCoordChart h t).right_inv hp]

/-- On the target of `fibreCoordChart h t`, the value of its inverse at the quadruple
`some (t 0), some (t 1), some (t 2), none` is the second component. -/
theorem apply_snocNone_fibreCoordChart_symm {p : Moduli L × ℂ}
    (hp : p ∈ (fibreCoordChart h t).target) :
    ((fibreCoordChart h t).symm p : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone =
      p.2 := by
  rw [← coe_snd_fibreCoordChart h t ((fibreCoordChart h t).map_target hp),
    (fibreCoordChart h t).right_inv hp]

/-- **The points of the source of the product chart in each fibre.** For a stable tree `C` and a
point `x` of its glued curve, the point of `C.addMark x` lies in the source of
`fibreCoordChart h t` exactly when `x` is the image of a point `z` of a component `v` that is not
a flag point, where the marks of `t` project onto `v` at pairwise distinct points and the mark of
`t 2` does not project to `z`. -/
theorem TreeCurve.toModuli_addMark_mem_fibreCoordChart_source_iff [DecidableEq L]
    {C : TreeCurve L} (hC : C.IsStable) (x : GluedCurve C.data) :
    (C.addMark x).toModuli (hC.addMark x) ∈ (fibreCoordChart h t).source ↔
      ∃ (v : C.V) (z : OnePoint ℂ), (Function.Injective fun k ↦ C.pointToward v (t k)) ∧
        (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data ∧ x = Quotient.mk _ ⟨v, z⟩ ∧
          C.pointToward v (t 2) ≠ z := by
  have key {v : C.V} {z : OnePoint ℂ} (hv : Function.Injective fun k ↦ C.pointToward v (t k)) :
      (C.addMark (Quotient.mk _ ⟨v, z⟩)).crossRatios t.snocNone ≠
        OnePoint.infty ↔ C.pointToward v (t 2) ≠ z := by
    rw [C.crossRatios_addMark_snocNone _ hv, pointTowardPoint_mk_self, Ne,
      OnePoint.crossRatio_eq_infty_iff, not_or, not_not,
      and_iff_right (Fin.injective_three_iff.1 hv)]
    exact ne_comm
  rw [mem_fibreCoordChart_source_iff, toModuli_addMark_mem_uniqueCoordLocus_iff t hC,
    coe_toModuli]
  constructor
  · rintro ⟨⟨v, z, hv, hz, rfl⟩, hq⟩
    exact ⟨v, z, hv, hz, rfl, (key hv).1 hq⟩
  · rintro ⟨v, z, hv, hz, rfl, h2⟩
    exact ⟨⟨v, z, hv, hz, rfl⟩, (key hv).2 h2⟩

/-- **Every point off the node locus is in the source of a product chart.** For a point `w` of
`Moduli (Option L)` outside `nodeLocus L`, there are three distinct labels `t` such that `w` lies
in the source of `fibreCoordChart h t`. -/
theorem exists_mem_fibreCoordChart_source {w : Moduli (Option L)} (hw : w ∉ nodeLocus L) :
    ∃ t : Fin 3 ↪ L, w ∈ (fibreCoordChart h t).source := by
  classical
  -- A triple for which `w` lies in `uniqueCoordLocus`, read on a stable tree for `w`.
  obtain ⟨t, htw⟩ := exists_mem_uniqueCoordLocus_of_notMem_nodeLocus h hw
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq (proj h w)
  obtain ⟨x, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hC hCw.symm
  obtain ⟨v, z, ht, hz, rfl⟩ := (TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff t hC x).1 htw
  -- Reorder `t` so that the label sent to `∞` does not project to `z`.
  obtain ⟨t', ht', h2⟩ : ∃ t' : Fin 3 ↪ L, (Function.Injective fun k ↦ C.pointToward v (t' k)) ∧
      C.pointToward v (t' 2) ≠ z := by
    by_cases h2 : C.pointToward v (t 2) = z
    · refine ⟨(Equiv.swap (1 : Fin 3) 2).toEmbedding.trans t, ht.comp (Equiv.injective _), ?_⟩
      rw [← h2]
      exact ht.ne (by decide)
    · exact ⟨t, ht, h2⟩
  exact ⟨t', (TreeCurve.toModuli_addMark_mem_fibreCoordChart_source_iff h t' hC _).2
    ⟨v, z, ht', hz, rfl, h2⟩⟩


/-- **The change of product chart in the fibre.** At a point `w` of the sources of
`fibreCoordChart h t` and `fibreCoordChart h t'`, the fibre coordinate for `t'` is the image of
the fibre coordinate for `t` under the cross ratio with the normalized coordinates of the marks of
`t'` on `proj h w` with respect to the marks of `t`. -/
theorem coe_snd_fibreCoordChart_eq_crossRatio {w : Moduli (Option L)} {t t' : Fin 3 ↪ L}
    (ht : w ∈ (fibreCoordChart h t).source) (ht' : w ∈ (fibreCoordChart h t').source) :
    ((fibreCoordChart h t' w).2 : OnePoint ℂ) = OnePoint.crossRatio
      (normalizedCoords (proj h w) t (t' 0)) (normalizedCoords (proj h w) t (t' 1))
      (normalizedCoords (proj h w) t (t' 2)) (fibreCoordChart h t w).2 := by
  have key := normalizedCoords_none_eq_crossRatio_normalizedCoords_proj h w
    (injective_normalizedCoords_proj_of_mem_uniqueCoordLocus h
      ((mem_fibreCoordChart_source_iff h t).1 ht).1 ((mem_fibreCoordChart_source_iff h t').1 ht').1)
  rw [normalizedCoords_of_notMem w.val t'.none_notMem_range_trans_some,
    normalizedCoords_of_notMem w.val t.none_notMem_range_trans_some,
    ← Function.Embedding.snocNone_def, ← Function.Embedding.snocNone_def] at key
  rw [coe_snd_fibreCoordChart h t' ht', coe_snd_fibreCoordChart h t ht]
  exact key

/-! ### The smooth locus of the universal curve and its product charts -/

variable (L) in
/-- **The smooth locus of the universal curve**: the subtype of the points of `Moduli (Option L)`
off the node locus `nodeLocus L`, which is closed (`isClosed_nodeLocus`). For
`3 ≤ Fintype.card L` it is a smooth manifold modelled on
`EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ`, with charts of product form. -/
abbrev curveSmoothLocus : Type _ :=
  ↥(nodeLocus L)ᶜ

open scoped Manifold ContDiff Moduli

variable [hL : Fact (3 ≤ Fintype.card L)]

/-- The triple of labels of the product chart of `curveSmoothLocus L` at a point `x`: one for
which `x` lies in the source of `fibreCoordChart` (`exists_mem_fibreCoordChart_source`). -/
noncomputable def curveSmoothLocusTriple (x : curveSmoothLocus L) : Fin 3 ↪ L :=
  (exists_mem_fibreCoordChart_source hL.out x.property).choose

/-- A point of the smooth locus lies in the source of `fibreCoordChart` for its triple. -/
theorem mem_fibreCoordChart_curveSmoothLocusTriple_source (x : curveSmoothLocus L) :
    (x : Moduli (Option L)) ∈ (fibreCoordChart hL.out (curveSmoothLocusTriple x)).source :=
  (exists_mem_fibreCoordChart_source hL.out x.property).choose_spec

/-- The chart of `curveSmoothLocus L` at `x` with values in the manifold `Moduli L × ℂ`:
`fibreCoordChart` for the triple of `x`, restricted to the smooth locus. -/
noncomputable def curveSmoothLocusFibreChart (x : curveSmoothLocus L) :
    OpenPartialHomeomorph (curveSmoothLocus L) (Moduli L × ℂ) :=
  (fibreCoordChart hL.out (curveSmoothLocusTriple x)).subtypeRestr
    (s := ⟨(nodeLocus L)ᶜ, isClosed_nodeLocus.isOpen_compl⟩) ⟨x⟩

/-- The chart of the smooth locus at `x` with values in `Moduli L × ℂ` is `fibreCoordChart` for
the triple of `x`. -/
@[simp]
theorem curveSmoothLocusFibreChart_apply (x y : curveSmoothLocus L) :
    curveSmoothLocusFibreChart x y = fibreCoordChart hL.out (curveSmoothLocusTriple x) y := by
  rw [curveSmoothLocusFibreChart, OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply]

/-- The source of the chart of the smooth locus at `x` with values in `Moduli L × ℂ`: the points
in the source of `fibreCoordChart` for the triple of `x`. -/
theorem curveSmoothLocusFibreChart_source (x : curveSmoothLocus L) :
    (curveSmoothLocusFibreChart x).source =
      Subtype.val ⁻¹' (fibreCoordChart hL.out (curveSmoothLocusTriple x)).source := by
  rw [curveSmoothLocusFibreChart, OpenPartialHomeomorph.subtypeRestr_source]
  rfl

/-- The charted space structure of `curveSmoothLocus L` over the manifold `Moduli L × ℂ`, whose
charts are the restrictions of the charts `fibreCoordChart`. It is not an instance: the instance
on `curveSmoothLocus L` is over the model space, by the composite charts. -/
@[instance_reducible]
noncomputable def curveSmoothLocusChartedSpace : ChartedSpace (Moduli L × ℂ) (curveSmoothLocus L)
    where
  atlas := range curveSmoothLocusFibreChart
  chartAt := curveSmoothLocusFibreChart
  mem_chart_source x := by
    rw [curveSmoothLocusFibreChart_source]
    exact mem_fibreCoordChart_curveSmoothLocusTriple_source x
  chart_mem_atlas x := mem_range_self x

/-- **The transition maps of the smooth locus over `Moduli L × ℂ` are smooth.** The charts of
`curveSmoothLocusChartedSpace` differ by maps of `Moduli L × ℂ` that are the identity on the
first factor and, on the second, a cross ratio whose coefficients are smooth functions of the
base point (`Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords`). -/
theorem hasGroupoid_curveSmoothLocus :
    letI := curveSmoothLocusChartedSpace (L := L)
    HasGroupoid (curveSmoothLocus L) (contMDiffGroupoid
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) ∞ (Moduli L × ℂ)) := by
  let := curveSmoothLocusChartedSpace (L := L)
  -- The transition map from the chart at `x` to the chart at `x'` is smooth on its source.
  have key (x x' : curveSmoothLocus L) : ContMDiffOn
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) ∞
      ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x')
      ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x').source := by
    -- At a point `p` of the source, with `y` its preimage under the chart at `x`, the second
    -- coordinate of `y` in the chart at `x'` is the change of fibre coordinate at `p`.
    have hp (p : Moduli L × ℂ)
        (hp : p ∈ ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x').source) :
        (curveSmoothLocusFibreChart x' ((curveSmoothLocusFibreChart x).symm p)).1 = p.1 ∧
          ((curveSmoothLocusFibreChart x' ((curveSmoothLocusFibreChart x).symm p)).2 :
            OnePoint ℂ) = OnePoint.crossRatio
            (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
            (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
            (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2))
            p.2 := by
      obtain ⟨hpt, hps⟩ := hp
      have hy := (curveSmoothLocusFibreChart x).map_target hpt
      have hyp := (curveSmoothLocusFibreChart x).right_inv hpt
      rw [mem_preimage, curveSmoothLocusFibreChart_source] at hps
      rw [curveSmoothLocusFibreChart_source] at hy
      rw [curveSmoothLocusFibreChart_apply] at hyp ⊢
      have hp1 : proj hL.out ((curveSmoothLocusFibreChart x).symm p : Moduli (Option L)) = p.1 := by
        rw [← fst_fibreCoordChart hL.out (curveSmoothLocusTriple x), hyp]
      rw [fst_fibreCoordChart, ← hp1, ← congrArg Prod.snd hyp]
      exact ⟨rfl, coe_snd_fibreCoordChart_eq_crossRatio hL.out hy hps⟩
    refine ((contMDiffOn_fst.prodMk (Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords
      (curveSmoothLocusTriple x) (curveSmoothLocusTriple x'))).mono fun p hp' ↦ ?_).congr
        fun p hp' ↦ ?_
    · rw [mem_ofPred_eq, ← (hp p hp').2]
      exact OnePoint.coe_ne_infty _
    · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← (hp p hp').2,
        OnePoint.affineChart_coe, ← (hp p hp').1]
  refine ⟨?_⟩
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  refine mem_contMDiffGroupoid_iff.2 ⟨key x x', ?_⟩
  -- The inverse of the transition map from `x` to `x'` is the transition map from `x'` to `x`.
  rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm]
  exact key x' x

/-- **The charted space structure of the smooth locus of the universal curve**, over
`ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ`: the charts of
`curveSmoothLocusChartedSpace` followed by the charts of `Moduli L × ℂ`. The chart at `x` is the
product chart `curveSmoothLocusChart x` (`chartAt_curveSmoothLocus`). -/
noncomputable instance : ChartedSpace
    (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) (curveSmoothLocus L) :=
  letI := curveSmoothLocusChartedSpace (L := L)
  ChartedSpace.comp _ (Moduli L × ℂ) (curveSmoothLocus L)

/-- The product chart of `curveSmoothLocus L` at `x`: `fibreCoordChart` for the triple of `x`,
restricted to the smooth locus, followed by the chart of `Moduli L` at `proj x` on the first
factor. -/
noncomputable def curveSmoothLocusChart (x : curveSmoothLocus L) :
    OpenPartialHomeomorph (curveSmoothLocus L)
      (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) :=
  curveSmoothLocusFibreChart x ≫ₕ
    (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).prod
      (OpenPartialHomeomorph.refl ℂ)

/-- The chart of `curveSmoothLocus L` at `x` is the product chart `curveSmoothLocusChart x`. -/
@[simp, mfld_simps]
theorem chartAt_curveSmoothLocus (x : curveSmoothLocus L) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) x =
      curveSmoothLocusChart x :=
  (rfl)

/-- The product chart at `x` sends `y` to the chart of `Moduli L` at `proj x` applied to
`proj y`, and to the fibre coordinate of `y` for the triple of `x`, the second component of
`fibreCoordChart` (`coe_snd_fibreCoordChart`). -/
@[simp]
theorem curveSmoothLocusChart_apply (x y : curveSmoothLocus L) :
    curveSmoothLocusChart x y = (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (proj hL.out x) (proj hL.out y),
        (fibreCoordChart hL.out (curveSmoothLocusTriple x) y).2) := by
  rw [curveSmoothLocusChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    curveSmoothLocusFibreChart_apply]
  -- The codomain `ModelProd _ ℂ` of the chart is not syntactically the product type of
  -- `OpenPartialHomeomorph.prod`, so `OpenPartialHomeomorph.prod_apply` does not fire on it.
  change ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).prod
    (OpenPartialHomeomorph.refl ℂ)) (fibreCoordChart hL.out (curveSmoothLocusTriple x) y) = _
  simp only [OpenPartialHomeomorph.prod_apply, fst_fibreCoordChart,
    OpenPartialHomeomorph.refl_apply, id_eq]

/-- The source of the product chart at `x`: the points in the source of `fibreCoordChart` for
the triple of `x` whose projection lies in the source of the chart of `Moduli L` at `proj x`. -/
theorem curveSmoothLocusChart_source (x : curveSmoothLocus L) :
    (curveSmoothLocusChart x).source = {y : curveSmoothLocus L | (y : Moduli (Option L)) ∈
      (fibreCoordChart hL.out (curveSmoothLocusTriple x)).source ∧
      proj hL.out y ∈ (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
        (proj hL.out x)).source} := by
  ext y
  rw [curveSmoothLocusChart, OpenPartialHomeomorph.trans_source,
    curveSmoothLocusFibreChart_source]
  simp [fst_fibreCoordChart]

variable (L) in
/-- **The smooth locus of the universal curve is a smooth manifold**, modelled on
`EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ`: its charts over `Moduli L × ℂ` have smooth
transition maps (`hasGroupoid_curveSmoothLocus`), and `Moduli L × ℂ` is a smooth manifold. -/
instance isManifold_curveSmoothLocus :
    IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) ∞
      (curveSmoothLocus L) :=
  letI := curveSmoothLocusChartedSpace (L := L)
  haveI := hasGroupoid_curveSmoothLocus (L := L)
  isManifold_of_hasGroupoid_contMDiffGroupoid _ ∞ (curveSmoothLocus L)

/-! ### The projection and the sections on the smooth locus -/

variable (L) in
/-- **The universal curve is a submersion off the nodes.** The projection `proj` restricted to
the smooth locus `curveSmoothLocus L` is a smooth submersion to `Moduli L`: in the product chart
at `x` and the chart of `Moduli L` at `proj x` it is the first projection. -/
theorem isSubmersion_proj_curveSmoothLocus :
    IsSubmersion (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ∞
      (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) := by
  refine IsSubmersionOfComplement.isSubmersion (F := ℂ)
    (isSubmersionOfComplement_iff.2 fun x ↦ ?_)
  refine IsSubmersionAtOfComplement.mk_of_continuousAt
    ((continuous_proj hL.out).comp continuous_subtypeVal).continuousAt
    (ContinuousLinearEquiv.refl ℝ _) (chartAt _ x) (chartAt _ (proj hL.out x))
    (mem_chart_source _ x) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas _) fun p hp ↦ ?_
  simp only [mfld_simps, ContinuousLinearEquiv.coe_refl'] at hp ⊢
  have hp' := congrArg Prod.fst ((curveSmoothLocusChart x).right_inv hp)
  rwa [curveSmoothLocusChart_apply] at hp'

/-- The section `markSection i` as a map into the smooth locus of the universal curve, which it
does not leave (`markSection_notMem_nodeLocus`). -/
noncomputable def curveSmoothLocusMarkSection (i : L) (w : Moduli L) : curveSmoothLocus L :=
  ⟨markSection i w, markSection_notMem_nodeLocus i w⟩

omit hL in
/-- As a point of `Moduli (Option L)`, `curveSmoothLocusMarkSection i w` is `markSection i w`. -/
@[simp]
theorem coe_curveSmoothLocusMarkSection (i : L) (w : Moduli L) :
    (curveSmoothLocusMarkSection i w : Moduli (Option L)) = markSection i w :=
  (rfl)

/-- **The sections of the marks are smooth.** For a label `i`, the section `markSection i` is a
smooth map from `Moduli L` into the smooth locus of the universal curve. In the product chart at
a point of the section its first coordinate is the chart of `Moduli L` (`proj_markSection`), and
its fibre coordinate is either constant, if `i` is one of the labels of the chart, or a cross
ratio of the base point (`Moduli.contMDiffAt_affineChart_coe`). -/
theorem contMDiff_markSection_curveSmoothLocus (i : L) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) ∞
      (curveSmoothLocusMarkSection i) := by
  intro w
  set t := curveSmoothLocusTriple (curveSmoothLocusMarkSection i w)
  have hsrc := (mem_fibreCoordChart_source_iff hL.out t).1
    (mem_fibreCoordChart_curveSmoothLocusTriple_source (curveSmoothLocusMarkSection i w))
  refine contMDiffAt_iff_target.2 ⟨((continuous_markSection i).subtype_mk _).continuousAt, ?_⟩
  -- In the product chart, the section reads as the chart of `Moduli L` and the fibre coordinate.
  have h : extChartAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ))
      (curveSmoothLocusMarkSection i w) ∘ curveSmoothLocusMarkSection i =
      fun w' ↦ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) w w',
        OnePoint.affineChart ((markSection i w' : (Fin 4 ↪ Option L) → OnePoint ℂ)
          t.snocNone)) := by
    ext1 w'
    simp [fibreCoordChart_apply, t]
  rw [h]
  refine (contMDiffAt_extChartAt).prodMk_space ?_
  by_cases hq : Function.Injective fun k ↦ (t.snocNone k).getD i
  · simp only [markSection_apply_of_injective i _ hq]
    refine Moduli.contMDiffAt_affineChart_coe ?_
    rw [← markSection_apply_of_injective i w hq]
    exact hsrc.2
  · -- The label `i` is a label `t k` of the chart, and the fibre coordinate is constant.
    obtain ⟨k, hk⟩ : i ∈ range t := by
      by_contra hi
      refine hq fun a b hab ↦ ?_
      have : ∀ k, i ≠ t k := fun k hk ↦ hi ⟨k, hk.symm⟩
      fin_cases a <;> fin_cases b <;> simp_all [t.injective.eq_iff]
    simp only [markSection_apply_of_eq_none_of_eq_some i _ (t.snocNone_last)
      ((t.snocNone_castSucc k).trans (congrArg some hk))]
    exact contMDiffAt_const

end SymplecticGeometry.StableCurve

end
