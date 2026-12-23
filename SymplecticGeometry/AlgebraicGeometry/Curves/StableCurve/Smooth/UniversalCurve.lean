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
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Symplectic.AlmostComplex
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.FibreCoordinate
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.FibreCoordinate
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NormalizedCoords
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Projectivization
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.AffineChart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.Maps.DomRestrict

/-!
# The smooth locus of the universal curve, its product charts and its fibre structure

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
first factor and, on the second, the change of fibre coordinate, a cross ratio of the fibre
coordinate (`curveSmoothLocusFibreChart_symm_trans_apply`), which is smooth
(`Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords`), so they lie in the groupoid
`TauCeti.contMDiffGroupoid` of `Moduli L × ℂ` (`hasGroupoid_curveSmoothLocus`). The proof
follows Tau Ceti's `TauCeti.ContMDiffFiberBundle.hasGroupoid`, which does this for the
trivializations of a fibre bundle. The charts over the model space are then the composites
`ChartedSpace.comp`: the chart at `x` is the product chart `curveSmoothLocusChart x`, the chart
`curveSmoothLocusFibreChart x` followed by the chart of `Moduli L` at `proj h x` on the first
factor (`chartAt_curveSmoothLocus`). In these charts the projection is the first projection,
so it is a submersion, and a section of a mark has the base point as first coordinate and as
fibre coordinate a constant or a cross ratio of the base point, so it is smooth. The fibre
coordinate for any triple `t` is smooth where it is defined, since near each point it is a cross
ratio of the fibre coordinate of the chart there. So, near a point in the source of the chart for
`t`, the normalized coordinates of all marks, the new mark included, with respect to the marks of
`t` are smooth maps to `OnePoint ℂ`, and a cross ratio of four marks, three of which have distinct
coordinates there, is a cross ratio of these coordinates near that point, hence smooth where it is
finite. When the three marks other than the new mark share one coordinate, the cross ratio is,
near that point, a product of a cross ratio of the base point and one of the previous kind. When
the four marks form two pairs of equal coordinates instead, such a cross ratio, if finite, is near
the point a product of two cross ratios, each with three marks of distinct coordinates, through
a mark of the triple whose coordinate differs from both
(`exists_apply_eq_crossRatioOfPair_factors_of_two_pairs`). At most one label shares the coordinate
of the new mark, so these three cases cover every finite cross ratio with the new mark. A cross
ratio without the new mark is one of the base point, so every finite cross ratio is smooth on the
smooth locus, which makes its inclusion into `Moduli (Option L)` smooth. As in
`Smooth/Moduli.lean`, the instances on the base are scoped, and the structure on
`curveSmoothLocus L` is given directly rather than through charts of `Moduli (Option L)`. The
hypothesis `3 ≤ Fintype.card L` is a `Fact` instance: for two labels the smooth locus is a
single point, which has no chart of this model.

The complex structure of the fibres comes last. In the product chart at a point `y` and the chart
of `Moduli L` at `proj y`, the projection is the first projection, so its differential at `y` is
the first projection (`mfderiv_proj_curveSmoothLocus`) and the vertical tangent vectors at `y` are
the vectors `(0, w)`. The structure `curveSmoothLocusVerticalStructure y` is multiplication by `i`
on `w`. For a fixed base point, a change of product chart is a cross ratio in the fibre
coordinate (`curveSmoothLocusChart_symm_trans_apply`, from the same formula for the charts with
values in `Moduli L × ℂ`), which is holomorphic, so its differential
sends `(0, w)` to `(0, c * w)` for a complex number `c`
(`exists_tangentCoordChange_curveSmoothLocus_zero_prod`). Hence, near a point `y₀`, the structure
is the restriction of the endomorphism field whose reading in the trivialization of the
endomorphism bundle at `y₀` is the constant map that is zero on the base and multiplication by
`i` on the fibre. That field is smooth by Tau Ceti's
`Bundle.Trivialization.contMDiffOn_section_symmL`, and at a point `y` it is that map conjugated
by the tangent coordinate changes between the charts at `y` and at `y₀`
(`symmL_hom_trivializationAt_tangentSpace_apply`). The structure
and this property are the data `verticalStructure` and `exists_contMDiffOn_restrict` of a family
of nodal curves (`SymplecticGeometry.NodalCurveFamily`).

Along the fibre through a point `y`, read in the product chart at `y`, the base point is fixed and
the fibre coordinate of any triple `t` with `y` in its source is a Möbius map of the fibre
coordinate of the chart, with coefficients the normalized coordinates of the base point
(`eventually_proj_extChartAt_symm_eq_and_apply_snocNone_eq_crossRatio`). This is how holomorphy
along the fibres is read off for functions built from fibre coordinates.

## Main definitions

* `SymplecticGeometry.StableCurve.fibreCoordChart h t`: the open partial homeomorphism
  `y ↦ (proj h y, y q)` of `Moduli (Option L)` with `Moduli L × ℂ`, where `q` is the quadruple
  `some (t 0), some (t 1), some (t 2), none` and the value is read in `ℂ`.
* `SymplecticGeometry.StableCurve.curveSmoothLocus L`: the points of `Moduli (Option L)` off
  the node locus.
* `SymplecticGeometry.StableCurve.markSectionSmoothLocus i`: the section of the mark `i`, as a
  map into the smooth locus.
* `SymplecticGeometry.StableCurve.curveSmoothLocusFibreChart x`,
  `SymplecticGeometry.StableCurve.curveSmoothLocusChartedSpace`: the charts of the smooth locus
  with values in `Moduli L × ℂ`, and the charted space structure over `Moduli L × ℂ` that they
  form, which is not an instance.
* `SymplecticGeometry.StableCurve.curveSmoothLocusChart x`: the product chart of the smooth
  locus at `x`, and the `ChartedSpace` instance whose chart at `x` it is.
* `SymplecticGeometry.StableCurve.curveSmoothLocusVerticalStructure y`: the complex structure of
  the fibre on the vertical tangent space at a point `y` of the smooth locus.

## Main results

* `SymplecticGeometry.StableCurve.fibreCoordChart_source`: its source is the part of
  `uniqueCoordLocus t` where the coordinate is finite.
* `SymplecticGeometry.StableCurve.fibreCoordChart_source_subset_compl_nodeLocus`: the source
  avoids the node locus.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_addMark_mem_fibreCoordChart_source_iff`: the
  points of the source in each fibre, read on a stable tree.
* `SymplecticGeometry.StableCurve.TreeCurve.injective_pointToward_of_mem_fibreCoordChart_source`: in
  each fibre, the points of the source lie on the component where the marks of the triple
  project to distinct points.
* `SymplecticGeometry.StableCurve.exists_mem_fibreCoordChart_source`: every point off the node
  locus lies in the source of the chart of some triple of labels.
* `SymplecticGeometry.StableCurve.coe_snd_fibreCoordChart_eq_crossRatio`: the change of fibre
  coordinate between two product charts.
* `SymplecticGeometry.StableCurve.curveSmoothLocusFibreChart_symm_trans_apply`: the transition
  maps of the charts over `Moduli L × ℂ`.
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
* `SymplecticGeometry.StableCurve.contMDiffOn_affineChart_apply_snocNone_curveSmoothLocus`: the
  fibre coordinate of every product chart `fibreCoordChart h t` is smooth on the part of the smooth
  locus in its source, also where the charts of the manifold structure use another triple.
* `SymplecticGeometry.StableCurve.contMDiffAt_affineChart_apply_curveSmoothLocus`: a finite cross
  ratio of four marks, three of which have pairwise distinct normalized coordinates at a point, is
  smooth there.
* `contMDiffAt_affineChart_apply_curveSmoothLocus_of_normalizedCoords_eq`, in the namespace
  `SymplecticGeometry.StableCurve`: a finite cross ratio of the new mark and three marks that
  share one normalized coordinate at a point is smooth there.
* `SymplecticGeometry.StableCurve.contMDiffAt_affineChart_apply_curveSmoothLocus_of_two_pairs`: so
  is a finite cross ratio of four marks that form two pairs, each pair with one normalized
  coordinate at the point and the two coordinates distinct.
* `contMDiffAt_affineChart_apply_curveSmoothLocus_of_none_mem`, in the namespace
  `SymplecticGeometry.StableCurve`: every finite cross ratio with the new mark is smooth.
* `SymplecticGeometry.StableCurve.contMDiff_subtypeVal_curveSmoothLocus`: the inclusion of the
  smooth locus into `Moduli (Option L)` is smooth.
* `SymplecticGeometry.StableCurve.exists_tangentCoordChange_curveSmoothLocus_zero_prod`: the
  changes of product chart are complex linear on the vertical vectors.
* `SymplecticGeometry.StableCurve.mem_ker_mfderiv_proj_curveSmoothLocus_iff`: the vertical tangent
  vectors at `y` are those with vanishing first component in the product chart at `y`.
* `SymplecticGeometry.StableCurve.exists_contMDiffOn_restrict_curveSmoothLocusVerticalStructure`:
  near each point, the complex structures of the fibres are the restrictions of a smooth
  endomorphism field of the tangent bundle.
* `eventually_proj_extChartAt_symm_eq_and_apply_snocNone_eq_crossRatio`, in the namespace
  `SymplecticGeometry.StableCurve`: along the fibre through `y`, read in the product chart at
  `y`, the value at the quadruple of any triple is a finite cross ratio of the fibre coordinate
  of the chart.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the description of the space of stable curves by cross ratios.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry.StableCurve

open TauCeti NodalGluing Manifold Bundle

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

/-- **The source of the product chart in a fibre lies on one component.** For a stable tree `C`
and a point `σ` of its normalization that is not a flag point, if the point of `C.addMark` at the
image of `σ` lies in the source of `fibreCoordChart h t`, the marks of `t` project to pairwise
distinct points of the component of `σ`. Three labels have at most one such component
(`TreeCurve.eq_of_injective_pointToward`). -/
theorem TreeCurve.injective_pointToward_of_mem_fibreCoordChart_source
    [DecidableEq L] {C : TreeCurve L} (hC : C.IsStable) {σ : Σ _ : C.V, OnePoint ℂ}
    (hσ : σ ∉ flagPointSet C.data)
    (hs : (C.addMark (Quotient.mk _ σ)).toModuli (hC.addMark _) ∈ (fibreCoordChart h t).source) :
    Function.Injective fun k ↦ C.pointToward σ.1 (t k) := by
  obtain ⟨v, z, hv, -, he, -⟩ := (toModuli_addMark_mem_fibreCoordChart_source_iff h t hC _).1 hs
  rwa [eq_of_mk_eq_of_notMem_flagPointSet hσ he]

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

/-- The section `markSection i` of the mark `i`, as a map into the smooth locus of the universal
curve: it never meets the node locus (`markSection_notMem_nodeLocus`). -/
noncomputable def markSectionSmoothLocus (i : L) : Moduli L → curveSmoothLocus L :=
  Set.codRestrict (markSection i) (nodeLocus L)ᶜ (markSection_notMem_nodeLocus i)

/-- The points of the smooth locus in the source of `fibreCoordChart h t` form an open set. -/
theorem isOpen_setOf_mem_fibreCoordChart_source :
    IsOpen {y : curveSmoothLocus L | (y : Moduli (Option L)) ∈ (fibreCoordChart h t).source} :=
  (fibreCoordChart h t).open_source.preimage continuous_subtypeVal

@[simp]
theorem coe_markSectionSmoothLocus (i : L) (w : Moduli L) :
    (markSectionSmoothLocus i w : Moduli (Option L)) = markSection i w :=
  (rfl)

/-- The section of a mark is continuous as a map into the smooth locus. -/
theorem continuous_markSectionSmoothLocus (i : L) : Continuous (markSectionSmoothLocus i) :=
  (continuous_markSection i).codRestrict _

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

/-- The transition map from the chart of the smooth locus at `x` with values in `Moduli L × ℂ` to
the one at `x'` is the identity on the first factor. -/
theorem fst_curveSmoothLocusFibreChart_symm_trans {x x' : curveSmoothLocus L} {p : Moduli L × ℂ}
    (hp : p ∈ ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x').source) :
    (((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x') p).1 = p.1 := by
  have hyp := (curveSmoothLocusFibreChart x).right_inv hp.1
  rw [curveSmoothLocusFibreChart_apply] at hyp
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, curveSmoothLocusFibreChart_apply,
    fst_fibreCoordChart, ← fst_fibreCoordChart hL.out (curveSmoothLocusTriple x), hyp]

/-- On the source of the transition map from the chart of the smooth locus at `x` with values in
`Moduli L × ℂ` to the one at `x'`, the second coordinate, read in `OnePoint ℂ`, is a cross ratio
of the fibre coordinate whose coefficients are the normalized coordinates of the marks of the
triple of `x'` on the base point, with respect to the marks of the triple of `x`
(`coe_snd_fibreCoordChart_eq_crossRatio`). -/
theorem coe_snd_curveSmoothLocusFibreChart_symm_trans {x x' : curveSmoothLocus L}
    {p : Moduli L × ℂ}
    (hp : p ∈ ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x').source) :
    ((((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x') p).2 :
        OnePoint ℂ) = OnePoint.crossRatio
      (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
      (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
      (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2)) p.2 := by
  obtain ⟨hpt, hps⟩ := hp
  have hy := (curveSmoothLocusFibreChart x).map_target hpt
  have hyp := (curveSmoothLocusFibreChart x).right_inv hpt
  rw [mem_preimage, curveSmoothLocusFibreChart_source] at hps
  rw [curveSmoothLocusFibreChart_source] at hy
  rw [curveSmoothLocusFibreChart_apply] at hyp
  have hp1 : proj hL.out ((curveSmoothLocusFibreChart x).symm p : Moduli (Option L)) = p.1 := by
    rw [← fst_fibreCoordChart hL.out (curveSmoothLocusTriple x), hyp]
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, curveSmoothLocusFibreChart_apply,
    ← hp1, ← congrArg Prod.snd hyp]
  exact coe_snd_fibreCoordChart_eq_crossRatio hL.out hy hps

/-- On the source of the transition map from the chart of the smooth locus at `x` with values in
`Moduli L × ℂ` to the one at `x'`, the cross ratio that gives the change of fibre coordinate is
finite. -/
theorem crossRatio_normalizedCoords_curveSmoothLocusTriple_ne_infty {x x' : curveSmoothLocus L}
    {p : Moduli L × ℂ}
    (hp : p ∈ ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x').source) :
    OnePoint.crossRatio
      (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
      (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
      (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2)) p.2 ≠
      OnePoint.infty := by
  rw [← coe_snd_curveSmoothLocusFibreChart_symm_trans hp]
  exact OnePoint.coe_ne_infty _

/-- **The transition maps of the smooth locus over `Moduli L × ℂ`.** On the source of the
transition map from the chart at `x` to the chart at `x'`, the first coordinate is unchanged, and
the second is the cross ratio of `coe_snd_curveSmoothLocusFibreChart_symm_trans`, read in `ℂ`. -/
theorem curveSmoothLocusFibreChart_symm_trans_apply {x x' : curveSmoothLocus L}
    {p : Moduli L × ℂ}
    (hp : p ∈ ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x').source) :
    ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x') p =
      (p.1, OnePoint.affineChart (OnePoint.crossRatio
        (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
        (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
        (normalizedCoords p.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2)) p.2)) := by
  rw [← coe_snd_curveSmoothLocusFibreChart_symm_trans hp, OnePoint.affineChart_coe,
    ← fst_curveSmoothLocusFibreChart_symm_trans hp]

/-- **The transition maps of the smooth locus over `Moduli L × ℂ` are smooth.** The charts of
`curveSmoothLocusChartedSpace` differ by maps of `Moduli L × ℂ` that are the identity on the
first factor and, on the second, a cross ratio whose coefficients are smooth functions of the
base point (`curveSmoothLocusFibreChart_symm_trans_apply`,
`Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords`). -/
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
      ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x').source :=
    ((contMDiffOn_fst.prodMk (Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords
      (curveSmoothLocusTriple x) (curveSmoothLocusTriple x'))).mono fun _ hp ↦
        crossRatio_normalizedCoords_curveSmoothLocusTriple_ne_infty hp).congr
      fun _ hp ↦ curveSmoothLocusFibreChart_symm_trans_apply hp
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

/-- The extended chart of `curveSmoothLocus L` at `x` is the product chart at `x`, since the
model `𝓘(ℝ, EuclideanSpace ℝ _).prod 𝓘(ℝ, ℂ)` is the identity. -/
theorem extChartAt_curveSmoothLocus_apply (x y : curveSmoothLocus L) :
    extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) x y =
      curveSmoothLocusChart x y := by
  simp [chartAt_curveSmoothLocus]

/-- The inverse of the product chart at `x` carries the first coordinate back to `Moduli L` by
the inverse of the chart at `proj x`, and then applies the inverse of
`curveSmoothLocusFibreChart x`. -/
theorem curveSmoothLocusChart_symm_apply (x : curveSmoothLocus L)
    (q : ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) :
    (curveSmoothLocusChart x).symm q = (curveSmoothLocusFibreChart x).symm
      ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm q.1,
        q.2) :=
  -- The domain `ModelProd _ ℂ` of the inverse is not syntactically the product type of
  -- `OpenPartialHomeomorph.prod`, so `OpenPartialHomeomorph.prod_symm_apply` does not fire on it;
  -- the two sides agree by definition.
  (rfl)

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

/-- The target of the product chart at `x`: the points `q` whose first coordinate lies in the
target of the chart of `Moduli L` at `proj x`, and such that `q` with its first coordinate carried
back to `Moduli L` by that chart lies in the target of `curveSmoothLocusFibreChart x`. -/
theorem curveSmoothLocusChart_target (x : curveSmoothLocus L) :
    (curveSmoothLocusChart x).target =
      {q : ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ |
        q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).target ∧
        ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm q.1,
          q.2) ∈ (curveSmoothLocusFibreChart x).target} := by
  ext q
  rw [curveSmoothLocusChart, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff,
    Set.mem_preimage, OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.refl_target]
  -- As in `curveSmoothLocusChart_symm_apply`, `q : ModelProd _ ℂ` is not syntactically of the
  -- product type of `OpenPartialHomeomorph.prod`, so `Set.mem_prod` and
  -- `OpenPartialHomeomorph.prod_symm_apply` do not fire; both sides agree by definition.
  exact and_congr ⟨fun h ↦ h.1, fun h ↦ ⟨h, Set.mem_univ _⟩⟩ Iff.rfl

/-- On the target of the product chart at `x`, the chart of `Moduli L` at `proj x` sends the
projection of the inverse of the chart to the first coordinate. -/
theorem chartAt_proj_curveSmoothLocusChart_symm (x : curveSmoothLocus L)
    {p : ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ}
    (hp : p ∈ (curveSmoothLocusChart x).target) :
    chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)
      (proj hL.out ((curveSmoothLocusChart x).symm p)) = p.1 := by
  have hp' := congrArg Prod.fst ((curveSmoothLocusChart x).right_inv hp)
  rwa [curveSmoothLocusChart_apply] at hp'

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

/-- **Maps into the smooth locus are read in a product chart.** A map `f` into `curveSmoothLocus L`
is `C^n` within `s` at `x` if, near `x` within `s`, it lands in the source of `fibreCoordChart`
for the triple of `f x`, and both components of that chart along `f` are `C^n` within `s` at `x`. -/
theorem contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] {n : ℕ∞} {f : N → curveSmoothLocus L} {s : Set N}
    {x : N} (hf : ∀ᶠ y in 𝓝[s] x, (f y : Moduli (Option L)) ∈
      (fibreCoordChart hL.out (curveSmoothLocusTriple (f x))).source)
    (hp : ContMDiffWithinAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) n
      (fun y ↦ proj hL.out (f y)) s x)
    (hc : ContMDiffWithinAt I 𝓘(ℝ, ℂ) n
      (fun y ↦ (fibreCoordChart hL.out (curveSmoothLocusTriple (f x)) (f y)).2) s x) :
    ContMDiffWithinAt I (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) n
      f s x := by
  set e := fibreCoordChart hL.out (curveSmoothLocusTriple (f x))
  have hx := mem_fibreCoordChart_curveSmoothLocusTriple_source (f x)
  have he : ContinuousWithinAt (fun y ↦ e (f y)) s x := continuousWithinAt_prod_iff.2
    ⟨by simpa [Function.comp_def, e] using hp.continuousWithinAt, hc.continuousWithinAt⟩
  refine contMDiffWithinAt_iff_target.2 ⟨IsInducing.subtypeVal.continuousWithinAt_iff.2 <|
    ((e.continuousAt_symm (e.map_source hx)).comp_continuousWithinAt_of_eq he rfl)
      |>.congr_of_eventuallyEq (hf.mono fun y hy ↦ (e.left_inv hy).symm) (e.left_inv hx).symm, ?_⟩
  have heq : extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      (f x) ∘ f = fun y ↦ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
        (proj hL.out (f x)) (proj hL.out (f y)), (e (f y)).2) :=
    funext fun y ↦ by simp [e]
  exact heq ▸ (contMDiffAt_extChartAt.comp_contMDiffWithinAt x hp).prodMk_space hc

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
  exact chartAt_proj_curveSmoothLocusChart_symm x hp

/-- **The sections of the marks are smooth.** For a label `i`, the section `markSection i`, read in
the smooth locus of the universal curve (`markSectionSmoothLocus i`), is a smooth map from
`Moduli L` into it. In the product chart at
a point of the section its first coordinate is the chart of `Moduli L` (`proj_markSection`), and
its fibre coordinate is either constant, if `i` is one of the labels of the chart, or a cross
ratio of the base point (`Moduli.contMDiffAt_affineChart_coe`). -/
theorem contMDiff_markSection_curveSmoothLocus (i : L) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) ∞
      (markSectionSmoothLocus i) := by
  intro w
  set s := markSectionSmoothLocus i
  set t := curveSmoothLocusTriple (s w)
  have hsrc := (mem_fibreCoordChart_source_iff hL.out t).1
    (mem_fibreCoordChart_curveSmoothLocusTriple_source (s w))
  refine contMDiffAt_iff_target.2 ⟨(continuous_markSectionSmoothLocus i).continuousAt, ?_⟩
  -- In the product chart, the section reads as the chart of `Moduli L` and the fibre coordinate.
  have h : extChartAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ))
      (s w) ∘ s =
      fun w' ↦ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) w w',
        OnePoint.affineChart ((markSection i w' : (Fin 4 ↪ Option L) → OnePoint ℂ)
          t.snocNone)) := by
    ext1 w'
    simp [fibreCoordChart_apply, s, t]
  rw [h]
  refine (contMDiffAt_extChartAt).prodMk_space ?_
  by_cases hq : Function.Injective fun k ↦ (t.snocNone k).getD i
  · simp only [markSection_apply_of_injective i _ hq]
    refine Moduli.contMDiffAt_affineChart_coe ?_
    rw [← markSection_apply_of_injective i w hq]
    exact hsrc.2
  · -- The label `i` is a label `t k` of the chart, and the fibre coordinate is constant.
    obtain ⟨a, b, ha, hb⟩ := t.snocNone.exists_eq_none_eq_some_of_not_injective_getD hq
    simp only [markSection_apply_of_eq_none_of_eq_some i _ ha hb]
    exact contMDiffAt_const

/-- **The fibre coordinate of each product chart is smooth.** For three distinct labels `t`, the
value at the quadruple `some (t 0), some (t 1), some (t 2), none`, read in `ℂ`, is a smooth
function on the points of the smooth locus in the source of `fibreCoordChart` for `t`; it is the
second component of that chart (`fibreCoordChart_apply`). The triple `t` need not be the triple of
the product chart at the point: near a point `y`, this function is a cross ratio of the fibre
coordinate for the triple of `y` whose coefficients are normalized coordinates of the base point
(`coe_snd_fibreCoordChart_eq_crossRatio`). -/
theorem contMDiffOn_affineChart_apply_snocNone_curveSmoothLocus (t : Fin 3 ↪ L) :
    ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
          t.snocNone))
      {y | (y : Moduli (Option L)) ∈ (fibreCoordChart hL.out t).source} := by
  let := curveSmoothLocusChartedSpace (L := L)
  refine fun y hy ↦ ContMDiffAt.contMDiffWithinAt ?_
  set s := curveSmoothLocusTriple y
  have hys := mem_fibreCoordChart_curveSmoothLocusTriple_source y
  -- The chart at `y` with values in `Moduli L × ℂ` is smooth at `y`.
  have hF := contMDiffAt_chartAt_comp
    (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ))
    (X := Moduli L × ℂ) (n := ∞) y
  -- At `y`, the cross ratio that gives the fibre coordinate for `t` is finite.
  have hfin : OnePoint.crossRatio (normalizedCoords (proj hL.out y) s (t 0))
      (normalizedCoords (proj hL.out y) s (t 1)) (normalizedCoords (proj hL.out y) s (t 2))
      (fibreCoordChart hL.out s y).2 ≠ OnePoint.infty := by
    rw [← coe_snd_fibreCoordChart_eq_crossRatio hL.out hys hy]
    exact OnePoint.coe_ne_infty _
  have hG := (Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords s t).contMDiffAt
    ((Moduli.isOpen_setOf_crossRatio_normalizedCoords_ne_infty s t).mem_nhds
      (x := (proj hL.out y, (fibreCoordChart hL.out s y).2)) hfin)
  refine (hG.comp y hF).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_mem_fibreCoordChart_source hL.out t).mem_nhds hy,
    (isOpen_setOf_mem_fibreCoordChart_source hL.out s).mem_nhds hys] with y' h1 h2
  have hc : chartAt (Moduli L × ℂ) y y' = (proj hL.out y', (fibreCoordChart hL.out s y').2) :=
    (curveSmoothLocusFibreChart_apply y y').trans (Prod.ext (fst_fibreCoordChart hL.out _ _) rfl)
  rw [Function.comp_apply, hc, ← coe_snd_fibreCoordChart_eq_crossRatio hL.out h2 h1,
    OnePoint.affineChart_coe, fibreCoordChart_apply]

/-- **The normalized coordinates on the smooth locus are smooth.** Let `y₀` be a point of the
smooth locus in the source of `fibreCoordChart` for a triple `t`. For every `j : Option L`, the
normalized coordinate of the mark `j` with respect to the marks `some (t 0)`, `some (t 1)`,
`some (t 2)` is a smooth map to `OnePoint ℂ` at `y₀`: for `j = some i` it is the normalized
coordinate of `i` on the base point (`normalizedCoords_proj`), and for `j = none` it is the fibre
coordinate (`contMDiffOn_affineChart_apply_snocNone_curveSmoothLocus`). -/
theorem contMDiffAt_normalizedCoords_curveSmoothLocus {y₀ : curveSmoothLocus L} {t : Fin 3 ↪ L}
    (ht : (y₀ : Moduli (Option L)) ∈ (fibreCoordChart hL.out t).source) (j : Option L) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : curveSmoothLocus L ↦ normalizedCoords
        ((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) (t.trans .some) j) y₀ := by
  cases j with
  | some i =>
    simp only [← normalizedCoords_proj hL.out]
    exact ((Moduli.contMDiff_normalizedCoords t i).comp
      (isSubmersion_proj_curveSmoothLocus L).contMDiff).contMDiffAt
  | none =>
    simp only [normalizedCoords_of_notMem _ t.none_notMem_range_trans_some,
      ← Function.Embedding.snocNone_def]
    refine (OnePoint.contMDiffAt_iff_of_ne_infty (f := fun y : curveSmoothLocus L ↦
      ((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone)
      ((mem_fibreCoordChart_source_iff hL.out t).1 ht).2).2
      ⟨((Moduli.continuous_coe_apply _).comp continuous_subtypeVal).continuousAt, ?_⟩
    exact (contMDiffOn_affineChart_apply_snocNone_curveSmoothLocus t).contMDiffAt
      (((fibreCoordChart hL.out t).open_source.preimage continuous_subtypeVal).mem_nhds ht)

/-- **A cross ratio with three apart marks is smooth on the smooth locus.** Let `y₀` be a point of
the smooth locus in the source of `fibreCoordChart` for a triple `t`, and `q` a quadruple of
`Option L` at which `y₀` is finite. If the first three marks of `q` have pairwise distinct
normalized coordinates at `y₀` with respect to `some (t 0)`, `some (t 1)`, `some (t 2)`, then the
value at `q`, read in `ℂ`, is smooth at `y₀`. Near `y₀` the three coordinates stay apart, so the
value at `q` is the cross ratio of the four normalized coordinates of the marks of `q`
(`apply_eq_crossRatio_normalizedCoords`), which are smooth
(`contMDiffAt_normalizedCoords_curveSmoothLocus`). -/
theorem contMDiffAt_affineChart_apply_curveSmoothLocus_of_injective {y₀ : curveSmoothLocus L}
    {t : Fin 3 ↪ L} (ht : (y₀ : Moduli (Option L)) ∈ (fibreCoordChart hL.out t).source)
    {q : Fin 4 ↪ Option L}
    (hq : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q ≠ OnePoint.infty)
    (hinj : Function.Injective fun k ↦ normalizedCoords
      ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) (t.trans .some)
        (Fin.Embedding.init q k)) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q))
      y₀ := by
  set N : Option L → curveSmoothLocus L → OnePoint ℂ := fun j y ↦ normalizedCoords
    ((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) (t.trans .some) j
  have hN (j : Option L) : ContMDiffAt
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (N j) y₀ :=
    contMDiffAt_normalizedCoords_curveSmoothLocus ht j
  -- Near `y₀` the coordinates of the first three marks of `q` stay apart.
  have hne {k l : Fin 3} (hkl : k ≠ l) : ∀ᶠ y in 𝓝 y₀,
      N (Fin.Embedding.init q k) y ≠ N (Fin.Embedding.init q l) y :=
    ((hN _).continuousAt.ne_iff_eventually_ne (hN _).continuousAt).1 (hinj.ne hkl)
  -- There, the value at `q` is the cross ratio of the coordinates of the marks of `q`.
  have heq (y : curveSmoothLocus L)
      (hy : Function.Injective fun k ↦ N (Fin.Embedding.init q k) y) :
      ((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q =
        OnePoint.crossRatio (N (q 0) y) (N (q 1) y) (N (q 2) y) (N (q 3) y) :=
    apply_eq_crossRatio_normalizedCoords (y : Moduli (Option L)).property hy
  have hfin : OnePoint.crossRatio (N (q 0) y₀) (N (q 1) y₀) (N (q 2) y₀) (N (q 3) y₀) ≠
      OnePoint.infty := by
    rwa [← heq y₀ hinj]
  refine (OnePoint.contMDiffAt_affineChart_crossRatio hfin (hN _) (hN _) (hN _)
    (hN _)).congr_of_eventuallyEq ?_
  filter_upwards [hne (by decide : (0 : Fin 3) ≠ 1), hne (by decide : (0 : Fin 3) ≠ 2),
    hne (by decide : (1 : Fin 3) ≠ 2)] with y h01 h02 h12
  rw [heq y (Fin.injective_three_iff.2 ⟨h01, h02, h12⟩)]

/-- **Smoothness of a cross ratio does not change under a reordering that keeps its values.** Let
`σ` be a permutation of `Fin 4` such that every `w ∈ moduliSet (Option L)` takes the same value at
`q ∘ σ` as at `q`, for every quadruple `q`, such as those of
`exists_perm_apply_three_eq_and_apply_trans_eq`. Then the value at `q ∘ σ`, read in `ℂ`, is smooth
at a point `y₀` of the smooth locus if and only if the value at `q` is. -/
theorem contMDiffAt_affineChart_apply_trans_curveSmoothLocus_iff {σ : Equiv.Perm (Fin 4)}
    (hσ : ∀ {w : (Fin 4 ↪ Option L) → OnePoint ℂ}, w ∈ moduliSet (Option L) →
      ∀ q, w (σ.toEmbedding.trans q) = w q)
    {q : Fin 4 ↪ Option L} {y₀ : curveSmoothLocus L} :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun y : curveSmoothLocus L ↦ OnePoint.affineChart
          (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) (σ.toEmbedding.trans q)))
        y₀ ↔
      ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun y : curveSmoothLocus L ↦
          OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q))
        y₀ := by
  have hfun : (fun y : curveSmoothLocus L ↦ OnePoint.affineChart
      (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) (σ.toEmbedding.trans q))) =
      fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q) :=
    funext fun y ↦ by rw [hσ (y : Moduli (Option L)).property]
  rw [hfun]

/-- **A cross ratio with three apart marks is smooth on the smooth locus, in any order.** Let `y₀`
be a point of the smooth locus in the source of `fibreCoordChart` for a triple `t`, and `q` a
quadruple of `Option L` at which `y₀` is finite. If, leaving out the mark `q k` for some `k`, the
other three marks of `q` have pairwise distinct normalized coordinates at `y₀` with respect to
`some (t 0)`, `some (t 1)`, `some (t 2)`, then the value at `q`, read in `ℂ`, is smooth at `y₀`.
A permutation of the Klein four-group moves `q k` to the last place without changing the value
(`exists_perm_apply_three_eq_and_apply_trans_eq`), and the reordered quadruple is the case of
`contMDiffAt_affineChart_apply_curveSmoothLocus_of_injective`. -/
theorem contMDiffAt_affineChart_apply_curveSmoothLocus {y₀ : curveSmoothLocus L}
    {t : Fin 3 ↪ L} (ht : (y₀ : Moduli (Option L)) ∈ (fibreCoordChart hL.out t).source)
    {q : Fin 4 ↪ Option L}
    (hq : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q ≠ OnePoint.infty)
    (k : Fin 4) (hk : ∀ i j, i ≠ k → j ≠ k → i ≠ j →
      normalizedCoords ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
          (t.trans .some) (q i) ≠
        normalizedCoords ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
          (t.trans .some) (q j)) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q))
      y₀ := by
  -- A reordering `σ` of `q` with the same values that puts `q k` last.
  obtain ⟨σ, hσk, hσ⟩ := exists_perm_apply_three_eq_and_apply_trans_eq (L := Option L) k
  rw [← contMDiffAt_affineChart_apply_trans_curveSmoothLocus_iff hσ]
  refine contMDiffAt_affineChart_apply_curveSmoothLocus_of_injective ht
    (by rwa [hσ (y₀ : Moduli (Option L)).property]) ?_
  have hσ3 (i : Fin 3) : σ i.castSucc ≠ k := by
    rw [← hσk]
    exact σ.injective.ne (Fin.castSucc_lt_last i).ne
  intro i j hij
  by_contra h
  exact hk _ _ (hσ3 i) (hσ3 j) (fun e ↦ h (Fin.castSucc_injective _ (σ.injective e))) hij

/-- **A product of two smooth cross ratios is smooth.** Let `y₀` be a point of the smooth locus,
and `q₁`, `q₂`, `q` the quadruples `c, b, a, d`, `c, d, a, e` and `c, b, a, e` of `Option L`. If
the values at `q₁` and `q₂` are finite at `y₀` and, read in `ℂ`, smooth at `y₀`, then so is the
value at `q`, which is their product near `y₀` (`apply_eq_coe_mul`). -/
theorem contMDiffAt_affineChart_apply_curveSmoothLocus_of_coe_eq_mul
    {y₀ : curveSmoothLocus L} {a b c d e : Option L} {q₁ q₂ q : Fin 4 ↪ Option L}
    (h₁ : ⇑q₁ = ![c, b, a, d]) (h₂ : ⇑q₂ = ![c, d, a, e]) (h : ⇑q = ![c, b, a, e])
    (hq₁ : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q₁ ≠ OnePoint.infty)
    (hq₂ : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q₂ ≠ OnePoint.infty)
    (hf₁ : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ) ∞ (fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q₁))
      y₀)
    (hf₂ : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ) ∞ (fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q₂))
      y₀) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q))
      y₀ := by
  have hc (r : Fin 4 ↪ Option L) : ContinuousAt
      (fun y : curveSmoothLocus L ↦ ((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) r)
      y₀ :=
    ((Moduli.continuous_coe_apply _).comp continuous_subtypeVal).continuousAt
  refine (hf₁.mul hf₂).congr_of_eventuallyEq ?_
  filter_upwards [(hc q₁).eventually_ne hq₁, (hc q₂).eventually_ne hq₂] with y hy₁ hy₂
  rw [apply_eq_coe_mul (y : Moduli (Option L)).property h₁ h₂ h
    (OnePoint.coe_affineChart_of_ne_infty hy₁).symm (OnePoint.coe_affineChart_of_ne_infty hy₂).symm,
    OnePoint.affineChart_coe, Pi.mul_apply]

/-- **A cross ratio of three marks of one coordinate and the new mark is smooth.** Let `y₀` be a
point of the smooth locus in the source of `fibreCoordChart` for a triple `t`, and `q` the
quadruple `some c, some b, some a, none` of `Option L`, at which `y₀` is finite. If `c`, `b` and
`a` have one and the same normalized coordinate `p` at `y₀` with respect to `some (t 0)`,
`some (t 1)`, `some (t 2)`, then the value at `q`, read in `ℂ`, is smooth at `y₀`.

The coordinate of `none` differs from `p`, since at most one label shares it, and one of the labels
`d` of `t` has a coordinate outside both (`Function.Injective.exists_apply_ne_and_ne`). At `y₀` the
value at `c, d, a, none` is `1` (`apply_eq_crossRatioOfPair_of_normalizedCoords_eq`), and the value
at `c, b, a, d` is the value at `q` (`apply_eq_apply_of_normalizedCoords_ne`), hence finite. Near
`y₀` the value at `q` is then the product of the values at `c, b, a, d`, a cross ratio of the base
point (`proj_apply`), and at `c, d, a, none`, whose marks other than `c` have distinct coordinates
(`contMDiffAt_affineChart_apply_curveSmoothLocus`), by `apply_eq_coe_mul`. -/
theorem contMDiffAt_affineChart_apply_curveSmoothLocus_of_coe_eq_of_normalizedCoords_eq
    {y₀ : curveSmoothLocus L} {t : Fin 3 ↪ L}
    (ht : (y₀ : Moduli (Option L)) ∈ (fibreCoordChart hL.out t).source) {q : Fin 4 ↪ Option L}
    (hq : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q ≠ OnePoint.infty)
    {c b a : L} (hqv : ⇑q = ![some c, some b, some a, none])
    (hc : normalizedCoords ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (t.trans .some) (some c) =
      normalizedCoords ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (t.trans .some) (some a))
    (hb : normalizedCoords ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (t.trans .some) (some b) =
      normalizedCoords ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (t.trans .some) (some a)) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q))
      y₀ := by
  set N : Option L → OnePoint ℂ := normalizedCoords
    ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) (t.trans .some)
  set p := N (some a)
  have hcb : c ≠ b := fun h ↦ q.injective.ne (by decide : (0 : Fin 4) ≠ 1) (by simp [hqv, h])
  have hca : c ≠ a := fun h ↦ q.injective.ne (by decide : (0 : Fin 4) ≠ 2) (by simp [hqv, h])
  have hba : b ≠ a := fun h ↦ q.injective.ne (by decide : (1 : Fin 4) ≠ 2) (by simp [hqv, h])
  -- The common coordinate `p` differs from the coordinate of `none`.
  have hpn : p ≠ N none := fun h ↦ hca <|
    ((mem_uniqueCoordLocus_iff t).1 ((mem_fibreCoordChart_source_iff hL.out t).1 ht).1)
      (show N (some c) = N none from hc.trans h) (show N (some a) = N none from h)
  -- A label `d` of `t` whose coordinate is neither `p` nor that of `none`.
  obtain ⟨m, hmp, hmn⟩ : ∃ m, N (some (t m)) ≠ p ∧ N (some (t m)) ≠ N none := by
    simpa only [Function.Embedding.trans_apply, Function.Embedding.some_apply] using
      (injective_normalizedCoords_apply_self _ (t.trans .some)).exists_apply_ne_and_ne
        (by decide) p (N none)
  set d := t m
  have hdc : d ≠ c := fun h ↦ hmp (by rw [h, hc])
  have hdb : d ≠ b := fun h ↦ hmp (by rw [h, hb])
  have hda : d ≠ a := fun h ↦ hmp (by rw [h])
  -- The quadruples `c, b, a, d` and `c, d, a, none`.
  let q₁ : Fin 4 ↪ L := ⟨![c, b, a, d], Fin.injective_four_iff.2 (by
    simp [hcb, hca, hba, Ne.symm hdc, Ne.symm hdb, Ne.symm hda])⟩
  let q₂ : Fin 4 ↪ Option L := ⟨![some c, some d, some a, none], Fin.injective_four_iff.2 (by
    simp [hca, hdc.symm, hda])⟩
  have hq₁ : ⇑(q₁.trans .some) = ![some c, some b, some a, some d] := by
    ext i
    fin_cases i <;> rfl
  -- At `y₀`, the value at `c, d, a, none` is `1`.
  have h₂ : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q₂ = (1 : ℂ) := by
    rw [apply_eq_crossRatioOfPair_of_normalizedCoords_eq (y₀ : Moduli (Option L)).property
      (t := t.trans .some) (c := p) (k := 0) (l := 2) (by decide) hc rfl ?_,
      OnePoint.crossRatioOfPair_zero_two]
    intro j hj0 hj2
    fin_cases j
    · exact absurd rfl hj0
    · exact hmp
    · exact absurd rfl hj2
    · exact hpn.symm
  -- At `y₀`, the value at `c, b, a, d` is the value at `q`, hence finite.
  have hfin₁ : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) (q₁.trans .some) ≠
      OnePoint.infty := by
    rwa [apply_eq_apply_of_normalizedCoords_ne (y₀ : Moduli (Option L)).property
      (t := t.trans .some) (c := p) (q := q) (q' := q₁.trans .some) (k := 3)
      (fun j hj ↦ by rw [hq₁, hqv]; fin_cases j <;> first | rfl | exact absurd rfl hj)
      (by rw [hqv]; exact hpn.symm) (by rw [hq₁]; exact hmp)
      (fun j hj ↦ by rw [hqv]; fin_cases j; exacts [hc, hb, rfl, absurd rfl hj])]
  have hfin₂ : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q₂ ≠
      OnePoint.infty := by
    rw [h₂]
    exact OnePoint.coe_ne_infty _
  -- The value at `c, b, a, d` is a cross ratio of the base point, hence smooth.
  have hs₁ : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ) ∞ (fun y : curveSmoothLocus L ↦ OnePoint.affineChart
        (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) (q₁.trans .some))) y₀ := by
    simp only [← proj_apply hL.out]
    exact (Moduli.contMDiffAt_affineChart_coe (by rwa [proj_apply])).comp y₀
      (isSubmersion_proj_curveSmoothLocus L).contMDiff.contMDiffAt
  -- The marks of `c, d, a, none` other than `c` have distinct coordinates.
  have hs₂ : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ) ∞ (fun y : curveSmoothLocus L ↦ OnePoint.affineChart
        (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q₂)) y₀ := by
    have hinj : Function.Injective fun i : Fin 3 ↦ N (q₂ i.succ) :=
      Fin.injective_three_iff.2 ⟨hmp, hmn, hpn⟩
    refine contMDiffAt_affineChart_apply_curveSmoothLocus ht hfin₂ 0 fun i j hi hj hij ↦ ?_
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact hinj.ne fun e ↦ hij (congrArg Fin.succ e)
  -- Near `y₀`, the value at `q` is the product of the two.
  exact contMDiffAt_affineChart_apply_curveSmoothLocus_of_coe_eq_mul hq₁
    (Function.Embedding.coeFn_mk _ _) hqv hfin₁ hfin₂ hs₁ hs₂

/-- **A cross ratio with the new mark and three marks of one coordinate is smooth.** Let `y₀` be a
point of the smooth locus in the source of `fibreCoordChart` for a triple `t`, and `q` a quadruple
of `Option L` that contains the new mark `none` and at which `y₀` is finite. If the three marks of
`q` other than `none` have one and the same normalized coordinate at `y₀` with respect to
`some (t 0)`, `some (t 1)`, `some (t 2)`, then the value at `q`, read in `ℂ`, is smooth at `y₀`.
A permutation of the Klein four-group moves `none` to the last place without changing the value
(`exists_perm_apply_three_eq_and_apply_trans_eq`), and the reordered quadruple is the case of
`contMDiffAt_affineChart_apply_curveSmoothLocus_of_coe_eq_of_normalizedCoords_eq`. -/
theorem contMDiffAt_affineChart_apply_curveSmoothLocus_of_normalizedCoords_eq
    {y₀ : curveSmoothLocus L} {t : Fin 3 ↪ L}
    (ht : (y₀ : Moduli (Option L)) ∈ (fibreCoordChart hL.out t).source) {q : Fin 4 ↪ Option L}
    (hq : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q ≠ OnePoint.infty)
    (hnone : none ∈ Set.range q) (heq : ∀ i j, q i ≠ none → q j ≠ none →
      normalizedCoords ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
          (t.trans .some) (q i) =
        normalizedCoords ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
          (t.trans .some) (q j)) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q))
      y₀ := by
  -- A reordering `q'` of `q` with the same values that puts `none` last.
  obtain ⟨k, hk⟩ := hnone
  obtain ⟨σ, hσk, hσ⟩ := exists_perm_apply_three_eq_and_apply_trans_eq (L := Option L) k
  rw [← contMDiffAt_affineChart_apply_trans_curveSmoothLocus_iff hσ]
  set q' := σ.toEmbedding.trans q
  have h3 : q' 3 = none := by simp [q', hσk, hk]
  -- The first three entries of `q'` are labels `c`, `b`, `a`.
  have hne (i : Fin 4) (hi : i ≠ 3) : q' i ≠ none := h3 ▸ q'.injective.ne hi
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hne 0 (by decide))
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hne 1 (by decide))
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hne 2 (by decide))
  have hqv : ⇑q' = ![some c, some b, some a, none] := by
    ext i
    fin_cases i <;> simp [hc, hb, ha, h3]
  refine contMDiffAt_affineChart_apply_curveSmoothLocus_of_coe_eq_of_normalizedCoords_eq ht
    (by rwa [hσ (y₀ : Moduli (Option L)).property]) hqv ?_ ?_
  · rw [← hc, ← ha]
    exact heq (σ 0) (σ 2) (hne 0 (by decide)) (hne 2 (by decide))
  · rw [← hb, ← ha]
    exact heq (σ 1) (σ 2) (hne 1 (by decide)) (hne 2 (by decide))

/-- **A cross ratio whose marks form two pairs is smooth on the smooth locus.** Let `y₀` be a
point of the smooth locus in the source of `fibreCoordChart` for a triple `t`, and `q` a quadruple
of `Option L` at which `y₀` is finite. Suppose that, for a set `s` of two positions, two marks of
`q` have the same normalized coordinate at `y₀` with respect to `some (t 0)`, `some (t 1)`,
`some (t 2)` exactly when both or neither of their positions lie in `s`: the marks at the
positions in `s` share one coordinate, the two others share another one. Then the value at `q`,
read in `ℂ`, is smooth at `y₀`.

The value at `q` is `crossRatioOfPair ℂ` of the two positions in `s`
(`apply_eq_crossRatioOfPair_of_two_pairs`), so that value is finite, and then `q` factors through
a label `d` of `t` (`exists_apply_eq_crossRatioOfPair_factors_of_two_pairs`): near `y₀` the value
at `q` is the product of the values at `q 0, q 1, q 2, d` and at `q 0, d, q 2, q 3`
(`contMDiffAt_affineChart_apply_curveSmoothLocus_of_coe_eq_mul`), which are finite at `y₀` and
have three marks with distinct coordinates, so they are smooth
(`contMDiffAt_affineChart_apply_curveSmoothLocus`). -/
theorem contMDiffAt_affineChart_apply_curveSmoothLocus_of_two_pairs {y₀ : curveSmoothLocus L}
    {t : Fin 3 ↪ L} (ht : (y₀ : Moduli (Option L)) ∈ (fibreCoordChart hL.out t).source)
    {q : Fin 4 ↪ Option L}
    (hq : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q ≠ OnePoint.infty)
    (s : Finset (Fin 4)) (hs : s.card = 2) (hN : ∀ i j,
      normalizedCoords ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
          (t.trans .some) (q i) =
        normalizedCoords ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
          (t.trans .some) (q j) ↔ (i ∈ s ↔ j ∈ s)) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q))
      y₀ := by
  have hw : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) ∈ moduliSet (Option L) :=
    (y₀ : Moduli (Option L)).property
  obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.1 hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  -- The value at `q` is `crossRatioOfPair ℂ k l`, so this is finite, and `q` factors.
  have hfin : OnePoint.crossRatioOfPair ℂ k l ≠ OnePoint.infty := by
    rwa [← apply_eq_crossRatioOfPair_of_two_pairs hw hkl hN]
  obtain ⟨d, q₁, q₂, h₁, h₂, hv₁, hv₂, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ :=
    exists_apply_eq_crossRatioOfPair_factors_of_two_pairs hw hkl hN hfin
  have hq₁ : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q₁ ≠ OnePoint.infty := by
    rwa [hv₁]
  have hq₂ : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q₂ ≠ OnePoint.infty := by
    rwa [hv₂]
  have h : ⇑q = ![q 0, q 1, q 2, q 3] := by
    ext i
    fin_cases i <;> simp
  exact contMDiffAt_affineChart_apply_curveSmoothLocus_of_coe_eq_mul h₁ h₂ h hq₁ hq₂
    (contMDiffAt_affineChart_apply_curveSmoothLocus ht hq₁ a₁ ha₁)
    (contMDiffAt_affineChart_apply_curveSmoothLocus ht hq₂ a₂ ha₂)

/-- **A finite cross ratio with the new mark is smooth on the smooth locus.** Let `y₀` be a point
of the smooth locus and `q` a quadruple of `Option L` that contains the new mark `none` and at
which `y₀` is finite. Then the value at `q`, read in `ℂ`, is smooth at `y₀`.

Take the normalized coordinates at `y₀` with respect to the triple `curveSmoothLocusTriple y₀`.
At most one label shares the coordinate of `none`, so by `Fin.exists_ne_or_eq_or_two_pairs`
either three marks of `q` have pairwise distinct coordinates
(`contMDiffAt_affineChart_apply_curveSmoothLocus`), or the three labels share one coordinate
(`contMDiffAt_affineChart_apply_curveSmoothLocus_of_normalizedCoords_eq`), or the marks form two
pairs of equal coordinates (`contMDiffAt_affineChart_apply_curveSmoothLocus_of_two_pairs`). -/
theorem contMDiffAt_affineChart_apply_curveSmoothLocus_of_none_mem (y₀ : curveSmoothLocus L)
    {q : Fin 4 ↪ Option L}
    (hq : ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q ≠ OnePoint.infty)
    (hnone : none ∈ Set.range q) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : curveSmoothLocus L ↦
        OnePoint.affineChart (((y : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q))
      y₀ := by
  set t := curveSmoothLocusTriple y₀
  have ht := mem_fibreCoordChart_curveSmoothLocusTriple_source y₀
  obtain ⟨k, hk⟩ := hnone
  set N : Option L → OnePoint ℂ := normalizedCoords
    ((y₀ : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) (t.trans .some)
  -- Two distinct labels of `q` do not both share the coordinate of `none`.
  have huniq (i j : Fin 4) (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) (hi' : N (q i) = N (q k)) :
      N (q j) ≠ N (q k) := by
    intro hj'
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hk ▸ q.injective.ne hi)
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hk ▸ q.injective.ne hj)
    rw [ha, hk] at hi'
    rw [hb, hk] at hj'
    have hab : a = b :=
      ((mem_uniqueCoordLocus_iff t).1 ((mem_fibreCoordChart_source_iff hL.out t).1 ht).1) hi' hj'
    exact hij (q.injective (by rw [ha, hb, hab]))
  rcases Fin.exists_ne_or_eq_or_two_pairs (fun i ↦ N (q i)) k huniq with
    ⟨l, hl⟩ | heq | ⟨s, hs, hN⟩
  · exact contMDiffAt_affineChart_apply_curveSmoothLocus ht hq l hl
  · refine contMDiffAt_affineChart_apply_curveSmoothLocus_of_normalizedCoords_eq ht hq ⟨k, hk⟩
      fun i j hi hj ↦ heq i j (fun e ↦ hi (e ▸ hk)) fun e ↦ hj (e ▸ hk)
  · exact contMDiffAt_affineChart_apply_curveSmoothLocus_of_two_pairs ht hq s hs hN

variable (L) in
/-- **The inclusion of the smooth locus into the universal curve is smooth.** The map
`Subtype.val : curveSmoothLocus L → Moduli (Option L)` is smooth, from the product model of the
smooth locus to the model of `Moduli (Option L)`. By `Moduli.contMDiffAt_iff_affineChart` it is
enough that every finite cross ratio of `Moduli (Option L)` is smooth on the smooth locus: one
without the new mark is a cross ratio of the base point (`proj_apply`), smooth through the
projection, and one with the new mark is
`contMDiffAt_affineChart_apply_curveSmoothLocus_of_none_mem`. -/
theorem contMDiff_subtypeVal_curveSmoothLocus :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Option L) - 6))) ∞
      ((↑) : curveSmoothLocus L → Moduli (Option L)) := fun y₀ ↦
  Moduli.contMDiffAt_iff_affineChart.2 ⟨continuous_subtypeVal.continuousAt, fun q hq ↦ by
    by_cases hnone : none ∈ Set.range q
    · exact contMDiffAt_affineChart_apply_curveSmoothLocus_of_none_mem y₀ hq hnone
    · obtain ⟨q', rfl⟩ := q.exists_eq_trans_some_of_ne_none fun k hk ↦ hnone ⟨k, hk⟩
      have h := (Moduli.contMDiffAt_affineChart_coe (q := q') (w := proj hL.out y₀)
        (by rwa [proj_apply])).comp y₀ (isSubmersion_proj_curveSmoothLocus L).contMDiff.contMDiffAt
      simpa only [Function.comp_def, proj_apply] using h⟩

/-! ### The complex structure of the fibres -/

/-- A point `q` of the source of the transition map from the product chart at `x` to the product
chart at `x'`, with its first coordinate carried back to `Moduli L` by the chart at `proj x`, is
in the source of the transition map from the chart at `x` with values in `Moduli L × ℂ` to the
one at `x'`. -/
theorem mem_curveSmoothLocusFibreChart_symm_trans_source {x x' : curveSmoothLocus L}
    {q : ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ}
    (hq : q ∈ ((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x').source) :
    ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm q.1, q.2) ∈
      ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x').source := by
  rw [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage,
    OpenPartialHomeomorph.symm_source, curveSmoothLocusChart_target,
    curveSmoothLocusChart_symm_apply, curveSmoothLocusChart_source] at hq
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    curveSmoothLocusFibreChart_source]
  exact ⟨hq.1.2, hq.2.1⟩

/-- **The transition maps of the product charts.** On the source of the transition map from the
product chart at `x` to the product chart at `x'`, the first coordinate is the change of chart of
`Moduli L`, and the second is the change of fibre coordinate of
`curveSmoothLocusFibreChart_symm_trans_apply` at the base point. -/
theorem curveSmoothLocusChart_symm_trans_apply {x x' : curveSmoothLocus L}
    {q : ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ}
    (hq : q ∈ ((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x').source) :
    ((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x') q =
      (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x')
        ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm q.1),
        OnePoint.affineChart (OnePoint.crossRatio
          (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
            (proj hL.out x)).symm q.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
          (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
            (proj hL.out x)).symm q.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
          (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
            (proj hL.out x)).symm q.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2))
          q.2)) := by
  have h := curveSmoothLocusFibreChart_symm_trans_apply
    (mem_curveSmoothLocusFibreChart_symm_trans_source hq)
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, curveSmoothLocusFibreChart_apply] at h
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, curveSmoothLocusChart_symm_apply,
    curveSmoothLocusChart_apply,
    ← fst_fibreCoordChart hL.out (curveSmoothLocusTriple x') ((curveSmoothLocusFibreChart x).symm
      ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm q.1, q.2) :
        Moduli (Option L)), h]

/-- **The changes of product chart preserve the vertical vectors, complex linearly.** At a point
`z` of the sources of the product charts at `x` and `x'`, the tangent coordinate change sends a
vector `(0, w)` to `(0, c * w)`, for a complex number `c` that does not depend on `w`. Indeed, the
first coordinate of the transition map depends only on the base coordinate, and for a fixed base
coordinate the second is a cross ratio of the fibre coordinate
(`curveSmoothLocusChart_symm_trans_apply`), which is holomorphic
(`OnePoint.differentiableAt_affineChart_crossRatio`). -/
theorem exists_tangentCoordChange_curveSmoothLocus_zero_prod {x x' z : curveSmoothLocus L}
    (hz : z ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) x).source ∩
      (chartAt (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) x').source) :
    ∃ c : ℂ, ∀ w : ℂ, tangentCoordChange
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) x x' z (0, w) =
        (0, c * w) := by
  set T := (curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x'
  set p := curveSmoothLocusChart x z
  set ψ := chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)
  -- The transition map, as a map of the normed space `E × ℂ`, has derivative the tangent
  -- coordinate change at `p`.
  let f : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ →
      EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ := fun q ↦ T q
  have hf : HasFDerivAt f (tangentCoordChange
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) x x' z) p := by
    have := hasFDerivWithinAt_tangentCoordChange
      (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)))
      (by simpa only [extChartAt_source] using hz)
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at this
    convert this using 1 <;>
      simp only [f, T, p, extChartAt_coe, extChartAt_coe_symm, modelWithCorners_prod_coe,
        modelWithCorners_prod_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Prod.map_id, Function.id_comp, Function.comp_id, chartAt_curveSmoothLocus,
        OpenPartialHomeomorph.coe_trans]
  have hpT : p ∈ T.source := by
    simp only [T, p, mfld_simps]
    exact ⟨(curveSmoothLocusChart x).map_source hz.1, by
      rw [(curveSmoothLocusChart x).left_inv hz.1]; exact hz.2⟩
  -- Over the base point of `p`, the transition map is a cross ratio in the fibre coordinate.
  let m : ℂ → ℂ := fun ζ ↦ OnePoint.affineChart (OnePoint.crossRatio
    (normalizedCoords (ψ.symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
    (normalizedCoords (ψ.symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
    (normalizedCoords (ψ.symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2)) ζ)
  have hm : HasDerivAt m (deriv m p.2) p.2 :=
    (OnePoint.differentiableAt_affineChart_crossRatio
      (crossRatio_normalizedCoords_curveSmoothLocusTriple_ne_infty
        (mem_curveSmoothLocusFibreChart_symm_trans_source hpT))).hasDerivAt
  have hcont : Continuous fun ζ : ℂ ↦
      ((p.1, ζ) : ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) :=
    continuous_const.prodMk continuous_id
  have heq : (fun ζ ↦ f (p.1, ζ)) =ᶠ[𝓝 p.2] fun ζ ↦ ((T p).1, m ζ) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (T.open_source.mem_nhds hpT)] with ζ hζ
    simp only [f]
    rw [curveSmoothLocusChart_symm_trans_apply (q := (p.1, ζ)) hζ,
      curveSmoothLocusChart_symm_trans_apply hpT]
  -- Compare the two derivatives of `ζ ↦ f (p.1, ζ)` at `p.2`.
  have h1 := hf.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ)
    (p.1 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) p.2)
  have h2 := ((hasFDerivAt_const ((T p).1 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
    p.2).prodMk (hm.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq heq
  refine ⟨deriv m p.2, fun w ↦ ?_⟩
  simpa [mul_comm] using congrArg (· w) (h1.unique h2)

/-- The differential of the projection on the smooth locus, read in the product chart at `y` and
the chart of `Moduli L` at `proj y`, is the first projection. -/
theorem mfderiv_proj_curveSmoothLocus (y : curveSmoothLocus L) :
    mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y =
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ := by
  refine (ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq
    ((continuous_proj hL.out).comp continuous_subtypeVal).continuousAt _ ?_).mfderiv
  refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
  filter_upwards [extChartAt_target_mem_nhds y] with p hp
  simp only [writtenInExtChartAt, mfld_simps] at hp ⊢
  exact chartAt_proj_curveSmoothLocusChart_symm y hp

/-- **The vertical tangent vectors of the smooth locus.** A tangent vector at `y` is in the
kernel of the differential of the projection exactly when its first component in the product
chart at `y` vanishes. -/
theorem mem_ker_mfderiv_proj_curveSmoothLocus_iff {y : curveSmoothLocus L}
    {v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y} :
    v ∈ (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y).ker ↔
      (v : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).1 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_proj_curveSmoothLocus]
  -- The left side compares with the zero of the tangent space of `Moduli L`, the right side with
  -- the zero of the model space; the two agree by definition.
  exact Iff.rfl

omit hL in
/-- The endomorphism of `E × ℂ` that is zero on `E` and multiplication by `i` on `ℂ`. -/
private noncomputable def fibreMulI :
    (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) →L[ℝ]
      (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) :=
  (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) →L[ℝ] _).prodMap
    (Complex.I • ContinuousLinearMap.id ℝ ℂ)

omit hL in
private theorem fibreMulI_apply (v : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) :
    fibreMulI v = ((0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))), Complex.I * v.2) :=
  (rfl)

/-- **The complex structure of the fibres of the universal curve off the nodes.** At a point `y`
of the smooth locus, the vertical tangent space, the kernel of the differential of the
projection, is the space of the vectors `(0, w)` of the product chart at `y`
(`mem_ker_mfderiv_proj_curveSmoothLocus_iff`), and the structure is multiplication by `i` on `w`
(`curveSmoothLocusVerticalStructure_apply`). Every product chart around `y` gives the same
structure, since the changes of product chart are complex linear on the vertical vectors
(`exists_tangentCoordChange_curveSmoothLocus_zero_prod`). -/
noncomputable def curveSmoothLocusVerticalStructure (y : curveSmoothLocus L) :
    AlmostComplexStructure (mfderiv
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y).ker where
  toLinearMap := (fibreMulI (L := L)).toLinearMap.restrict fun v _ ↦
    mem_ker_mfderiv_proj_curveSmoothLocus_iff.2 (by
      rw [ContinuousLinearMap.coe_coe, fibreMulI_apply])
  square_neg := by
    ext ⟨v, hv⟩
    have h := mem_ker_mfderiv_proj_curveSmoothLocus_iff.1 hv
    simp only [LinearMap.neg_apply, LinearMap.id_apply, NegMemClass.coe_neg]
    refine (fibreMulI_apply _).trans (Prod.ext ?_ ?_)
    -- The negation of the tangent space is that of the model space only by definition.
    · change (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) = -v.1
      rw [h, neg_zero]
    · change Complex.I * (Complex.I * v.2) = -v.2
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- The complex structure of the fibre at a point `y` of the smooth locus sends a vertical
vector, read in the product chart at `y`, to `0` on the base and `i` times its fibre component
on the fibre. -/
theorem curveSmoothLocusVerticalStructure_apply (y : curveSmoothLocus L)
    (v : (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y).ker) :
    ((curveSmoothLocusVerticalStructure y v :
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y) :
        EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) =
      ((0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))), Complex.I *
        ((v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
          𝓘(ℝ, ℂ)) y) : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).2) :=
  fibreMulI_apply (L := L) v.val

/-- **The complex structures of the fibres vary smoothly.** Near each point `y₀` of the smooth
locus, they are the restrictions to the vertical tangent spaces of an endomorphism field of the
tangent bundle that is smooth there: on the source of the product chart at `y₀`, the field that
is zero on the base and multiplication by `i` on the fibre in that chart. In the trivialization
of the endomorphism bundle at `y₀` this field is constant. -/
theorem exists_contMDiffOn_restrict_curveSmoothLocusVerticalStructure (y₀ : curveSmoothLocus L) :
    ∃ U ∈ 𝓝 y₀, ∃ J : ∀ y : curveSmoothLocus L,
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y →L[ℝ]
          TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y,
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) →L[ℝ]
            (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ))) ∞
        (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) →L[ℝ]
            (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ))
          (E := fun y : curveSmoothLocus L ↦
            TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y
              →L[ℝ] TangentSpace
                (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y)
          y (J y)) U ∧
      ∀ y ∈ U, ∀ v : (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
          𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
          (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y).ker,
        J y v = curveSmoothLocusVerticalStructure y v := by
  set I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
  set U := (chartAt (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) y₀).source
  set Φ := trivializationAt ((EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) →L[ℝ]
    (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ))
    (fun y : curveSmoothLocus L ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y₀
  refine ⟨U, (chartAt _ y₀).open_source.mem_nhds (mem_chart_source _ y₀),
    fun y ↦ Φ.symmL ℝ y fibreMulI, ?_, ?_⟩
  · -- In the trivialization at `y₀`, the field is constantly `fibreMulI`.
    exact Φ.contMDiffOn_section_symmL (fun y hy ↦ by
      simpa only [Φ, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
        inter_self] using hy) contMDiffOn_const
  · -- On a vertical vector, the change to the chart at `y₀` and back commutes with `fibreMulI`.
    intro y hy v
    obtain ⟨c, hc⟩ := exists_tangentCoordChange_curveSmoothLocus_zero_prod (x := y) (x' := y₀)
      ⟨mem_chart_source _ y, hy⟩
    have hy' : y ∈ (extChartAt I y).source ∩ (extChartAt I y₀).source ∩
        (extChartAt I y).source := by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source _ y, hy⟩, mem_chart_source _ y⟩
    have hv : (v.val : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) =
        (0, (v.val : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).2) :=
      Prod.ext (mem_ker_mfderiv_proj_curveSmoothLocus_iff.1 v.property) rfl
    have key : tangentCoordChange I y₀ y y (fibreMulI (tangentCoordChange I y y₀ y v.val)) =
        ((0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))),
          Complex.I * (v.val : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).2) := by
      rw [hv, hc, fibreMulI_apply, mul_left_comm, ← hc, tangentCoordChange_comp hy',
        tangentCoordChange_self hy'.2]
    exact (symmL_hom_trivializationAt_tangentSpace_apply I fibreMulI hy v.val).trans
      (key.trans (curveSmoothLocusVerticalStructure_apply y v).symm)

/-! ### The fibre through a point, in the product chart at that point -/

/-- **The fibre through a point, in the product chart at that point.** Let `p` be the image of a
point `y` of the smooth locus in the extended chart at `y`, and `t` a triple of labels such that
`y` lies in the source of `fibreCoordChart` for `t`. For `ζ` near `p.2`, the point with
coordinates `(p.1, ζ)` in that chart lies over `proj y`, and its value at the quadruple
`t.snocNone` is the cross ratio of `ζ` with the normalized coordinates of the marks of `t` on
`proj y` with respect to the marks of the triple of `y` (`coe_snd_fibreCoordChart_eq_crossRatio`),
and this value is finite. So along the fibre the fibre coordinate for `t` is a Möbius map of the
fibre coordinate of the chart. -/
theorem eventually_proj_extChartAt_symm_eq_and_apply_snocNone_eq_crossRatio
    (y : curveSmoothLocus L) {t : Fin 3 ↪ L}
    (ht : (y : Moduli (Option L)) ∈ (fibreCoordChart hL.out t).source) :
    ∀ᶠ ζ in 𝓝 (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        y y).2,
      proj hL.out ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
        𝓘(ℝ, ℂ)) y).symm ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
          𝓘(ℝ, ℂ)) y y).1, ζ)) = proj hL.out y ∧
      (((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        y).symm ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
          𝓘(ℝ, ℂ)) y y).1, ζ) : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
            t.snocNone =
        OnePoint.crossRatio
          (normalizedCoords (proj hL.out y) (curveSmoothLocusTriple y) (t 0))
          (normalizedCoords (proj hL.out y) (curveSmoothLocusTriple y) (t 1))
          (normalizedCoords (proj hL.out y) (curveSmoothLocusTriple y) (t 2)) ζ ∧
      (((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        y).symm ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
          𝓘(ℝ, ℂ)) y y).1, ζ) : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
            t.snocNone ≠ OnePoint.infty := by
  set I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ)
  set e := extChartAt I y
  set p : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ := e y
  set ψ := chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out y)
  have hp1 : p.1 = ψ (proj hL.out y) := by
    rw [show p = e y from rfl, extChartAt_curveSmoothLocus_apply, curveSmoothLocusChart_apply]
  have hpair : Continuous fun ζ : ℂ ↦
      ((p.1, ζ) : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) :=
    continuous_const.prodMk continuous_id
  filter_upwards [hpair.continuousAt.preimage_mem_nhds (extChartAt_target_mem_nhds (I := I) y),
    (continuousAt_extChartAt_symm_slice (J := I) y).preimage_mem_nhds
      ((isOpen_setOf_mem_fibreCoordChart_source hL.out t).mem_nhds
        ((extChartAt_to_inv (I := I) y).symm ▸ ht))]
    with ζ hζ hζt
  have hsrc : e.symm (p.1, ζ) ∈ (curveSmoothLocusChart y).source := by
    have := e.map_target hζ
    rwa [extChartAt_source, chartAt_curveSmoothLocus] at this
  have hc : curveSmoothLocusChart y (e.symm (p.1, ζ)) = (p.1, ζ) := by
    rw [← extChartAt_curveSmoothLocus_apply]
    exact e.right_inv hζ
  rw [curveSmoothLocusChart_source] at hsrc
  rw [curveSmoothLocusChart_apply] at hc
  have hproj : proj hL.out (e.symm (p.1, ζ)) = proj hL.out y :=
    ψ.injOn hsrc.2 (mem_chart_source _ _) ((congrArg Prod.fst hc).trans hp1)
  refine ⟨hproj, ?_, ((mem_fibreCoordChart_source_iff _ t).1 hζt).2⟩
  have := coe_snd_fibreCoordChart_eq_crossRatio hL.out hsrc.1 hζt
  rw [hproj, congrArg Prod.snd hc] at this
  exact (coe_snd_fibreCoordChart hL.out t hζt).symm.trans this

end SymplecticGeometry.StableCurve

end
