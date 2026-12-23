/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.ProjOpen
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Moduli
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.FibreCoordinate
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.FibreCoordinate
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Data.Fin.Tuple.Injective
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
(`eq_of_proj_eq_of_apply_snoc_eq`), which gives injectivity, and there the map
`y ↦ (proj h y, y q)` into `Moduli L × OnePoint ℂ` sends neighbourhoods to neighbourhoods
(`image_prodMk_proj_apply_snoc_mem_nhds`), which gives openness.

Every point off the node locus is in the source of the chart for a suitable triple. It lies in
`uniqueCoordLocus t` for some `t` (`exists_mem_uniqueCoordLocus_of_notMem_nodeLocus`), so it is
a stable tree `C` with the new mark at a point `z` of a component `v` that is not a flag point,
where the marks of `t` project onto `v` at distinct points; reorder `t` so that the label sent to
`∞` does not project to `z`.

The smooth half follows. On the overlap of the sources for two triples `t` and `t'`, the marks
of `t'` are apart on the component of the new mark, where those of `t` are
(`injective_normalizedCoords_proj_of_mem_uniqueCoordLocus`), so the fibre coordinate for `t'` is
a cross ratio of the fibre coordinate for `t` whose coefficients are normalized coordinates of the
base point (`coe_snd_fibreCoordChart_eq_crossRatio`). The smooth locus `curveSmoothLocus L`,
the subtype of the complement of `nodeLocus L`, is then charted by the product charts
`curveSmoothLocusChart x`: `fibreCoordChart` for a triple chosen at `x`, followed by the chart
of `Moduli L` at `proj h x` on the first factor. Its transition maps are those of `Moduli L` on
the first factor and, on the second, the change of fibre coordinate, which is smooth
(`Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords`), so `curveSmoothLocus L` is a
smooth manifold. As in `Smooth/Moduli.lean`, the instances on the base are scoped, and the
structure on `curveSmoothLocus L` is given directly rather than through charts of
`Moduli (Option L)`. The hypothesis `3 ≤ Fintype.card L` is a `Fact` instance: for two labels
the smooth locus is a single point, which has no chart of this model.

## Main definitions

* `SymplecticGeometry.StableCurve.fibreCoordChart h t`: the open partial homeomorphism
  `y ↦ (proj h y, y q)` of `Moduli (Option L)` with `Moduli L × ℂ`, where `q` is the quadruple
  `some (t 0), some (t 1), some (t 2), none` and the value is read in `ℂ`.
* `SymplecticGeometry.StableCurve.curveSmoothLocus L`: the points of `Moduli (Option L)` off
  the node locus.
* `SymplecticGeometry.StableCurve.curveSmoothLocusChart x`: the product chart of the smooth
  locus at `x`, and the `ChartedSpace` instance whose chart at `x` it is.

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
* `SymplecticGeometry.StableCurve.curveSmoothLocusChart_apply`,
  `SymplecticGeometry.StableCurve.curveSmoothLocusChart_source`: the product chart at a point.
* `SymplecticGeometry.StableCurve.isManifold_curveSmoothLocus`: the smooth locus is a smooth
  manifold modelled on `EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the description of the space of stable curves by cross ratios.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry.StableCurve

open TauCeti NodalGluing

variable {L : Type*} [Fintype L]

/-- The map `y ↦ (proj h y, y q)` as an open partial homeomorphism with source
`uniqueCoordLocus t`, before the coordinate is read in `ℂ`. -/
private noncomputable def projCoordOpenPartialHomeomorph (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L) :
    OpenPartialHomeomorph (Moduli (Option L)) (Moduli L × OnePoint ℂ) :=
  haveI : Nonempty (Moduli (Option L)) :=
    Moduli.nonempty_iff.2 (by rw [Fintype.card_option]; omega)
  .ofContinuousOpenRestrict
    (InjOn.toPartialEquiv
      (fun y : Moduli (Option L) ↦ (proj h y, (y : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some)))
      (uniqueCoordLocus t)
      fun _ hw _ _ hy ↦ (eq_of_proj_eq_of_apply_snoc_eq t h hw (congrArg Prod.fst hy).symm
        (congrArg Prod.snd hy).symm).symm)
    ((continuous_proj h).prodMk (Moduli.continuous_coe_apply _)).continuousOn
    (TauCeti.isOpenMap_domRestrict_iff.2 fun _ hw _ hU ↦ image_prodMk_proj_apply_snoc_mem_nhds t h
      hw (inter_mem hU ((isOpen_uniqueCoordLocus t).mem_nhds hw)))
    (isOpen_uniqueCoordLocus t)

private theorem projCoordOpenPartialHomeomorph_apply (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L)
    (y : Moduli (Option L)) :
    projCoordOpenPartialHomeomorph h t y = (proj h y, (y : (Fin 4 ↪ Option L) → OnePoint ℂ)
      (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some)) :=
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
    fibreCoordChart h t y = (proj h y, OnePoint.affineChart ((y : (Fin 4 ↪ Option L) →
      OnePoint ℂ) (Fin.Embedding.snoc (t.trans Function.Embedding.some)
        t.none_notMem_range_trans_some))) := by
  simp [fibreCoordChart, projCoordOpenPartialHomeomorph_apply]

/-- The first component of `fibreCoordChart h t` is the projection `proj h`. -/
@[simp]
theorem fst_fibreCoordChart (y : Moduli (Option L)) : (fibreCoordChart h t y).1 = proj h y := by
  rw [fibreCoordChart_apply]

/-- The source of `fibreCoordChart h t`: the points of `uniqueCoordLocus t` at which the value at
the quadruple `some (t 0), some (t 1), some (t 2), none` is finite. -/
theorem fibreCoordChart_source : (fibreCoordChart h t).source = uniqueCoordLocus t ∩
    {y | (y : (Fin 4 ↪ Option L) → OnePoint ℂ)
      (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some) ≠
        OnePoint.infty} := by
  ext y
  simp [fibreCoordChart, projCoordOpenPartialHomeomorph_source,
    projCoordOpenPartialHomeomorph_apply]

/-- A point lies in the source of `fibreCoordChart h t` exactly when it lies in
`uniqueCoordLocus t` and its value at the quadruple `some (t 0), some (t 1), some (t 2), none` is
finite. -/
theorem mem_fibreCoordChart_source_iff {y : Moduli (Option L)} :
    y ∈ (fibreCoordChart h t).source ↔ y ∈ uniqueCoordLocus t ∧
      (y : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some) ≠
          OnePoint.infty := by
  simp [fibreCoordChart_source]

/-- On its source, the second component of `fibreCoordChart h t` is the value at the quadruple
`some (t 0), some (t 1), some (t 2), none`. -/
theorem coe_snd_fibreCoordChart {y : Moduli (Option L)} (hy : y ∈ (fibreCoordChart h t).source) :
    ((fibreCoordChart h t y).2 : OnePoint ℂ) = (y : (Fin 4 ↪ Option L) → OnePoint ℂ)
      (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some) := by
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
theorem apply_snoc_fibreCoordChart_symm {p : Moduli L × ℂ}
    (hp : p ∈ (fibreCoordChart h t).target) :
    ((fibreCoordChart h t).symm p : (Fin 4 ↪ Option L) → OnePoint ℂ)
      (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some) =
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
      (C.addMark (Quotient.mk _ ⟨v, z⟩)).crossRatios
          (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some) ≠
        OnePoint.infty ↔ C.pointToward v (t 2) ≠ z := by
    rw [C.crossRatios_addMark_snoc _ hv, pointTowardPoint_mk_self, Ne,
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


/-- **The marks of a second triple are apart on the component of the first.** If `w` lies in
`uniqueCoordLocus t` and in `uniqueCoordLocus t'`, the normalized coordinates of the marks of
`t'` on the base point `proj h w`, with respect to the marks of `t`, are pairwise distinct. This is
the hypothesis of the change of fibre coordinate
(`normalizedCoords_none_eq_crossRatio_normalizedCoords_proj`) on the overlap of the sources of
`fibreCoordChart h t` and `fibreCoordChart h t'`. -/
theorem injective_normalizedCoords_proj_of_mem_uniqueCoordLocus {w : Moduli (Option L)}
    {t t' : Fin 3 ↪ L} (ht : w ∈ uniqueCoordLocus t) (ht' : w ∈ uniqueCoordLocus t') :
    Function.Injective fun k ↦ normalizedCoords (proj h w) t (t' k) := by
  classical
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq (proj h w)
  obtain ⟨x, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hC hCw.symm
  obtain ⟨v, z, hv, hz, rfl⟩ := (TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff t hC _).1 ht
  obtain ⟨v', z', hv', -, hx⟩ :=
    (TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff t' hC _).1 ht'
  -- The new mark lies on `v`, away from the flag points, so `v'` is `v`.
  obtain rfl : v' = v := by
    by_contra hne
    have hzv := congrArg (C.pointTowardPoint v) hx
    rw [TreeCurve.pointTowardPoint_mk_self, TreeCurve.pointTowardPoint_mk_of_ne C hne] at hzv
    obtain ⟨e, hs, he⟩ := TreeCurve.exists_crosses_of_ne (C := C) (Ne.symm hne)
    rw [TreeCurve.flagPointToward_eq_flagPoint hs he] at hzv
    refine hz ?_
    rw [flagPointSet_eq_range]
    exact ⟨e, Sigma.ext ((serreGraph_src e).symm.trans hs) (heq_of_eq hzv.symm)⟩
  simp only [← hCw, TreeCurve.coe_toModuli,
    TreeCurve.normalizedCoords_crossRatios_eq_crossRatio hv]
  exact (OnePoint.crossRatio_bijective (Fin.injective_three_iff.1 hv)).1.comp hv'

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
  rw [coe_snd_fibreCoordChart h t' ht', coe_snd_fibreCoordChart h t ht,
    ← normalizedCoords_of_notMem w.val t'.none_notMem_range_trans_some,
    ← normalizedCoords_of_notMem w.val t.none_notMem_range_trans_some]
  exact key

/-! ### The smooth locus of the universal curve and its product charts -/

variable (L) in
/-- **The smooth locus of the universal curve**: the subtype of the points of `Moduli (Option L)`
off the node locus `nodeLocus L`. It is open (`isOpen_compl_nodeLocus`), and, for
`3 ≤ Fintype.card L`, a smooth manifold modelled on
`EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ`, with charts of product form. -/
abbrev curveSmoothLocus : Type _ :=
  ↥(nodeLocus L)ᶜ

variable (L) in
/-- The complement of the node locus is open. -/
theorem isOpen_compl_nodeLocus : IsOpen (nodeLocus L)ᶜ :=
  isClosed_nodeLocus.isOpen_compl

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

/-- The product chart of `curveSmoothLocus L` at `x`: `fibreCoordChart` for the triple of `x`,
restricted to the smooth locus, followed by the chart of `Moduli L` at `proj x` on the first
factor. -/
noncomputable def curveSmoothLocusChart (x : curveSmoothLocus L) :
    OpenPartialHomeomorph (curveSmoothLocus L)
      (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) :=
  ((fibreCoordChart hL.out (curveSmoothLocusTriple x)).subtypeRestr
      (s := ⟨(nodeLocus L)ᶜ, isOpen_compl_nodeLocus L⟩) ⟨x⟩).trans
    ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).prod
      (OpenPartialHomeomorph.refl ℂ))

/-- The product chart at `x` sends `y` to the chart of `Moduli L` at `proj x` applied to
`proj y`, and to the fibre coordinate of `y` for the triple of `x`, the second component of
`fibreCoordChart` (`coe_snd_fibreCoordChart`). -/
theorem curveSmoothLocusChart_apply (x y : curveSmoothLocus L) :
    curveSmoothLocusChart x y = (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (proj hL.out x) (proj hL.out y),
        (fibreCoordChart hL.out (curveSmoothLocusTriple x) y).2) := by
  -- `subtypeRestr` gives a chart on the subtype of an `Opens`, which is `curveSmoothLocus L` only
  -- up to unfolding, so its simp lemmas do not apply here.
  change ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).prod
    (OpenPartialHomeomorph.refl ℂ)) (fibreCoordChart hL.out (curveSmoothLocusTriple x) y) = _
  simp only [OpenPartialHomeomorph.prod_apply, fst_fibreCoordChart,
    OpenPartialHomeomorph.refl_apply,
    id_eq]

/-- The source of the product chart at `x`: the points in the source of `fibreCoordChart` for
the triple of `x` whose projection lies in the source of the chart of `Moduli L` at `proj x`. -/
theorem curveSmoothLocusChart_source (x : curveSmoothLocus L) :
    (curveSmoothLocusChart x).source = {y : curveSmoothLocus L | (y : Moduli (Option L)) ∈
      (fibreCoordChart hL.out (curveSmoothLocusTriple x)).source ∧
      proj hL.out y ∈ (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
        (proj hL.out x)).source} := by
  -- As in `curveSmoothLocusChart_apply`, the source of `subtypeRestr` is unfolded by hand.
  change {y : curveSmoothLocus L | y ∈ univ ∧
      (y : Moduli (Option L)) ∈ (fibreCoordChart hL.out (curveSmoothLocusTriple x)).source} ∩
    {y | fibreCoordChart hL.out (curveSmoothLocusTriple x) y ∈
      ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).prod
        (OpenPartialHomeomorph.refl ℂ)).source} = _
  ext y
  simp [fst_fibreCoordChart]

/-- **The charted space structure of the smooth locus of the universal curve**, over
`ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ`. The chart at `x` is the product
chart `curveSmoothLocusChart x`: the chart of `Moduli L` at `proj x` composed with `proj`, and the
fibre coordinate of `fibreCoordChart` for the triple `curveSmoothLocusTriple x`. Its atlas is the
set of these charts. -/
noncomputable instance : ChartedSpace
    (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) (curveSmoothLocus L) where
  atlas := range curveSmoothLocusChart
  chartAt := curveSmoothLocusChart
  mem_chart_source x := by
    rw [curveSmoothLocusChart_source]
    exact ⟨mem_fibreCoordChart_curveSmoothLocusTriple_source x, mem_chart_source _ _⟩
  chart_mem_atlas x := mem_range_self x

/-- The chart of `curveSmoothLocus L` at `x` is the product chart `curveSmoothLocusChart x`. -/
theorem chartAt_curveSmoothLocus (x : curveSmoothLocus L) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) x =
      curveSmoothLocusChart x :=
  rfl

/-- The atlas of `curveSmoothLocus L` is the set of its product charts. -/
theorem mem_atlas_curveSmoothLocus_iff {e : OpenPartialHomeomorph (curveSmoothLocus L)
    (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ)} :
    e ∈ atlas (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ)
      (curveSmoothLocus L) ↔ ∃ x, curveSmoothLocusChart x = e :=
  Iff.rfl

/-- What a point `p` of the source of the transition map between the product charts at `x` and
`x'` says of its preimage `y` under the chart at `x`. -/
private theorem curveSmoothLocusChart_symm_trans_source_spec (x x' : curveSmoothLocus L)
    {p : ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ}
    (hp : p ∈ ((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x').source) :
    p.1 ∈ (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).target ∧
      (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm p.1 =
        proj hL.out ((curveSmoothLocusChart x).symm p) ∧
      proj hL.out ((curveSmoothLocusChart x).symm p) ∈
        (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x')).source ∧
      ((fibreCoordChart hL.out (curveSmoothLocusTriple x)
        ((curveSmoothLocusChart x).symm p)).2 = p.2) ∧
      ((fibreCoordChart hL.out (curveSmoothLocusTriple x') ((curveSmoothLocusChart x).symm p)).2 :
        OnePoint ℂ) = OnePoint.crossRatio
          (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
            (proj hL.out x)).symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
          (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
            (proj hL.out x)).symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
          (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
            (proj hL.out x)).symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2))
          p.2 := by
  obtain ⟨hpt, hps⟩ := hp
  have hy := (curveSmoothLocusChart x).map_target hpt
  have hyp := (curveSmoothLocusChart x).right_inv hpt
  rw [curveSmoothLocusChart_apply] at hyp
  rw [curveSmoothLocusChart_source] at hy
  rw [mem_preimage, curveSmoothLocusChart_source] at hps
  set y := (curveSmoothLocusChart x).symm p
  obtain ⟨hp1, hp2⟩ := Prod.ext_iff.1 hyp
  have hb : (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm p.1 =
      proj hL.out y := by
    rw [← hp1]
    exact (chartAt _ _).left_inv hy.2
  refine ⟨hp1 ▸ (chartAt _ _).map_source hy.2, hb, hps.2, hp2, ?_⟩
  rw [hb, ← hp2]
  exact coe_snd_fibreCoordChart_eq_crossRatio hL.out hy.1 hps.1

/-- The transition map between the product charts at `x` and `x'`, read on its source: the
transition map of the charts of `Moduli L` on the first factor, and the change of fibre
coordinate on the second. -/
private theorem curveSmoothLocusChart_symm_trans_eqOn (x x' : curveSmoothLocus L) :
    EqOn ((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x')
      (fun p : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ ↦
        (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x')
          ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm p.1),
          OnePoint.affineChart (OnePoint.crossRatio
            (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
              (proj hL.out x)).symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
            (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
              (proj hL.out x)).symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
            (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
              (proj hL.out x)).symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2))
            p.2)))
      ((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x').source := by
  intro p hp
  obtain ⟨-, hb, -, -, h2⟩ := curveSmoothLocusChart_symm_trans_source_spec x x' hp
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, curveSmoothLocusChart_apply]
  rw [← h2, OnePoint.affineChart_coe, hb]

/-- The transition maps between the product charts are smooth. -/
private theorem contDiffOn_curveSmoothLocusChart_symm_trans (x x' : curveSmoothLocus L) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ ↦
        @id (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ)
          (((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x') p))
      ((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x').source := by
  refine ContDiffOn.congr (fun p hp ↦ ?_) fun p hp ↦ curveSmoothLocusChart_symm_trans_eqOn x x' hp
  obtain ⟨h1, hb, hs, -, h2⟩ := curveSmoothLocusChart_symm_trans_source_spec x x' hp
  set c := chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)
  set c' := chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x')
  have hB : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ∞
      (fun q : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ ↦ c.symm q.1) p :=
    (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds h1)).comp p contMDiffAt_fst
  have hc' : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ∞ c' (c.symm p.1) :=
    contMDiffOn_chart.contMDiffAt (c'.open_source.mem_nhds (hb ▸ hs))
  have h3 : (c.symm p.1, p.2) ∈ {q : Moduli L × ℂ | OnePoint.crossRatio
      (normalizedCoords q.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
      (normalizedCoords q.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
      (normalizedCoords q.1 (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2)) q.2 ≠
        OnePoint.infty} := by
    rw [mem_ofPred_eq, ← h2]
    exact OnePoint.coe_ne_infty _
  have hg := (Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords
    (curveSmoothLocusTriple x) (curveSmoothLocusTriple x')).contMDiffAt
      ((Moduli.isOpen_setOf_crossRatio_normalizedCoords_ne_infty _ _).mem_nhds h3)
  have hF := (hc'.comp p hB).prodMk (hg.comp p (hB.prodMk contMDiffAt_snd))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hF
  exact hF.contDiffWithinAt

variable (L) in
/-- **The smooth locus of the universal curve is a smooth manifold**, modelled on
`EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ`: the transition maps of its product
charts are the transition maps of `Moduli L` on the first factor and, on the second, a cross ratio
whose coefficients are smooth functions of the base point
(`Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords`). -/
instance isManifold_curveSmoothLocus :
    IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) ∞
      (curveSmoothLocus L) :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' ↦ by
    obtain ⟨x, rfl⟩ := mem_atlas_curveSmoothLocus_iff.1 he
    obtain ⟨x', rfl⟩ := mem_atlas_curveSmoothLocus_iff.1 he'
    simp only [modelWithCorners_prod_coe, modelWithCorners_prod_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Prod.map_id, Function.id_comp,
      Function.comp_id, range_id, preimage_id, inter_univ]
    exact contDiffOn_curveSmoothLocusChart_symm_trans x x'

end SymplecticGeometry.StableCurve

end
