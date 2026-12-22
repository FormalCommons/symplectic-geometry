/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.ProjOpen
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Topology.Maps.Closed
import TauCeti.Topology.Maps.DomRestrict

/-!
# The universal curve off the nodes: the fibre coordinate over the base

This file starts the smooth structure of the universal curve `proj h : Moduli (Option L) →
Moduli L` off its node locus. Its charts are of product form: a point of `Moduli (Option L)` is
read through its image in `Moduli L` and one fibre coordinate, the cross ratio of the new mark
`none` with the marks of three labels `t : Fin 3 ↪ L`, that is, the value at the quadruple
`some (t 0), some (t 1), some (t 2), none`. Here we prove the topological half: this pair is a
homeomorphism from an open set of `Moduli (Option L)` onto an open set of `Moduli L × ℂ`.

The open set is `uniqueCoordLocus t` (`ProjOpen.lean`), the points at which at most one label
has the coordinate of the new mark, cut down to the points where the coordinate is finite. On
`uniqueCoordLocus t` a point is the only point of its fibre with its coordinate
(`eq_of_proj_eq_of_apply_snoc_eq`), which gives injectivity. Openness follows the proof of
`image_proj_mem_nhds` for `proj` alone: the map `y ↦ (proj h y, y q)` into
`Moduli L × OnePoint ℂ` is continuous from a compact space to a Hausdorff one, hence closed, it is
onto, since every fibre has a point with any given coordinate (`exists_proj_eq_apply_snoc_eq`),
and its fibre through a point of `uniqueCoordLocus t` is that point, so it sends neighbourhoods
of such a point to neighbourhoods (`IsClosedMap.image_mem_nhds_of_isClosed`).

Every point off the node locus is in the source of the chart for a suitable triple: write it as
a stable tree `C` with the new mark at a point `z` of a component `v` that is not a flag point,
and take three labels whose marks project onto `v` at distinct points, ordered so that the one
sent to `∞` does not project to `z`.

## Main definitions

* `SymplecticGeometry.StableCurve.fibreCoordChart h t`: the open partial homeomorphism
  `y ↦ (proj h y, y q)` of `Moduli (Option L)` with `Moduli L × ℂ`, where `q` is the quadruple
  `some (t 0), some (t 1), some (t 2), none` and the value is read in `ℂ`.

## Main results

* `SymplecticGeometry.StableCurve.fibreCoordChart_source`: its source is the part of
  `uniqueCoordLocus t` where the coordinate is finite.
* `SymplecticGeometry.StableCurve.fibreCoordChart_source_subset_compl_nodeLocus`: the source
  avoids the node locus.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_addMark_mem_fibreCoordChart_source_iff`: the
  points of the source in each fibre, read on a stable tree.
* `SymplecticGeometry.StableCurve.exists_mem_fibreCoordChart_source`: every point off the node
  locus lies in the source of the chart of some triple of labels.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the description of the space of stable curves by cross ratios.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry.StableCurve

open TauCeti NodalGluing

variable {L : Type*} [Fintype L]

/-- **The base point and the fibre coordinate send neighbourhoods to neighbourhoods on the
locus where the new mark has the coordinate of at most one mark.** For `w` in
`uniqueCoordLocus t`, the map `y ↦ (proj h y, y q)`, where `q` is the quadruple
`some (t 0), some (t 1), some (t 2), none`, sends every neighbourhood of `w` to a neighbourhood
of the image of `w`. -/
theorem image_prodMk_proj_apply_snoc_mem_nhds (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L)
    {w : Moduli (Option L)} (hw : w ∈ uniqueCoordLocus t) {U : Set (Moduli (Option L))}
    (hU : U ∈ 𝓝 w) :
    (fun y : Moduli (Option L) ↦ (proj h y, (y : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some)))
        '' U ∈
      𝓝 (proj h w, (w : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some)) :=
  ((continuous_proj h).prodMk (Moduli.continuous_coe_apply _)).isClosedMap
    |>.image_mem_nhds_of_isClosed isClosed_univ
      (fun p _ ↦ let ⟨w', hp, hq⟩ := exists_proj_eq_apply_snoc_eq h t p.1 p.2
        ⟨w', trivial, Prod.ext hp hq⟩)
      (fun _ _ hy ↦ eq_of_proj_eq_of_apply_snoc_eq t h hw (congrArg Prod.fst hy)
        (congrArg Prod.snd hy)) hU

/-- The map `y ↦ (proj h y, y q)` as an open partial homeomorphism with source
`uniqueCoordLocus t`, before the coordinate is read in `ℂ`. -/
private noncomputable def projCoordOpenPartialHomeomorph (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L) :
    OpenPartialHomeomorph (Moduli (Option L)) (Moduli L × OnePoint ℂ) :=
  haveI : Nonempty (Moduli (Option L)) := (ne_empty_iff_nonempty.1 fun he ↦ by
    rw [moduliSet_eq_empty_iff, Fintype.card_option] at he
    omega).to_subtype
  .ofContinuousOpenRestrict
    (InjOn.toPartialEquiv
      (fun y : Moduli (Option L) ↦ (proj h y, (y : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some)))
      (uniqueCoordLocus t)
      fun _ hw _ _ hy ↦ (eq_of_proj_eq_of_apply_snoc_eq t h hw (congrArg Prod.fst hy).symm
        (congrArg Prod.snd hy).symm).symm)
    ((continuous_proj h).prodMk (Moduli.continuous_coe_apply _)).continuousOn
    (TauCeti.isOpenMap_domRestrict_iff.2 fun _ hw _ hU ↦ image_prodMk_proj_apply_snoc_mem_nhds h t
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
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq (proj h w)
  obtain ⟨x, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hC hCw.symm
  have hxn : x ∉ nodeSet C.data := (TreeCurve.toModuli_addMark_mem_nodeLocus_iff hC x).not.1 hw
  obtain ⟨⟨v, z⟩, rfl⟩ := Quotient.exists_rep x
  have hz : (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data := by
    rwa [← preimage_nodeSet]
  obtain ⟨t, ht⟩ := TreeCurve.exists_embedding_injective_pointToward hC v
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

end SymplecticGeometry.StableCurve

end
