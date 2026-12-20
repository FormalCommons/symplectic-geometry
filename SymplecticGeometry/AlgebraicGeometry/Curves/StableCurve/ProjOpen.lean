/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.UniversalCurve
public import SymplecticGeometry.Logic.Embedding.Option
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Topology.Maps.Closed

/-!
# The projection of the universal curve is open off the node locus

The projection `proj h : Moduli (Option L) → Moduli L` that forgets the mark `none` is open on
the complement of the node locus `nodeLocus L`
(`SymplecticGeometry.StableCurve.isOpenMap_proj_restrict_nodeLocusCompl`): a point of a fibre
that is not a node can be followed into all nearby fibres.

Let `w` be a point of `Moduli (Option L)` off the node locus. It is the point of `C.addMark x`
for a stable tree `C` and a point `x` of its glued curve that is not a node
(`TreeCurve.toFiber_surjective`, `TreeCurve.toModuli_addMark_mem_nodeLocus_iff`), so `x` is the
image of a point `z` of a component `v` that is not a flag point. Choose three labels `t` whose
marks project onto `v` at distinct points. The coordinate of `Moduli (Option L)` at the quadruple
`t 0, t 1, t 2, none` is continuous, and on the tree with the new mark at a point `y` it is the
cross ratio of the three projections onto `v` with that of `y`
(`TreeCurve.crossRatios_addMark_snoc`). So:

* every fibre of `proj` has a point where this coordinate takes its value at `w`: on a stable
  tree for the base point, put the new mark at the point with the right position on a component
  where the projections of the marks of `t` are distinct
  (`SymplecticGeometry.StableCurve.exists_proj_eq_apply_snoc_eq`);
* in the fibre through `w`, the only such point is `w`: a point of the glued curve of `C` that
  projects onto `v` at `z` is the image of `z`
  (`SymplecticGeometry.StableCurve.TreeCurve.eq_mk_of_pointTowardPoint_eq`).

Since `proj` is a closed map, from a compact space to a Hausdorff one, it sends each
neighbourhood of `w` to a neighbourhood of `proj h w`: apply
`IsClosedMap.image_mem_nhds_of_isClosed` to the closed set where the coordinate takes its value
at `w`.

## Main results

* `SymplecticGeometry.StableCurve.image_proj_mem_nhds`: off the node locus, `proj` sends
  neighbourhoods to neighbourhoods.
* `SymplecticGeometry.StableCurve.isOpenMap_proj_restrict_nodeLocusCompl`: the restriction of
  `proj` to the complement of the node locus is an open map.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the description of the space of stable curves by cross ratios.
-/

public section

open Set Filter Topology TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} [DecidableEq L] {C : TreeCurve L}

/-- **The cross ratio of three marks with the new mark.** If the marks of three labels `t`
project onto a component `v` of `C` at pairwise distinct points, the cross ratio of the quadruple
`some (t 0), some (t 1), some (t 2), none` in `C.addMark x` is the cross ratio of these three
projections with the projection of `x` onto `v`. -/
theorem crossRatios_addMark_snoc (x : GluedCurve C.data) {v : C.V} {t : Fin 3 ↪ L}
    (ht : Function.Injective fun k ↦ C.pointToward v (t k)) :
    (C.addMark x).crossRatios
        (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some) =
      OnePoint.crossRatio (C.pointToward v (t 0)) (C.pointToward v (t 1)) (C.pointToward v (t 2))
        (C.pointTowardPoint v x) := by
  have hq : ⇑(Fin.Embedding.snoc (t.trans Function.Embedding.some)
      t.none_notMem_range_trans_some) = ![some (t 0), some (t 1), some (t 2), none] := by
    ext m : 1
    fin_cases m
    exacts [Fin.Embedding.snoc_castSucc (i := 0), Fin.Embedding.snoc_castSucc (i := 1),
      Fin.Embedding.snoc_castSucc (i := 2), Fin.Embedding.snoc_last]
  have h01 : C.pointToward v (t 0) ≠ C.pointToward v (t 1) := ht.ne (by decide)
  have h02 : C.pointToward v (t 0) ≠ C.pointToward v (t 2) := ht.ne (by decide)
  have h12 : C.pointToward v (t 1) ≠ C.pointToward v (t 2) := ht.ne (by decide)
  have hinj : InjOn (fun m ↦ (Fin.Embedding.snoc (t.trans Function.Embedding.some)
      t.none_notMem_range_trans_some m).elim (C.pointTowardPoint v x) (C.pointToward v))
      {3}ᶜ := by
    intro m hm n hn hmn
    simp only [mem_compl_iff, mem_singleton_iff] at hm hn
    simp only [hq] at hmn
    clear hq
    fin_cases m <;> fin_cases n <;> simp_all [eq_comm]
  rw [C.crossRatios_addMark x hinj, OnePoint.crossRatioExtend_of_pairwise_ne] <;>
    simp [hq, h01, h02, h12]

/-- **The position of the new mark on a component determines it, away from the flag points.**
Let the marks of three labels `t` project onto a component `v` of `C` at pairwise distinct
points, and let `z` be a point of `v` that is not a flag point. If the trees with the new mark
at `y` and at the image of `z` have the same cross ratio at the quadruple
`some (t 0), some (t 1), some (t 2), none`, then `y` is the image of `z`. -/
theorem eq_mk_of_crossRatios_addMark_snoc_eq {v : C.V} {z : OnePoint ℂ}
    (hz : (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data) {t : Fin 3 ↪ L}
    (ht : Function.Injective fun k ↦ C.pointToward v (t k)) {y : GluedCurve C.data}
    (hy : (C.addMark y).crossRatios
        (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some) =
      (C.addMark (Quotient.mk _ ⟨v, z⟩)).crossRatios
        (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some)) :
    y = Quotient.mk _ ⟨v, z⟩ := by
  rw [crossRatios_addMark_snoc _ ht, crossRatios_addMark_snoc _ ht, pointTowardPoint_mk_self]
    at hy
  exact eq_mk_of_pointTowardPoint_eq hz
    ((OnePoint.crossRatio_bijective
      ⟨ht.ne (by decide), ht.ne (by decide), ht.ne (by decide)⟩).1 hy)

end TreeCurve

variable {L : Type*} [Fintype L]

/-- **Every fibre of `proj` has a point with a given coordinate.** For three distinct labels `t`
and a value `c`, every point of `Moduli L` is the image under `proj` of a point of
`Moduli (Option L)` whose coordinate at the quadruple `some (t 0), some (t 1), some (t 2), none`
is `c`. -/
theorem exists_proj_eq_apply_snoc_eq (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L) (w : Moduli L)
    (c : OnePoint ℂ) :
    ∃ w' : Moduli (Option L), proj h w' = w ∧ (w' : (Fin 4 ↪ Option L) → OnePoint ℂ)
      (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some) =
        c := by
  classical
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_crossRatios_eq w.property
  obtain ⟨v, hv⟩ := C.exists_injective_pointToward t
  have h01 : C.pointToward v (t 0) ≠ C.pointToward v (t 1) := hv.ne (by decide)
  have h02 : C.pointToward v (t 0) ≠ C.pointToward v (t 2) := hv.ne (by decide)
  have h12 : C.pointToward v (t 1) ≠ C.pointToward v (t 2) := hv.ne (by decide)
  obtain ⟨z, hz⟩ := (OnePoint.crossRatio_bijective ⟨h01, h02, h12⟩).2 c
  refine ⟨(C.addMark (Quotient.mk _ ⟨v, z⟩)).toModuli (hC.addMark _),
    (TreeCurve.proj_toModuli_addMark hC _).trans (Subtype.ext ((C.coe_toModuli hC).trans hCw)), ?_⟩
  rw [TreeCurve.coe_toModuli, TreeCurve.crossRatios_addMark_snoc _ hv,
    TreeCurve.pointTowardPoint_mk_self, hz]

/-- **Off the node locus, `proj` sends neighbourhoods to neighbourhoods.** For a point `w` of
`Moduli (Option L)` that is not in the node locus, the image under `proj h` of every
neighbourhood of `w` is a neighbourhood of `proj h w`. -/
theorem image_proj_mem_nhds (h : 3 ≤ Fintype.card L) {w : Moduli (Option L)}
    (hw : w ∉ nodeLocus L) {U : Set (Moduli (Option L))} (hU : U ∈ 𝓝 w) :
    proj h '' U ∈ 𝓝 (proj h w) := by
  classical
  -- A stable tree `C` for the base point, and the point `x` of its glued curve that gives `w`.
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_crossRatios_eq (proj h w).property
  have hCw' : C.toModuli hC = proj h w := Subtype.ext ((C.coe_toModuli hC).trans hCw)
  obtain ⟨x, hx⟩ := TreeCurve.toFiber_surjective hC ⟨w, hCw'.symm⟩
  replace hx : (C.addMark x).toModuli (hC.addMark x) = w :=
    (TreeCurve.coe_toFiber hC x).symm.trans (congrArg Subtype.val hx)
  -- `x` is not a node, so it is the image of a point `z` of a component `v` that is not a flag
  -- point.
  have hxn : x ∉ nodeSet C.data := by
    rw [← TreeCurve.toModuli_addMark_mem_nodeLocus_iff hC, hx]
    exact hw
  obtain ⟨⟨v, z⟩, rfl⟩ := Quotient.exists_rep x
  have hz : (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data := by
    rwa [← preimage_nodeSet]
  -- Three labels whose marks project onto `v` at distinct points, and the coordinate they give.
  obtain ⟨t, ht⟩ := TreeCurve.exists_embedding_injective_pointToward hC v
  set q := Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some
  have hφ : Continuous fun w' : Moduli (Option L) ↦ (w' : (Fin 4 ↪ Option L) → OnePoint ℂ) q :=
    (continuous_apply q).comp continuous_subtypeVal
  refine (continuous_proj h).isClosedMap.image_mem_nhds_of_isClosed
    ((isClosed_singleton (x := (w : _ → OnePoint ℂ) q)).preimage hφ) (fun w' _ ↦ ?_) ?_ hU
  · obtain ⟨w'', hw'', hc⟩ := exists_proj_eq_apply_snoc_eq h t w' ((w : _ → OnePoint ℂ) q)
    exact ⟨w'', hc, hw''⟩
  · intro w' hq' hw'
    rw [mem_preimage, mem_singleton_iff] at hq'
    obtain ⟨y, hy⟩ := TreeCurve.toFiber_surjective hC ⟨w', hw'.trans hCw'.symm⟩
    replace hy : (C.addMark y).toModuli (hC.addMark y) = w' :=
      (TreeCurve.coe_toFiber hC y).symm.trans (congrArg Subtype.val hy)
    rw [← hx, ← hy, TreeCurve.coe_toModuli, TreeCurve.coe_toModuli] at hq'
    rw [← hy, ← hx, TreeCurve.eq_mk_of_crossRatios_addMark_snoc_eq hz ht hq']

/-- **The projection of the universal curve is open off the node locus.** The restriction of
`proj h : Moduli (Option L) → Moduli L` to the complement of `nodeLocus L` is an open map. -/
theorem isOpenMap_proj_restrict_nodeLocusCompl (h : 3 ≤ Fintype.card L) :
    IsOpenMap ((nodeLocus L)ᶜ.domRestrict (proj h)) := by
  refine isOpenMap_iff_nhds_le.2 fun w ↦ ?_
  rw [domRestrict_eq, ← map_map, map_nhds_subtypeVal_eq_nhds w.property
    (isClosed_nodeLocus.isOpen_compl.mem_nhds w.property)]
  exact le_map fun U hU ↦ image_proj_mem_nhds h w.property hU

end SymplecticGeometry.StableCurve

end
