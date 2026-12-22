/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.UniversalCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Topology.Maps.Closed
import TauCeti.Topology.Maps.DomRestrict

/-!
# The projection of the universal curve is open off the node locus

The projection `proj h : Moduli (Option L) → Moduli L` that forgets the mark `none` is open on
the complement of the node locus `nodeLocus L`
(`SymplecticGeometry.StableCurve.isOpenMap_proj_restrict_nodeLocusCompl`): a point of a fibre
that is not a node can be followed into all nearby fibres.

Let `w` be a point of `Moduli (Option L)` off the node locus. It is the point of `C.addMark x`
for a stable tree `C` and a point `x` of its glued curve that is not a node
(`TreeCurve.exists_toModuli_addMark_eq`, `TreeCurve.toModuli_addMark_mem_nodeLocus_iff`), so
`x` is the image of a point `z` of a component `v` that is not a flag point. Choose three labels
`t` whose marks project onto `v` at distinct points. The coordinate of `Moduli (Option L)` at
the quadruple `t 0, t 1, t 2, none` is continuous, and on the tree with the new mark at a point
`y` it is the cross ratio of the three projections onto `v` with that of `y`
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

The same coordinate is used by `uniqueCoordLocus t`, the set of points of `Moduli (Option L)`
at which at most one label `i : L` has the normalized coordinate of `none` with respect to
`some (t 0)`, `some (t 1)`, `some (t 2)`. It is open, being cut out by finitely many conditions
on continuous coordinates, and it avoids the node locus. At the point of a stable tree `C` with
the new mark at `x`, the coordinate of a label `i` agrees with that of `none` exactly when the
mark of `i` and `x` project to the same point of a component `v` onto which the marks of `t`
project at distinct points. On a stable tree at most one mark does so exactly when `x` is the
image of a point of `v` that is not a flag point, since two marks lie beyond every branch out of
`v` (`TreeCurve.subsingleton_setOf_pointToward_eq_iff`). So the points of the fibre in the set
are those where `TreeCurve.eq_mk_of_crossRatios_addMark_snoc_eq` applies.

## Main results

* `SymplecticGeometry.StableCurve.image_proj_mem_nhds`: off the node locus, `proj` sends
  neighbourhoods to neighbourhoods.
* `SymplecticGeometry.StableCurve.isOpenMap_proj_restrict_nodeLocusCompl`: the restriction of
  `proj` to the complement of the node locus is an open map.
* `SymplecticGeometry.StableCurve.isOpen_uniqueCoordLocus`,
  `SymplecticGeometry.StableCurve.uniqueCoordLocus_subset_compl_nodeLocus` and
  `SymplecticGeometry.StableCurve.TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff`: the open
  set of points at which the new mark has the coordinate of at most one mark, and its points in
  each fibre.
* `SymplecticGeometry.StableCurve.eq_of_proj_eq_of_apply_snoc_eq`: a point of that set is the
  only point of its fibre with its coordinate.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the description of the space of stable curves by cross ratios.
-/

public section

open Set Filter Topology TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} [DecidableEq L] {C : TreeCurve L}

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
  rw [C.crossRatios_addMark_snoc _ ht, C.crossRatios_addMark_snoc _ ht, pointTowardPoint_mk_self]
    at hy
  exact eq_mk_of_pointTowardPoint_eq hz
    ((OnePoint.crossRatio_bijective (Fin.injective_three_iff.1 ht)).1 hy)

/-- **Which marks the new mark meets, read on a component.** Let the marks of three labels `t`
project onto a component `v` of `C` at pairwise distinct points. In the tree `C.addMark x`, the
normalized coordinates with respect to `some (t 0)`, `some (t 1)`, `some (t 2)` of the label
`some i` and of the new mark `none` agree exactly when the mark of `i` and the point `x` project
onto `v` at the same point. -/
theorem normalizedCoords_crossRatios_addMark_some_eq_none_iff (x : GluedCurve C.data) {v : C.V}
    {t : Fin 3 ↪ L} (ht : Function.Injective fun k ↦ C.pointToward v (t k)) (i : L) :
    normalizedCoords (C.addMark x).crossRatios (t.trans Function.Embedding.some) (some i) =
        normalizedCoords (C.addMark x).crossRatios (t.trans Function.Embedding.some) none ↔
      C.pointToward v i = C.pointTowardPoint v x := by
  obtain ⟨g, hg⟩ := C.exists_pointToward_addMark x
  have ht' : Function.Injective fun k ↦
      (C.addMark x).pointToward (g v) ((t.trans Function.Embedding.some) k) := by
    simpa only [Function.Embedding.trans_apply, Function.Embedding.some_apply, (hg v).2] using ht
  rw [← pointToward_eq_pointToward_iff_normalizedCoords_eq ht', (hg v).1, (hg v).2]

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
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
  obtain ⟨v, hv⟩ := C.exists_injective_pointToward t
  obtain ⟨z, hz⟩ := (OnePoint.crossRatio_bijective (Fin.injective_three_iff.1 hv)).2 c
  refine ⟨(C.addMark (Quotient.mk _ ⟨v, z⟩)).toModuli (hC.addMark _),
    TreeCurve.proj_toModuli_addMark hC _, ?_⟩
  rw [TreeCurve.coe_toModuli, TreeCurve.crossRatios_addMark_snoc _ _ hv,
    TreeCurve.pointTowardPoint_mk_self, hz]

/-- **Off the node locus, `proj` sends neighbourhoods to neighbourhoods.** For a point `w` of
`Moduli (Option L)` that is not in the node locus, the image under `proj h` of every
neighbourhood of `w` is a neighbourhood of `proj h w`. -/
theorem image_proj_mem_nhds (h : 3 ≤ Fintype.card L) {w : Moduli (Option L)}
    (hw : w ∉ nodeLocus L) {U : Set (Moduli (Option L))} (hU : U ∈ 𝓝 w) :
    proj h '' U ∈ 𝓝 (proj h w) := by
  classical
  -- A stable tree `C` for the base point, and the point `x` of its glued curve that gives `w`.
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq (proj h w)
  obtain ⟨x, hx⟩ := TreeCurve.exists_toModuli_addMark_eq hC hCw.symm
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
  refine (continuous_proj h).isClosedMap.image_mem_nhds_of_isClosed
    ((isClosed_singleton (x := (w : _ → OnePoint ℂ) q)).preimage
      (Moduli.continuous_coe_apply q)) (fun w' _ ↦ ?_) ?_ hU
  · obtain ⟨w'', hw'', hc⟩ := exists_proj_eq_apply_snoc_eq h t w' ((w : _ → OnePoint ℂ) q)
    exact ⟨w'', hc, hw''⟩
  · intro w' hq' hw'
    rw [mem_preimage, mem_singleton_iff] at hq'
    obtain ⟨y, hy⟩ := TreeCurve.exists_toModuli_addMark_eq hC (hw'.trans hCw.symm)
    rw [← hx, ← hy, TreeCurve.coe_toModuli, TreeCurve.coe_toModuli] at hq'
    rw [← hy, ← hx, TreeCurve.eq_mk_of_crossRatios_addMark_snoc_eq hz ht hq']

/-- **The projection of the universal curve is open off the node locus.** The restriction of
`proj h : Moduli (Option L) → Moduli L` to the complement of `nodeLocus L` is an open map. -/
theorem isOpenMap_proj_restrict_nodeLocusCompl (h : 3 ≤ Fintype.card L) :
    IsOpenMap ((nodeLocus L)ᶜ.domRestrict (proj h)) :=
  TauCeti.isOpenMap_domRestrict_iff.2 fun _ hw _ ht ↦ image_proj_mem_nhds h hw
    (inter_mem ht (isClosed_nodeLocus.isOpen_compl.mem_nhds hw))

/-! ### The locus where the new mark has the coordinate of at most one mark -/

variable (t : Fin 3 ↪ L)

/-- **The locus where the new mark has the coordinate of at most one mark.** For three distinct
labels `t`, the set of points `w` of `Moduli (Option L)` at which at most one label `i : L` has
the normalized coordinate of `some i` with respect to `some (t 0)`, `some (t 1)`, `some (t 2)`
equal to that of `none`. The coordinate of `none` is the value of `w` at the quadruple
`some (t 0), some (t 1), some (t 2), none`, and those of `some (t 0)`, `some (t 1)`,
`some (t 2)` are `0`, `1`, `∞`. At the point of a stable tree with a new mark, these are the
points where the new mark lies, on a component onto which the marks of `t` project at distinct
points, at a point that is not a flag point
(`TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff`). -/
def uniqueCoordLocus : Set (Moduli (Option L)) :=
  {w | {i : L | normalizedCoords (w : (Fin 4 ↪ Option L) → OnePoint ℂ)
      (t.trans Function.Embedding.some) (some i) =
    normalizedCoords (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (t.trans Function.Embedding.some)
      none}.Subsingleton}

theorem uniqueCoordLocus_def : uniqueCoordLocus t =
    {w : Moduli (Option L) | {i : L | normalizedCoords (w : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (t.trans Function.Embedding.some) (some i) =
      normalizedCoords (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (t.trans Function.Embedding.some)
        none}.Subsingleton} :=
  (rfl)

/-- A point lies in `uniqueCoordLocus t` exactly when at most one label has the normalized
coordinate of `none`. -/
theorem mem_uniqueCoordLocus_iff {w : Moduli (Option L)} :
    w ∈ uniqueCoordLocus t ↔ {i : L | normalizedCoords (w : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (t.trans Function.Embedding.some) (some i) =
      normalizedCoords (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (t.trans Function.Embedding.some)
        none}.Subsingleton :=
  .rfl

/-- **The locus where the new mark has the coordinate of at most one mark is open**: its
complement is the finite union, over pairs of distinct labels, of the closed sets where both
have the coordinate of the new mark. -/
theorem isOpen_uniqueCoordLocus : IsOpen (uniqueCoordLocus t) := by
  set N : Moduli (Option L) → Option L → OnePoint ℂ := fun w ↦
    normalizedCoords (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (t.trans Function.Embedding.some)
  have hc (k : Option L) : Continuous fun w ↦ N w k :=
    (continuous_apply k).comp ((continuous_normalizedCoords _).comp continuous_subtypeVal)
  have heq : (uniqueCoordLocus t)ᶜ = ⋃ i : L, ⋃ j : L, ⋃ (_ : i ≠ j),
      {w | N w (some i) = N w none} ∩ {w | N w (some j) = N w none} := by
    ext w
    simp only [mem_compl_iff, mem_uniqueCoordLocus_iff, Set.Subsingleton, mem_ofPred_eq,
      mem_iUnion, mem_inter_iff, exists_prop, N]
    push Not
    exact ⟨fun ⟨i, hi, j, hj, hij⟩ ↦ ⟨i, j, hij, hi, hj⟩,
      fun ⟨i, j, hij, hi, hj⟩ ↦ ⟨i, hi, j, hj, hij⟩⟩
  rw [← isClosed_compl_iff, heq]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_iUnion_of_finite fun _ ↦
      (isClosed_eq (hc _) (hc _)).inter (isClosed_eq (hc _) (hc _))

/-- **The points of a fibre in the locus where the new mark has the coordinate of at most one
mark.** For a stable tree `C` and a point `x` of its glued curve, the point of `C.addMark x`
lies in `uniqueCoordLocus t` exactly when `x` is the image of a point `z` of a component `v` that
is not a flag point, where the marks of `t` project onto `v` at pairwise distinct points. Such a
point is the only point of its fibre with its value at the quadruple
`some (t 0), some (t 1), some (t 2), none` (`TreeCurve.eq_mk_of_crossRatios_addMark_snoc_eq`). -/
theorem TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff [DecidableEq L] {C : TreeCurve L}
    (hC : C.IsStable) (x : GluedCurve C.data) :
    (C.addMark x).toModuli (hC.addMark x) ∈ uniqueCoordLocus t ↔
      ∃ (v : C.V) (z : OnePoint ℂ), (Function.Injective fun k ↦ C.pointToward v (t k)) ∧
        (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data ∧ x = Quotient.mk _ ⟨v, z⟩ := by
  have hset {v : C.V} (hv : Function.Injective fun k ↦ C.pointToward v (t k)) :
      {i : L | normalizedCoords (C.addMark x).crossRatios (t.trans Function.Embedding.some)
          (some i) =
        normalizedCoords (C.addMark x).crossRatios (t.trans Function.Embedding.some) none} =
      {i | C.pointToward v i = C.pointTowardPoint v x} :=
    Set.ext fun i ↦ C.normalizedCoords_crossRatios_addMark_some_eq_none_iff x hv i
  rw [mem_uniqueCoordLocus_iff, TreeCurve.coe_toModuli]
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ := C.exists_injective_pointToward t
    rw [hset hv] at hs
    obtain ⟨z, hz, rfl⟩ := (C.subsingleton_setOf_pointToward_eq_iff hC v x).1 hs
    exact ⟨v, z, hv, hz, rfl⟩
  · rintro ⟨v, z, hv, hz, rfl⟩
    rw [hset hv]
    exact (C.subsingleton_setOf_pointToward_eq_iff hC v _).2 ⟨z, hz, rfl⟩

/-- **The locus where the new mark has the coordinate of at most one mark avoids the node
locus.** -/
theorem uniqueCoordLocus_subset_compl_nodeLocus : uniqueCoordLocus t ⊆ (nodeLocus L)ᶜ := by
  classical
  intro w hw hwn
  have h : 3 ≤ Fintype.card L := by simpa using Fintype.card_le_of_embedding t
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq (proj h w)
  obtain ⟨x, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hC hCw.symm
  obtain ⟨v, z, -, hz, rfl⟩ := (TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff t hC x).1 hw
  rw [TreeCurve.toModuli_addMark_mem_nodeLocus_iff hC, ← mem_preimage, preimage_nodeSet] at hwn
  exact hz hwn

/-- **A point of the locus where the new mark has the coordinate of at most one mark is the only
point of its fibre with its coordinate.** If `w` lies in `uniqueCoordLocus t`, then every point
`w'` of `Moduli (Option L)` with the same image under `proj h` and the same value at the
quadruple `some (t 0), some (t 1), some (t 2), none` is `w`. -/
theorem eq_of_proj_eq_of_apply_snoc_eq (h : 3 ≤ Fintype.card L) {w w' : Moduli (Option L)}
    (hw : w ∈ uniqueCoordLocus t) (hp : proj h w' = proj h w)
    (hq : (w' : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some) =
      (w : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some)) :
    w' = w := by
  classical
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq (proj h w)
  obtain ⟨x, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hC hCw.symm
  obtain ⟨y, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hC (hp.trans hCw.symm)
  obtain ⟨v, z, hv, hz, rfl⟩ := (TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff t hC x).1 hw
  rw [TreeCurve.coe_toModuli, TreeCurve.coe_toModuli] at hq
  simp only [TreeCurve.eq_mk_of_crossRatios_addMark_snoc_eq hz hv hq]

end SymplecticGeometry.StableCurve

end
