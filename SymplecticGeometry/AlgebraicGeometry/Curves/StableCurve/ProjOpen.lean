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

For three labels `t`, write `q` for the quadruple `some (t 0), some (t 1), some (t 2), none`.
The coordinate of `Moduli (Option L)` at `q` is continuous, and on a stable tree `C` with the
new mark at a point `y` of its glued curve it is the cross ratio of the projections of the marks
of `t` onto a component `v` with that of `y` (`TreeCurve.crossRatios_addMark_snocNone`), as long as
the marks of `t` project onto `v` at distinct points.

The set `uniqueCoordLocus t` consists of the points of `Moduli (Option L)` at which at most one
label `i : L` has the normalized coordinate of `none` with respect to `some (t 0)`,
`some (t 1)`, `some (t 2)`. It is open, being cut out by finitely many conditions on continuous
coordinates. At the point of `C.addMark x`, the coordinate of a label `i` agrees with that of
`none` exactly when the mark of `i` and `x` project to the same point of `v`. On a stable tree
at most one mark does so exactly when `x` is the image of a point `z` of `v` that is not a flag
point, since two marks lie beyond every branch out of `v`
(`TreeCurve.subsingleton_setOf_pointToward_eq_iff`). Hence `uniqueCoordLocus t` avoids the node
locus, and every point off the node locus lies in it for a suitable `t`: write the point as a
stable tree with the new mark at a point `z` of a component `v` that is not a flag point, and
take three labels whose marks project onto `v` at distinct points.

On `uniqueCoordLocus t` the map `y ↦ (proj h y, y q)` into `Moduli L × OnePoint ℂ` sends
neighbourhoods to neighbourhoods:

* it is onto, since every fibre of `proj` has a point where the coordinate at `q` takes any given
  value: on a stable tree for the base point, put the new mark at the point with the right
  position on a component where the projections of the marks of `t` are distinct
  (`SymplecticGeometry.StableCurve.exists_proj_eq_apply_snocNone_eq`);
* its fibre through a point `w` of `uniqueCoordLocus t` is `w`: a point of the glued curve of
  `C` that projects onto `v` at `z` is the image of `z`
  (`SymplecticGeometry.StableCurve.TreeCurve.eq_mk_of_pointTowardPoint_eq`);
* it is a closed map, from a compact space to a Hausdorff one, so
  `IsClosedMap.image_mem_nhds_of_isClosed` applies.

Composing with the first projection, which is open, gives the openness of `proj` at every point
off the node locus.

## Main results

* `SymplecticGeometry.StableCurve.isOpen_uniqueCoordLocus`,
  `SymplecticGeometry.StableCurve.uniqueCoordLocus_subset_compl_nodeLocus` and
  `SymplecticGeometry.StableCurve.TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff`: the open
  set of points at which the new mark has the coordinate of at most one mark, and its points in
  each fibre.
* `SymplecticGeometry.StableCurve.exists_mem_uniqueCoordLocus_of_notMem_nodeLocus`: every point
  off the node locus lies in that set for some triple of labels.
* `SymplecticGeometry.StableCurve.eq_of_proj_eq_of_apply_snocNone_eq`: a point of that set is the
  only point of its fibre with its coordinate.
* `SymplecticGeometry.StableCurve.injective_normalizedCoords_proj_of_mem_uniqueCoordLocus`: at a
  point of that set for two triples, the marks of the second lie apart on the component where
  those of the first do.
* `SymplecticGeometry.StableCurve.image_prodMk_proj_apply_snocNone_mem_nhds`: on that set, the base
  point together with the coordinate sends neighbourhoods to neighbourhoods.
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

/-- **The position of the new mark on a component determines it, away from the flag points.**
Let the marks of three labels `t` project onto a component `v` of `C` at pairwise distinct
points, and let `z` be a point of `v` that is not a flag point. If the trees with the new mark
at `y` and at the image of `z` have the same cross ratio at the quadruple
`some (t 0), some (t 1), some (t 2), none`, then `y` is the image of `z`. -/
theorem eq_mk_of_crossRatios_addMark_snocNone_eq {v : C.V} {z : OnePoint ℂ}
    (hz : (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data) {t : Fin 3 ↪ L}
    (ht : Function.Injective fun k ↦ C.pointToward v (t k)) {y : GluedCurve C.data}
    (hy : (C.addMark y).crossRatios t.snocNone =
      (C.addMark (Quotient.mk _ ⟨v, z⟩)).crossRatios t.snocNone) :
    y = Quotient.mk _ ⟨v, z⟩ := by
  rw [C.crossRatios_addMark_snocNone _ ht, C.crossRatios_addMark_snocNone _ ht,
    pointTowardPoint_mk_self] at hy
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
theorem exists_proj_eq_apply_snocNone_eq (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L) (w : Moduli L)
    (c : OnePoint ℂ) :
    ∃ w' : Moduli (Option L), proj h w' = w ∧ (w' : (Fin 4 ↪ Option L) → OnePoint ℂ)
      t.snocNone = c := by
  classical
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
  obtain ⟨v, hv⟩ := C.exists_injective_pointToward t
  obtain ⟨z, hz⟩ := (OnePoint.crossRatio_bijective (Fin.injective_three_iff.1 hv)).2 c
  refine ⟨(C.addMark (Quotient.mk _ ⟨v, z⟩)).toModuli (hC.addMark _),
    TreeCurve.proj_toModuli_addMark hC _, ?_⟩
  rw [TreeCurve.coe_toModuli, TreeCurve.crossRatios_addMark_snocNone _ _ hv,
    TreeCurve.pointTowardPoint_mk_self, hz]

/-! ### The locus where the new mark has the coordinate of at most one mark -/

section UniqueCoordLocus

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
`some (t 0), some (t 1), some (t 2), none`
(`TreeCurve.eq_mk_of_crossRatios_addMark_snocNone_eq`). -/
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
theorem eq_of_proj_eq_of_apply_snocNone_eq (h : 3 ≤ Fintype.card L) {w w' : Moduli (Option L)}
    (hw : w ∈ uniqueCoordLocus t) (hp : proj h w' = proj h w)
    (hq : (w' : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone =
      (w : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone) :
    w' = w := by
  classical
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq (proj h w)
  obtain ⟨x, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hC hCw.symm
  obtain ⟨y, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hC (hp.trans hCw.symm)
  obtain ⟨v, z, hv, hz, rfl⟩ := (TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff t hC x).1 hw
  rw [TreeCurve.coe_toModuli, TreeCurve.coe_toModuli] at hq
  simp only [TreeCurve.eq_mk_of_crossRatios_addMark_snocNone_eq hz hv hq]

/-- **The marks of a second triple are apart on the component of the first.** If `w` lies in
`uniqueCoordLocus t` and in `uniqueCoordLocus t'`, the normalized coordinates of the marks of
`t'` on the base point `proj h w`, with respect to the marks of `t`, are pairwise distinct. This is
the hypothesis of the change of fibre coordinate
(`normalizedCoords_none_eq_crossRatio_normalizedCoords_proj`) at the points of both loci. -/
theorem injective_normalizedCoords_proj_of_mem_uniqueCoordLocus (h : 3 ≤ Fintype.card L)
    {w : Moduli (Option L)} {t t' : Fin 3 ↪ L} (ht : w ∈ uniqueCoordLocus t)
    (ht' : w ∈ uniqueCoordLocus t') :
    Function.Injective fun k ↦ normalizedCoords (proj h w) t (t' k) := by
  classical
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq (proj h w)
  obtain ⟨x, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hC hCw.symm
  obtain ⟨v, z, hv, hz, rfl⟩ := (TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff t hC _).1 ht
  obtain ⟨v', z', hv', -, hx⟩ :=
    (TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff t' hC _).1 ht'
  -- The new mark lies on `v`, away from the flag points, so `v'` is `v`.
  obtain rfl : v = v' := congrArg Sigma.fst (eq_of_mk_eq_of_notMem_flagPointSet hz hx)
  simp only [← hCw, TreeCurve.coe_toModuli,
    TreeCurve.normalizedCoords_crossRatios_eq_crossRatio hv]
  exact (OnePoint.crossRatio_bijective (Fin.injective_three_iff.1 hv)).1.comp hv'

/-- **Every point off the node locus lies in the locus where the new mark has the coordinate of
at most one mark, for some triple of labels.** -/
theorem exists_mem_uniqueCoordLocus_of_notMem_nodeLocus (h : 3 ≤ Fintype.card L)
    {w : Moduli (Option L)} (hw : w ∉ nodeLocus L) : ∃ t : Fin 3 ↪ L, w ∈ uniqueCoordLocus t := by
  classical
  -- A stable tree `C` for the base point, and the point `x` of its glued curve that gives `w`.
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq (proj h w)
  obtain ⟨x, rfl⟩ := TreeCurve.exists_toModuli_addMark_eq hC hCw.symm
  -- `x` is not a node, so it is the image of a point `z` of a component `v` that is not a flag
  -- point.
  have hxn : x ∉ nodeSet C.data := (TreeCurve.toModuli_addMark_mem_nodeLocus_iff hC x).not.1 hw
  obtain ⟨⟨v, z⟩, rfl⟩ := Quotient.exists_rep x
  have hz : (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data := by
    rwa [← preimage_nodeSet]
  -- Three labels whose marks project onto `v` at distinct points.
  obtain ⟨t, ht⟩ := TreeCurve.exists_embedding_injective_pointToward hC v
  exact ⟨t, (TreeCurve.toModuli_addMark_mem_uniqueCoordLocus_iff t hC _).2 ⟨v, z, ht, hz, rfl⟩⟩

/-- **The base point and the fibre coordinate send neighbourhoods to neighbourhoods on the
locus where the new mark has the coordinate of at most one mark.** For `w` in
`uniqueCoordLocus t`, the map `y ↦ (proj h y, y q)`, where `q` is the quadruple
`some (t 0), some (t 1), some (t 2), none`, sends every neighbourhood of `w` to a neighbourhood
of the image of `w`. -/
theorem image_prodMk_proj_apply_snocNone_mem_nhds (h : 3 ≤ Fintype.card L)
    {w : Moduli (Option L)} (hw : w ∈ uniqueCoordLocus t) {U : Set (Moduli (Option L))}
    (hU : U ∈ 𝓝 w) :
    (fun y : Moduli (Option L) ↦ (proj h y, (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone))
        '' U ∈
      𝓝 (proj h w, (w : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone) :=
  ((continuous_proj h).prodMk (Moduli.continuous_coe_apply _)).isClosedMap
    |>.image_mem_nhds_of_isClosed isClosed_univ
      (fun p _ ↦ let ⟨w', hp, hq⟩ := exists_proj_eq_apply_snocNone_eq h t p.1 p.2
        ⟨w', trivial, Prod.ext hp hq⟩)
      (fun _ _ hy ↦ eq_of_proj_eq_of_apply_snocNone_eq t h hw (congrArg Prod.fst hy)
        (congrArg Prod.snd hy)) hU

end UniqueCoordLocus

/-! ### Openness of the projection off the node locus -/

/-- **Off the node locus, `proj` sends neighbourhoods to neighbourhoods.** For a point `w` of
`Moduli (Option L)` that is not in the node locus, the image under `proj h` of every
neighbourhood of `w` is a neighbourhood of `proj h w`. -/
theorem image_proj_mem_nhds (h : 3 ≤ Fintype.card L) {w : Moduli (Option L)}
    (hw : w ∉ nodeLocus L) {U : Set (Moduli (Option L))} (hU : U ∈ 𝓝 w) :
    proj h '' U ∈ 𝓝 (proj h w) := by
  obtain ⟨t, ht⟩ := exists_mem_uniqueCoordLocus_of_notMem_nodeLocus h hw
  have := isOpenMap_fst.image_mem_nhds (image_prodMk_proj_apply_snocNone_mem_nhds t h ht hU)
  rwa [image_image] at this

/-- **The projection of the universal curve is open off the node locus.** The restriction of
`proj h : Moduli (Option L) → Moduli L` to the complement of `nodeLocus L` is an open map. -/
theorem isOpenMap_proj_restrict_nodeLocusCompl (h : 3 ≤ Fintype.card L) :
    IsOpenMap ((nodeLocus L)ᶜ.domRestrict (proj h)) :=
  TauCeti.isOpenMap_domRestrict_iff.2 fun _ hw _ ht ↦ image_proj_mem_nhds h hw
    (inter_mem ht (isClosed_nodeLocus.isOpen_compl.mem_nhds hw))

end SymplecticGeometry.StableCurve

end
