/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NormalizedCoords
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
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
coordinates; for the same reason a map whose base point and coordinate at `q` are continuous
stays in it near a point where it lies in it
(`eventually_mem_uniqueCoordLocus_of_continuousWithinAt`). At the point of `C.addMark x`, the
coordinate of a label `i` agrees with that of `none` exactly when the mark of `i` and `x` project
to the same point of `v`. On a stable tree
at most one mark does so exactly when `x` is the image of a point `z` of `v` that is not a flag
point, since two marks lie beyond every branch out of `v`
(`TreeCurve.subsingleton_setOf_pointToward_eq_iff`). Hence `uniqueCoordLocus t` avoids the node
locus, and every point off the node locus lies in it for a suitable `t`: write the point as a
stable tree with the new mark at a point `z` of a component `v` that is not a flag point, and
take three labels whose marks project onto `v` at distinct points.

Near a point where two partner coordinates vanish, a criterion in cross ratios alone gives
points of `uniqueCoordLocus t` (`eventually_mem_uniqueCoordLocus`). Let `t = c, b, a` and
`t' = c, d, a`, let `z` be the value at `some c, some b, some a, none` and `w` the value at
`some a, some d, some c, none`, and suppose both vanish at `x`. A label whose coordinate with
respect to `t` is not `0` at `x` keeps, by continuity, a coordinate other than `z`. A label
whose coordinate `s` with respect to `t'` is finite has, with respect to `t`, the coordinate
`z w s` (`apply_eq_coe_mul`, `apply_eq_coe_mul_of_swap_pairs`), which is not `z` near `x`
where `z ≠ 0`, since `w s` is near `0`.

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
* `SymplecticGeometry.StableCurve.eventually_mem_uniqueCoordLocus`: a criterion, in cross
  ratios, for the points near a given one to lie in that set.
* `SymplecticGeometry.StableCurve.eventually_mem_uniqueCoordLocus_of_continuousWithinAt`: a map
  into `Moduli (Option L)` stays in that set near a point where it lies in it, if its base point
  and its coordinate at `q` are continuous there.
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
    Moduli.continuous_normalizedCoords_apply _ k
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

/-- **Staying in the locus where the new mark has the coordinate of at most one mark.** Let `f`
map a space to `Moduli (Option L)`, with `f x ∈ uniqueCoordLocus t`. If the base point
`proj h (f y)` and the value of `f y` at the quadruple `some (t 0), some (t 1), some (t 2), none`
are continuous in `y` within `s` at `x`, then `f y ∈ uniqueCoordLocus t` for `y` near `x` in
`s`: the normalized coordinates of the marks `some i` are those of `proj h (f y)`
(`normalizedCoords_proj`), so a label whose coordinate differs from that of `none` at `x` keeps
a different one nearby. -/
theorem eventually_mem_uniqueCoordLocus_of_continuousWithinAt (h : 3 ≤ Fintype.card L)
    {X : Type*} [TopologicalSpace X] {f : X → Moduli (Option L)} {s : Set X} {x : X}
    (hx : f x ∈ uniqueCoordLocus t) (hp : ContinuousWithinAt (fun y ↦ proj h (f y)) s x)
    (hc : ContinuousWithinAt (fun y ↦ (f y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone) s x) :
    ∀ᶠ y in 𝓝[s] x, f y ∈ uniqueCoordLocus t := by
  have hN (i : L) : ContinuousWithinAt
      (fun y ↦ normalizedCoords (proj h (f y) : (Fin 4 ↪ L) → OnePoint ℂ) t i) s x :=
    (((continuous_apply i).comp (continuous_normalizedCoords t)).comp
      continuous_subtypeVal).continuousAt.comp_continuousWithinAt hp
  have hsub : ∀ᶠ y in 𝓝[s] x, ∀ i : L,
      normalizedCoords (proj h (f x) : (Fin 4 ↪ L) → OnePoint ℂ) t i ≠
        (f x : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone →
      normalizedCoords (proj h (f y) : (Fin 4 ↪ L) → OnePoint ℂ) t i ≠
        (f y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone :=
    eventually_all.2 fun i ↦ by
      by_cases hi : normalizedCoords (proj h (f x) : (Fin 4 ↪ L) → OnePoint ℂ) t i =
          (f x : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone
      · exact Eventually.of_forall fun _ h ↦ absurd hi h
      · filter_upwards [((hN i).prodMk hc).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hi)] with y hy
        exact fun _ ↦ hy
  filter_upwards [hsub] with y hy
  rw [mem_uniqueCoordLocus_iff] at hx ⊢
  simp only [← normalizedCoords_proj h, normalizedCoords_trans_some_none] at hx ⊢
  exact hx.anti fun i hi ↦ by_contra fun hne ↦ hy i hne hi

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
  rw [TreeCurve.toModuli_addMark_mem_nodeLocus_iff hC, mk_mem_nodeSet_iff] at hwn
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
  have hz : (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data :=
    mk_mem_nodeSet_iff.not.1 hxn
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

variable {t} in
open Function OnePoint in
/-- **Near a common zero of two partner coordinates, off the zero of the first, the locus where
the new mark has the coordinate of at most one mark.** Let `t = c, b, a` and `t' = c, d, a` be
triples of labels with `d ≠ b`, let `q` be the quadruple `some a, some d, some c, none`, and let
`x` be a point of `Moduli (Option L)` whose values at `t.snocNone = some c, some b, some a, none`
and at `q` both vanish. Suppose that every label `i` has, at `x`, a normalized coordinate other
than `0` with respect to `some c, some b, some a`, or one other than `∞` with respect to
`some c, some d, some a`. Then near `x`, every point at which the value at `t.snocNone` is not
`0` lies in `uniqueCoordLocus t`. -/
theorem eventually_mem_uniqueCoordLocus {x : Moduli (Option L)} {t' : Fin 3 ↪ L} {d : L}
    {q : Fin 4 ↪ Option L} (hd : d ≠ t 1) (ht' : ⇑t' = ![t 0, d, t 2])
    (hq : ⇑q = ![Option.some (t 2), Option.some d, Option.some (t 0), none])
    (hz : (x : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone = (0 : ℂ))
    (hw : (x : (Fin 4 ↪ Option L) → OnePoint ℂ) q = (0 : ℂ))
    (hx : ∀ i : L, normalizedCoords (x : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (t.trans Embedding.some) (Option.some i) ≠ (0 : ℂ) ∨
      normalizedCoords (x : (Fin 4 ↪ Option L) → OnePoint ℂ) (t'.trans Embedding.some)
        (Option.some i) ≠ ∞) :
    ∀ᶠ y : Moduli (Option L) in 𝓝 x, (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone ≠ (0 : ℂ) →
      y ∈ uniqueCoordLocus t := by
  -- A label `i` with a coordinate other than `0` with respect to `t` keeps, near `x`, a
  -- coordinate other than that of `none`, by continuity. For any other label, the coordinate
  -- with respect to `t` is `z w s`, where `z` and `w` are the values at `t.snocNone` and at `q`,
  -- and `s` is the coordinate with respect to `t'` (`apply_eq_coe_mul`); near `x`, `w s` is
  -- near `0`, so `z w s ≠ z`.
  set N : (Fin 3 ↪ L) → Moduli (Option L) → Option L → OnePoint ℂ := fun s y ↦
    normalizedCoords (y : (Fin 4 ↪ Option L) → OnePoint ℂ) (s.trans Embedding.some) with hN
  have hc (s : Fin 3 ↪ L) (k : Option L) : Continuous fun y ↦ N s y k :=
    Moduli.continuous_normalizedCoords_apply _ k
  have hnone (y : Moduli (Option L)) :
      N t y none = (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone := by
    simp only [hN]
    exact normalizedCoords_trans_some_none _ t
  have hself (s : Fin 3 ↪ L) (y : Moduli (Option L)) (k : Fin 3) :
      N s y (Option.some (s k)) = ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞] k :=
    normalizedCoords_apply_self _ (s.trans Embedding.some) k
  replace hx (i : L) : N t x (Option.some i) ≠ (0 : ℂ) ∨ N t' x (Option.some i) ≠ ∞ := hx i
  have hd' : d ∉ Set.range t := by
    have h0 : t' 0 ≠ t' 1 := t'.injective.ne (by decide)
    have h2 : t' 2 ≠ t' 1 := t'.injective.ne (by decide)
    simp only [ht', Matrix.cons_val] at h0 h2
    rintro ⟨k, rfl⟩
    fin_cases k
    exacts [h0 rfl, hd rfl, h2 rfl]
  have hd'' : Option.some d ∉ Set.range (t.trans Embedding.some) := by simpa using hd'
  have hzc := (Moduli.continuous_coe_apply t.snocNone).continuousAt (x := x)
  have hqc := (Moduli.continuous_coe_apply q).continuousAt (x := x)
  have key (i : L) : ∀ᶠ y : Moduli (Option L) in 𝓝 x,
      (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone ≠ (0 : ℂ) →
      N t y (Option.some i) ≠ N t y none := by
    by_cases hA : N t x (Option.some i) = (0 : ℂ)
    swap
    · filter_upwards [((hc t (Option.some i)).continuousAt.ne_iff_eventually_ne
        (hc t none).continuousAt).1 (by rwa [hnone, hz])] with y hy _ using hy
    by_cases hi : i ∈ Set.range t
    · obtain ⟨k, rfl⟩ := hi
      fin_cases k
      · filter_upwards with y hy0
        rw [hnone]
        simpa [hself] using hy0.symm
      · simp [hself] at hA
      · simp [hself] at hA
    have hi'' : Option.some i ∉ Set.range (t.trans Embedding.some) := by simpa using hi
    obtain ⟨s₀, hs₀⟩ := ne_infty_iff_exists.1 ((hx i).resolve_left (not_not.2 hA))
    -- Near `x`, the value at `q` is near `0` and the coordinate of `i` with respect to
    -- `some c, some d, some a` is near `s₀`, so their product is not `1`.
    have hU : ∀ᶠ y : Moduli (Option L) in 𝓝 x, ∀ v s : ℂ,
        (y : (Fin 4 ↪ Option L) → OnePoint ℂ) q = v →
        N t' y (Option.some i) = s → v * s ≠ 1 := by
      have hopen : IsOpen {p : ℂ × ℂ | p.1 * p.2 ≠ 1} :=
        isOpen_ne_fun (continuous_fst.mul continuous_snd) continuous_const
      have hmem : Prod.map ((↑) : ℂ → OnePoint ℂ) (↑) '' {p : ℂ × ℂ | p.1 * p.2 ≠ 1} ∈
          𝓝 ((x : (Fin 4 ↪ Option L) → OnePoint ℂ) q, N t' x (Option.some i)) := by
        rw [hw, ← hs₀]
        exact ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).isOpenMap _ hopen).mem_nhds
          ⟨(0, s₀), by simp, rfl⟩
      filter_upwards [(hqc.prodMk (hc t' (Option.some i)).continuousAt).preimage_mem_nhds hmem]
        with y hy v s hv hs
      obtain ⟨⟨v', s'⟩, hp, he⟩ := hy
      simp only [Prod.map, Prod.mk.injEq, hv, hs, coe_eq_coe] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
    filter_upwards [hU, hzc.eventually_ne (by rw [hz]; exact coe_ne_infty _),
      hqc.eventually_ne (by rw [hw]; exact coe_ne_infty _),
      (hc t' (Option.some i)).continuousAt.eventually_ne (by rw [← hs₀]; exact coe_ne_infty _)]
      with y hU hz' hq' hs' hy0
    obtain ⟨u, hu⟩ := ne_infty_iff_exists.1 hz'
    obtain ⟨v, hv⟩ := ne_infty_iff_exists.1 hq'
    obtain ⟨s, hs⟩ := ne_infty_iff_exists.1 hs'
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hy0 hu.symm
    -- The value at `some c, some b, some a, some d` is `u * v`.
    have hT : (y : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (Fin.Embedding.snoc (t.trans Embedding.some) hd'') = (u * v : ℂ) := by
      refine apply_eq_coe_mul_of_swap_pairs y.property (c := Option.some (t 0))
        (b := Option.some (t 1)) (a := Option.some (t 2)) (d := none) (e := Option.some d)
        ?_ hq ?_ hu.symm hv.symm
      · ext k
        fin_cases k <;> simp
      · rw [Fin.Embedding.coe_snoc_three]
        simp
    have hNi : N t y (Option.some i) = (u * v * s : ℂ) := by
      by_cases hid : i = d
      · subst hid
        have h1 : N t' y (Option.some (t' 1)) = (1 : ℂ) := hself t' y 1
        rw [show t' 1 = i by simp [ht']] at h1
        rw [h1, coe_eq_coe] at hs
        simp only [hs, mul_one, hN]
        rw [normalizedCoords_of_notMem _ hd'', hT]
      have hi' : Option.some i ∉ Set.range (t'.trans Embedding.some) := by
        simp only [Set.mem_range, Embedding.trans_apply, Embedding.some_apply, Option.some.injEq,
          not_exists]
        intro k hk
        fin_cases k
        exacts [hi ⟨0, by simpa [ht'] using hk⟩, hid (by simpa [ht'] using hk.symm),
          hi ⟨2, by simpa [ht'] using hk⟩]
      simp only [hN]
      rw [normalizedCoords_of_notMem _ hi'']
      refine apply_eq_coe_mul y.property (c := Option.some (t 0)) (b := Option.some (t 1))
        (a := Option.some (t 2)) (d := Option.some d) (e := Option.some i)
        (q₂ := Fin.Embedding.snoc (t'.trans Embedding.some) hi') ?_ ?_ ?_ hT ?_
      · rw [Fin.Embedding.coe_snoc_three]
        simp
      · rw [Fin.Embedding.coe_snoc_three]
        simp [ht']
      · rw [Fin.Embedding.coe_snoc_three]
        simp
      · rw [hs]
        exact (normalizedCoords_of_notMem _ hi').symm
    rw [hNi, hnone, ← hu, Ne, coe_eq_coe, mul_assoc, mul_eq_left₀ hu0]
    exact hU v s hv.symm hs.symm
  filter_upwards [eventually_all.2 key] with y hy hy0
  rw [mem_uniqueCoordLocus_iff]
  intro i hi _ _
  exact (hy i hy0 hi).elim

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
