/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.CrossRatios
public import SymplecticGeometry.Logic.Embedding.Option
import SymplecticGeometry.Data.Fin.Tuple.Injective

/-!
# A new mark at a point of a tree of spheres that is not special

For a tree of spheres `C : TreeCurve L`, a component `v` and a point `z` of its sphere that is
neither a node point nor a mark, `C.markAt v z hz : TreeCurve (Option L)` is the tree of spheres
with the components, nodes and gluing data of `C`, the mark `some l` at the mark `l` of `C`, and
the new mark `none` at `z` on `v`. Its marks are Tau Ceti's marks extended by the library's
`TauCeti.NodalGluing.Marking.optionElim`, and the tree is
`SymplecticGeometry.StableCurve.TreeCurve.withMarking` of these marks. The new mark adds `z` to
the special points of `v` and changes no other special points, so the tree stays stable
(`SymplecticGeometry.StableCurve.TreeCurve.IsStable.markAt`). The projections of the old marks
onto the components do not change, so neither do their cross ratios; the projection of the new
mark onto `v` is `z`, and onto another component `w` it is the flag point on `w` toward `v`.
Moving `z` within `v`, off the special points, therefore changes neither the comparisons between
the projections of the marks nor the components `crossRatioComponent` on which the cross ratios
are computed. If a mark `l` of `C` lies on `v`, the new mark sees the other marks as `l`
does: onto a component other than `v` both project to the flag point toward `v`, and onto `v`
neither projection is that of another mark. So a quadruple that does not contain both the new
mark and `some l` has its cross ratio computed on the component of the quadruple of `C` that
reads `l` for the new mark.

For an end `v` of a node `f`, the tree `C.markAt v z hz` is compared with the tree
`C.bubbleNode f` with a new sphere at `f` (`BubbleNode.lean`). Away from `v` the two trees project
their marks alike, and two marks that meet on a component `w` of `C.markAt v z hz` meet on
`some w` in `C.bubbleNode f`, and on the new sphere if `w = v`. So where `crossRatioComponent`
is the old component `some w` of `C.bubbleNode f`, it is `w` in `C.markAt v z hz`, and where it
is the new sphere, it is `v`. Hence, for a branch from `v` to `v'`, the components of a quadruple
for the new mark on `v` and on `v'` are equal, or they are `v` and `v'`. On a component other
than `v` and `v'`, moving the new mark across the branch does not even change the projections of
the marks, since that component sees `v` and `v'` in the same direction.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.markAt`: a tree of spheres with a new mark at a point
  that is not special.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_markAt`: the special points of the tree
  with the new mark.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.markAt`: a new mark at a point that is not
  special keeps a tree of spheres stable.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_markAt_some`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_markAt_none_self`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_markAt_none_of_ne`: the projections of the
  marks of the tree with the new mark onto its components.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_markAt_eq_iff_congr`: moving the new mark
  within `v`, off the special points, changes no comparison between the projections of the marks.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_markAt_some`: the new mark keeps the cross
  ratios of the old marks.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioComponent_markAt_congr`: moving the new mark
  within `v` does not change `crossRatioComponent`.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioComponent_markAt_eq_getD`: the component of
  a quadruple when the new mark stands in for a mark `l` on `v`.
* `TreeCurve.crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some`,
  `TreeCurve.crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none`:
  the components of a quadruple in the tree with a new mark at an end of a node and in the tree
  with a new sphere at the node correspond.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_markAt_eq_of_ne`: moving the new mark
  across a branch keeps the projections of the marks onto every component other than its ends.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioComponent_markAt_eq_or`: moving the new mark
  across a branch keeps `crossRatioComponent`, except on the ends of the branch.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u

variable {L : Type u} (C : TreeCurve L)

section MarkAt

variable (v : C.V) (z : OnePoint ℂ) (hz : z ∉ C.marking.specialPoints v)

/-- **A new mark at a point that is not special.** The tree of spheres with the components, nodes
and gluing data of `C`, the mark `some l` at the mark `l` of `C`, and the mark `none` at the point
`z` of the component `v`, which is neither a node point nor a mark of `C`. It is reducible so that
its components and nodes are seen to be those of `C`, also by instances. -/
abbrev markAt : TreeCurve (Option L) :=
  C.withMarking (C.marking.optionElim v z hz)

/-- The new mark `none` is at the point `z` of the component `v`. -/
theorem marking_point_markAt_none : (C.markAt v z hz).marking.point none = ⟨v, z⟩ := by
  rw [marking_withMarking, Marking.point_optionElim_none]

/-- The mark `some l` is at the mark `l` of `C`. -/
theorem marking_point_markAt_some (l : L) :
    (C.markAt v z hz).marking.point (some l) = C.marking.point l := by
  rw [marking_withMarking, Marking.point_optionElim_some]

/-- The flag points of the tree with the new mark are those of `C`. -/
theorem specialPoint_inl_markAt (e : C.Flag × Bool) :
    (C.markAt v z hz).marking.specialPoint (.inl e) = C.marking.specialPoint (.inl e) :=
  (Marking.specialPoint_inl _ e).trans (Marking.specialPoint_inl _ e).symm

/-- The special points of a component of the tree with the new mark are those in `C`, with `z`
added when the component is `v`. -/
theorem specialPoints_markAt (w : C.V) :
    (C.markAt v z hz).marking.specialPoints w =
      C.marking.specialPoints w ∪ Sigma.mk (β := fun _ ↦ OnePoint ℂ) w ⁻¹' {⟨v, z⟩} := by
  rw [marking_withMarking, Marking.specialPoints_optionElim]

/-- On the component `v`, the new mark adds `z` to the special points. -/
theorem specialPoints_markAt_self :
    (C.markAt v z hz).marking.specialPoints v = insert z (C.marking.specialPoints v) := by
  rw [marking_withMarking, Marking.specialPoints_optionElim_self]

/-- On a component other than `v`, the new mark does not change the special points. -/
theorem specialPoints_markAt_of_ne {w : C.V} (hw : w ≠ v) :
    (C.markAt v z hz).marking.specialPoints w = C.marking.specialPoints w := by
  rw [marking_withMarking, Marking.specialPoints_optionElim_of_ne _ _ _ _ hw]

variable {C} in
/-- **A new mark at a point that is not special keeps a tree of spheres stable.** -/
theorem IsStable.markAt [Fintype L] (hC : C.IsStable) : (C.markAt v z hz).IsStable := by
  rw [isStable_iff_forall_two_lt_encard] at hC ⊢
  intro w
  by_cases hw : w = v
  · rw [hw, specialPoints_markAt_self, encard_insert_of_notMem hz]
    exact (hC v).trans_le le_self_add
  · rw [specialPoints_markAt_of_ne C v z hz hw]
    exact hC w

/-! ### Projections and cross ratios -/

section PointToward

/-- **The new mark keeps the projections of the old marks.** The projection of the mark `some l`
onto a component of the tree with the new mark is the projection of the mark `l` of `C`. -/
@[simp]
theorem pointToward_markAt_some (w : C.V) (l : L) :
    (C.markAt v z hz).pointToward w (some l) = C.pointToward w l :=
  pointToward_withMarking_of_point_eq C (C.marking_point_markAt_some v z hz l) w

/-- **Three marks seen apart keep being seen apart with the new mark.** If the marks of the
labels `t 0`, `t 1`, `t 2` project onto the component `u` at pairwise distinct points, so do the
first three marks of the quadruple `t.snocNone` in the tree with the new mark. -/
theorem pairwise_ne_pointToward_markAt_snocNone {u : C.V} {t : Fin 3 ↪ L}
    (ht : Function.Injective fun k ↦ C.pointToward u (t k)) :
    (C.markAt v z hz).pointToward u (t.snocNone 0) ≠
        (C.markAt v z hz).pointToward u (t.snocNone 1) ∧
      (C.markAt v z hz).pointToward u (t.snocNone 0) ≠
        (C.markAt v z hz).pointToward u (t.snocNone 2) ∧
      (C.markAt v z hz).pointToward u (t.snocNone 1) ≠
        (C.markAt v z hz).pointToward u (t.snocNone 2) := by
  simpa only [Function.Embedding.snocNone_zero, Function.Embedding.snocNone_one,
    Function.Embedding.snocNone_two, pointToward_markAt_some] using Fin.injective_three_iff.1 ht

/-- The projection of the new mark onto the component `v` that carries it is its position `z`. -/
@[simp]
theorem pointToward_markAt_none_self : (C.markAt v z hz).pointToward v none = z := by
  have h := C.marking_point_markAt_none v z hz
  rw [pointToward_of_fst_eq (by rw [h]), h]

/-- On the component `v` that carries it, the new mark projects to a point that is not the
projection of any old mark: its position `z` is not a special point of `v`. -/
theorem pointToward_markAt_none_ne_some (j : L) :
    (C.markAt v z hz).pointToward v none ≠ (C.markAt v z hz).pointToward v (some j) := by
  rw [pointToward_markAt_none_self, pointToward_markAt_some]
  exact fun h ↦ hz (h ▸ C.pointToward_mem_specialPoints v j)

/-- On the component `v` that carries it, no old mark projects to the projection of the new
mark. -/
theorem pointToward_markAt_some_ne_none (j : L) :
    (C.markAt v z hz).pointToward v (some j) ≠ (C.markAt v z hz).pointToward v none :=
  (C.pointToward_markAt_none_ne_some v z hz j).symm

/-- The projection of the new mark onto a component `w ≠ v` is the flag point on `w` toward
the component `v` that carries it. -/
theorem pointToward_markAt_none_of_ne {w : C.V} (hw : w ≠ v) :
    (C.markAt v z hz).pointToward w none = C.flagPointToward w v := by
  have h := C.marking_point_markAt_none v z hz
  rw [pointToward_of_fst_ne (by rw [h]; exact hw.symm), h, flagPointToward_withMarking]

/-- The projection of the new mark onto any component `w` is the projection onto `w` of the point
`z` of `v` in the glued curve of `C`. -/
theorem pointToward_markAt_none (w : C.V) :
    (C.markAt v z hz).pointToward w none = C.pointTowardPoint w (Quotient.mk _ ⟨v, z⟩) := by
  obtain rfl | hw := eq_or_ne w v
  · rw [pointToward_markAt_none_self, pointTowardPoint_mk_self]
  · rw [pointToward_markAt_none_of_ne C v z hz hw, pointTowardPoint_mk_of_ne C hw.symm]

/-- Two projections of marks of the tree with a new mark on `v` onto a component agree for one
position of the new mark exactly when they agree for another: the new mark projects onto `v`
to its position, which no old mark projects to, and onto every other component to the flag
point toward `v`. -/
theorem pointToward_markAt_eq_iff_congr {z' : OnePoint ℂ} (hz' : z' ∉ C.marking.specialPoints v)
    (w : C.V) (a b : Option L) :
    (C.markAt v z hz).pointToward w a = (C.markAt v z hz).pointToward w b ↔
      (C.markAt v z' hz').pointToward w a = (C.markAt v z' hz').pointToward w b := by
  by_cases hw : w = v
  · subst hw
    rcases a with _ | a <;> rcases b with _ | b
    · exact iff_of_true rfl rfl
    · exact iff_of_false (C.pointToward_markAt_none_ne_some w z hz b)
        (C.pointToward_markAt_none_ne_some w z' hz' b)
    · exact iff_of_false (C.pointToward_markAt_some_ne_none w z hz a)
        (C.pointToward_markAt_some_ne_none w z' hz' a)
    · simp only [pointToward_markAt_some]
  · rcases a with _ | a <;> rcases b with _ | b <;>
      simp only [pointToward_markAt_some, C.pointToward_markAt_none_of_ne v _ hz hw,
        C.pointToward_markAt_none_of_ne v _ hz' hw]

/-- **The new mark keeps the cross ratios of the old marks.** The cross ratio of a quadruple of
old marks `some ∘ q` in the tree with the new mark is the cross ratio of `q` in `C`. -/
@[simp]
theorem crossRatios_markAt_some (q : Fin 4 ↪ L) :
    (C.markAt v z hz).crossRatios (q.trans Function.Embedding.some) = C.crossRatios q :=
  C.crossRatios_eq_of_pointToward_eq (C' := C.markAt v z hz) id fun w k ↦
    pointToward_markAt_some C v z hz w (q k)

/-- **The new mark keeps the component of a quadruple of old marks.** The cross ratio of a
quadruple of old marks `some ∘ q` in the tree with the new mark is computed on the component
`C.crossRatioComponent q`. -/
@[simp]
theorem crossRatioComponent_markAt_some (q : Fin 4 ↪ L) :
    (C.markAt v z hz).crossRatioComponent (q.trans Function.Embedding.some) =
      C.crossRatioComponent q :=
  ((C.markAt v z hz).eq_crossRatioComponent_iff.2 <| by
    simpa only [Function.Embedding.trans_apply, Function.Embedding.some_apply,
      pointToward_markAt_some] using C.pairwise_ne_pointToward_crossRatioComponent q).symm

variable {z} in
/-- The component on which the cross ratio of a quadruple of the tree with a new mark on `v` is
computed does not depend on where on `v` the new mark is. -/
theorem crossRatioComponent_markAt_congr {z' : OnePoint ℂ}
    (hz' : z' ∉ C.marking.specialPoints v) (q : Fin 4 ↪ Option L) :
    (C.markAt v z hz).crossRatioComponent q = (C.markAt v z' hz').crossRatioComponent q := by
  rw [crossRatioComponent_def, crossRatioComponent_def]
  exact C.median_withMarking_congr (C.pointToward_markAt_eq_iff_congr v z hz hz') _

/-- **Away from `v`, the new mark projects like a mark `l` on `v`.** If the mark `l` of `C` lies
on the component `v` that carries the new mark, then onto a component `w ≠ v` every mark `o` of
the tree with the new mark projects like the mark `o.getD l` of `C`: the new mark like `l`, and
an old mark `some j` like `j`. -/
theorem pointToward_markAt_getD_of_ne {l : L} (hl : (C.marking.point l).1 = v) {w : C.V}
    (hw : w ≠ v) (o : Option L) :
    (C.markAt v z hz).pointToward w o = C.pointToward w (o.getD l) := by
  rcases o with _ | j
  · rw [C.pointToward_markAt_none_of_ne v z hz hw, Option.getD_none,
      C.pointToward_of_fst_ne (hl.trans_ne hw.symm), hl]
  · rw [pointToward_markAt_some, Option.getD_some]

/-- **The new mark meets the other marks where a mark `l` on `v` meets them.** Let the mark `l`
of `C` lie on the component `v` that carries the new mark, and let `a`, `b` be marks of the tree
with the new mark that are not the new mark and `some l`. Then onto every component `w`, the marks
`a` and `b` project to the same point exactly when the marks `a.getD l` and `b.getD l` of `C`
do. -/
theorem pointToward_markAt_eq_iff_getD {l : L} (hl : (C.marking.point l).1 = v) (w : C.V)
    {a b : Option L} (hab : a.getD l = b.getD l → a = b) :
    (C.markAt v z hz).pointToward w a = (C.markAt v z hz).pointToward w b ↔
      C.pointToward w (a.getD l) = C.pointToward w (b.getD l) := by
  obtain rfl | hw := eq_or_ne w v
  · obtain rfl | hne := eq_or_ne a b
    · exact iff_of_true rfl rfl
    -- On `w`, the new mark is at `z` and the mark `l` at its own position: no other mark
    -- projects to either.
    have hl' (j : L) (hj : l ≠ j) : C.pointToward w l ≠ C.pointToward w j :=
      hl ▸ C.pointToward_fst_ne hj
    rcases a with _ | a <;> rcases b with _ | b
    · exact absurd rfl hne
    · exact iff_of_false (C.pointToward_markAt_none_ne_some w z hz b)
        (hl' b fun h ↦ hne (hab h))
    · exact iff_of_false (C.pointToward_markAt_some_ne_none w z hz a)
        (hl' a fun h ↦ hne (hab h.symm)).symm
    · simp only [pointToward_markAt_some, Option.getD_some]
  · rw [C.pointToward_markAt_getD_of_ne v z hz hl hw,
      C.pointToward_markAt_getD_of_ne v z hz hl hw]

/-- **The component of a quadruple for the new mark standing in for a mark `l` on `v`.** Let the
mark `l` of `C` lie on the component `v` that carries the new mark, and let `q` be a quadruple of
marks of the tree with the new mark on which `fun k ↦ (q k).getD l` is injective, so that `q`
does not contain both the new mark and `some l`. Then the cross ratio of `q` is computed on the
component on which that of the quadruple `fun k ↦ (q k).getD l` of `C` is. -/
theorem crossRatioComponent_markAt_eq_getD {l : L} (hl : (C.marking.point l).1 = v)
    (q : Fin 4 ↪ Option L) (hq : Function.Injective fun k ↦ (q k).getD l) :
    (C.markAt v z hz).crossRatioComponent q = C.crossRatioComponent ⟨fun k ↦ (q k).getD l, hq⟩ :=
  ((C.markAt v z hz).eq_crossRatioComponent_iff.2 <| by
    have h (i j : Fin 4) := (C.pointToward_markAt_eq_iff_getD v z hz hl
      (C.crossRatioComponent ⟨fun k ↦ (q k).getD l, hq⟩) (a := q i) (b := q j)
      fun h ↦ congrArg q (hq h)).not
    simp only [h]
    simpa only [ne_eq, Function.Embedding.coeFn_mk] using
      C.pairwise_ne_pointToward_crossRatioComponent ⟨fun k ↦ (q k).getD l, hq⟩).symm

end PointToward

end MarkAt

/-! ### A new mark at a point of an end of a node, and a new sphere at the node -/

section BubbleNode

variable {C} {f : C.Flag} {v : C.V} {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
include hz

/-- **Away from the new mark, a new mark and a new sphere project alike.** Let `v` be an end of
the node `f`. On a component `w ≠ v`, the projection of a mark of `C.markAt v z hz` is that of
the same mark of `C.bubbleNode f` onto `some w`. -/
theorem pointToward_markAt_eq_pointToward_bubbleNode_of_ne
    (hv : v = C.data.fst f ∨ v = C.data.snd f) {w : C.V} (hw : w ≠ v) (a : Option L) :
    (C.markAt v z hz).pointToward w a = (C.bubbleNode f).pointToward (Option.some w) a := by
  rcases a with _ | j
  · rw [C.pointToward_markAt_none_of_ne v z hz hw]
    rcases hv with rfl | rfl
    · rw [pointToward_bubbleNode_some_none_of_ne hw]
    · rw [pointToward_bubbleNode_some_none_of_ne_snd hw]
  · rw [pointToward_markAt_some, pointToward_bubbleNode_some_some]

/-- **Marks that meet in the tree with a new mark meet in the tree with a new sphere.** Let `v`
be an end of the node `f`. If two marks of `C.markAt v z hz` project onto a component `w` to the
same point, then the same marks of `C.bubbleNode f` project onto `some w` to the same point. -/
theorem pointToward_bubbleNode_eq_of_pointToward_markAt_eq
    (hv : v = C.data.fst f ∨ v = C.data.snd f) {w : C.V} {a b : Option L}
    (h : (C.markAt v z hz).pointToward w a = (C.markAt v z hz).pointToward w b) :
    (C.bubbleNode f).pointToward (Option.some w) a =
      (C.bubbleNode f).pointToward (Option.some w) b := by
  obtain rfl | hw := eq_or_ne w v
  · -- On `w = v` the new mark projects to `z`, which no old mark projects to.
    rcases a with _ | j <;> rcases b with _ | k
    · rfl
    · exact absurd h (C.pointToward_markAt_none_ne_some w z hz k)
    · exact absurd h (C.pointToward_markAt_some_ne_none w z hz j)
    · rwa [pointToward_markAt_some, pointToward_markAt_some, ← pointToward_bubbleNode_some_some f,
        ← pointToward_bubbleNode_some_some f] at h
  · rwa [← pointToward_markAt_eq_pointToward_bubbleNode_of_ne hz hv hw,
      ← pointToward_markAt_eq_pointToward_bubbleNode_of_ne hz hv hw]

/-- **Marks that meet on `v` meet on the new sphere.** Let `v` be an end of the node `f`. If two
marks of `C.markAt v z hz` project onto `v` to the same point, then the same marks of
`C.bubbleNode f` project onto the new sphere to the same point: the new mark is the only mark at
`z`, and two old marks with the same projection onto `v` lie on the same side of `f`. -/
theorem pointToward_bubbleNode_none_eq_of_pointToward_markAt_eq
    (hv : v = C.data.fst f ∨ v = C.data.snd f) {a b : Option L}
    (h : (C.markAt v z hz).pointToward v a = (C.markAt v z hz).pointToward v b) :
    (C.bubbleNode f).pointToward none a = (C.bubbleNode f).pointToward none b := by
  rcases a with _ | j <;> rcases b with _ | k
  · rfl
  · exact absurd h (C.pointToward_markAt_none_ne_some v z hz k)
  · exact absurd h (C.pointToward_markAt_some_ne_none v z hz j)
  rw [pointToward_markAt_some, pointToward_markAt_some] at h
  -- The marks of `j` and `k` lie on the same side of `f`.
  have hjk : C.pointToward (C.data.snd f) j = (sndPoint C.data f).2 ↔
      C.pointToward (C.data.snd f) k = (sndPoint C.data f).2 := by
    rcases hv with rfl | rfl
    · have hside (i : L) : C.pointToward (C.data.snd f) i = (sndPoint C.data f).2 ↔
          C.pointToward (C.data.fst f) i ≠ (fstPoint C.data f).2 :=
        ⟨fun hs hf ↦ C.not_pointToward_fst_eq_and_pointToward_snd_eq f i ⟨hf, hs⟩,
          pointToward_data_snd_eq_sndPoint_of_ne⟩
      rw [hside, hside, h]
    · rw [h]
  rw [pointToward_bubbleNode_none_some, pointToward_bubbleNode_none_some]
  classical exact if_congr hjk rfl rfl

/-- **The component of a quadruple does not move from an old component.** Let `v` be an end of
the node `f` and `q` a quadruple of labels. If the cross ratio of `q` in `C.bubbleNode f` is
computed on the old component `some w`, then in `C.markAt v z hz` it is computed on `w`. -/
theorem crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some
    (hv : v = C.data.fst f ∨ v = C.data.snd f) {q : Fin 4 ↪ Option L} {w : C.V}
    (hw : (C.bubbleNode f).crossRatioComponent q = Option.some w) :
    (C.markAt v z hz).crossRatioComponent q = w := by
  obtain ⟨h01, h02, h12⟩ := (C.bubbleNode f).pairwise_ne_pointToward_crossRatioComponent q
  rw [hw] at h01 h02 h12
  exact ((C.markAt v z hz).eq_crossRatioComponent_iff.2
    ⟨fun h ↦ h01 (pointToward_bubbleNode_eq_of_pointToward_markAt_eq hz hv h),
      fun h ↦ h02 (pointToward_bubbleNode_eq_of_pointToward_markAt_eq hz hv h),
      fun h ↦ h12 (pointToward_bubbleNode_eq_of_pointToward_markAt_eq hz hv h)⟩).symm

/-- **The component of a quadruple on the new sphere becomes `v`.** Let `v` be an end of the node
`f` and `q` a quadruple of labels. If the cross ratio of `q` in `C.bubbleNode f` is computed on
the new sphere, then in `C.markAt v z hz` it is computed on `v`. -/
theorem crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none
    (hv : v = C.data.fst f ∨ v = C.data.snd f) {q : Fin 4 ↪ Option L}
    (hw : (C.bubbleNode f).crossRatioComponent q = none) :
    (C.markAt v z hz).crossRatioComponent q = v := by
  obtain ⟨h01, h02, h12⟩ := (C.bubbleNode f).pairwise_ne_pointToward_crossRatioComponent q
  rw [hw] at h01 h02 h12
  exact ((C.markAt v z hz).eq_crossRatioComponent_iff.2
    ⟨fun h ↦ h01 (pointToward_bubbleNode_none_eq_of_pointToward_markAt_eq hz hv h),
      fun h ↦ h02 (pointToward_bubbleNode_none_eq_of_pointToward_markAt_eq hz hv h),
      fun h ↦ h12 (pointToward_bubbleNode_none_eq_of_pointToward_markAt_eq hz hv h)⟩).symm

end BubbleNode

/-! ### Moving the new mark across a branch -/

section MarkAtBranch

variable {C} {e : (serreGraph C.data).E} {v v' : C.V} {z z' : OnePoint ℂ}

/-- **Moving the new mark across a branch keeps the projections away from the branch.** Let the
branch `e` join `v` to `v'`. Onto a component `u` other than `v` and `v'`, every mark projects to
the same point whether the new mark is on `v` or on `v'`. -/
theorem pointToward_markAt_eq_of_ne (hv : (serreGraph C.data).src e = v)
    (hv' : (serreGraph C.data).tgt e = v') (hz : z ∉ C.marking.specialPoints v)
    (hz' : z' ∉ C.marking.specialPoints v') {u : C.V} (huv : u ≠ v) (huv' : u ≠ v')
    (o : Option L) :
    (C.markAt v z hz).pointToward u o = (C.markAt v' z' hz').pointToward u o := by
  rcases o with _ | l
  · rw [C.pointToward_markAt_none_of_ne _ _ hz huv, C.pointToward_markAt_none_of_ne _ _ hz' huv',
      ← hv, ← hv', flagPointToward_tgt_of_ne (hv ▸ huv) (hv' ▸ huv')]
  · rw [pointToward_markAt_some, pointToward_markAt_some]

/-- **Moving the new mark across a branch keeps `crossRatioComponent`, except on the ends of the
branch.** Let the branch `e` join `v` to `v'`. For every quadruple `q`, the components on which
its cross ratio is computed for the new mark on `v` and for the new mark on `v'` are equal, or
they are `v` and `v'`. -/
theorem crossRatioComponent_markAt_eq_or (hv : (serreGraph C.data).src e = v)
    (hv' : (serreGraph C.data).tgt e = v') (hz : z ∉ C.marking.specialPoints v)
    (hz' : z' ∉ C.marking.specialPoints v') (q : Fin 4 ↪ Option L) :
    (C.markAt v z hz).crossRatioComponent q = (C.markAt v' z' hz').crossRatioComponent q ∨
      (C.markAt v z hz).crossRatioComponent q = v ∧
        (C.markAt v' z' hz').crossRatioComponent q = v' := by
  obtain ⟨f, b⟩ := e
  have hends :
      (v = C.data.fst f ∨ v = C.data.snd f) ∧ (v' = C.data.fst f ∨ v' = C.data.snd f) := by
    subst hv hv'
    cases b
    · exact ⟨.inl (serreGraph_src_false f), .inr (serreGraph_tgt_false f)⟩
    · exact ⟨.inr (serreGraph_src_true f), .inl (serreGraph_tgt_true f)⟩
  rcases hw : (C.bubbleNode f).crossRatioComponent q with _ | w
  · exact .inr
      ⟨crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none hz hends.1 hw,
        crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none hz' hends.2 hw⟩
  · exact .inl
      ((crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some hz hends.1 hw).trans
        (crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some hz' hends.2
          hw).symm)

end MarkAtBranch

end TreeCurve

end SymplecticGeometry.StableCurve

end
