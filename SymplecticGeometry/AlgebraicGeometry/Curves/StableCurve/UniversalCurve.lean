/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleMark
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.MarkAtPoint
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction

/-!
# The fibres of the universal curve

For a tree of spheres `C : TreeCurve L` and a point `x` of its glued curve,
`C.addMark x : TreeCurve (Option L)` is the tree of spheres with one more mark, labelled `none`,
at `x`. Which tree this is depends on the kind of point that `x` is:

* at a node `x = nodeOfFlag C.data f`, a new sphere carrying `none` is inserted at the node
  (`SymplecticGeometry.StableCurve.TreeCurve.bubbleNode`);
* at the mark of a label `i`, a new sphere carrying `some i` and `none` bubbles off at that mark
  (`SymplecticGeometry.StableCurve.TreeCurve.bubbleMark`);
* at the image of a point `z` of a component `v` that is neither a node point nor a mark, the
  mark `none` is put at `z` and nothing else changes
  (`SymplecticGeometry.StableCurve.TreeCurve.markAt`).

Every point of the glued curve is of one of these kinds
(`TauCeti.NodalGluing.Marking.exists_eq_nodeOfFlag_or`), and the three equations
`addMark_nodeOfFlag`, `addMark_mk_marking_point` and `addMark_mk_of_notMem` give `C.addMark x` in
each case; the components, nodes and marks of `C.addMark x` are then described by the lemmas of
the three constructions. Each of them keeps stability, so `C.addMark x` is stable when `C` is
(`SymplecticGeometry.StableCurve.TreeCurve.IsStable.addMark`).

A point `x` of the glued curve projects onto each component `v` of `C`
(`SymplecticGeometry.StableCurve.TreeCurve.pointTowardPoint`). In each of the three cases the
components of `C` sit in `C.addMark x` with their coordinates, so the new mark projects onto them
as `x` does, and the old marks as in `C`. Hence the new mark keeps the cross ratios of the old
marks, and a cross ratio that involves the new mark is read on a component of `C` from these
projections.

The fibre of the universal curve over the class of a stable tree `C` is to be its glued curve, a
point `x` of it standing for the class of the stable tree `C.addMark x` with one more mark.
Forgetting the new mark of `C.addMark x` gives back a tree isomorphic to `C`, since both are
stable with the same cross ratios (`nonempty_iso_iff_crossRatios_eq`), so `proj` sends the class
of `C.addMark x` to the class of `C`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.addMark`: the tree of spheres with a new mark at a
  point of its glued curve.
* `SymplecticGeometry.StableCurve.TreeCurve.forgetAddMarkIso`,
  `SymplecticGeometry.StableCurve.TreeCurve.eq_forgetAddMarkIso`: for a stable tree `C`,
  forgetting the new mark of `C.addMark x` gives a tree isomorphic to `C`, by a unique
  isomorphism.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.addMark_nodeOfFlag`,
  `SymplecticGeometry.StableCurve.TreeCurve.addMark_mk_marking_point`,
  `SymplecticGeometry.StableCurve.TreeCurve.addMark_mk_of_notMem`: the tree with the new mark at a
  node, at a mark, and at a point that is not special.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.addMark`: the tree with the new mark is
  stable when the tree is.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_pointToward_addMark`: the projections of the
  marks of the tree with the new mark onto the components of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_addMark_some`,
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_addMark`: the cross ratios of the tree with
  the new mark, on the old marks and on any quadruple of marks.
* `SymplecticGeometry.StableCurve.TreeCurve.proj_toModuli_addMark`: `proj` sends the point of
  the tree with the new mark to the point of the tree.
* `TreeCurve.gluedCurveHomeomorph_forgetAddMarkIso_contraction_some`,
  `TreeCurve.gluedCurveHomeomorph_forgetAddMarkIso_contraction_none_mk_marking_point`:
  the contraction forgetting the new mark, followed by `forgetAddMarkIso`, sends each old mark
  to the mark of `C` with its label, and the new mark at a mark of `C` to that mark.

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

section AddMark

variable [DecidableEq L]

open Classical in
/-- **The tree of spheres with a new mark at a point of its glued curve.** At a node, a new sphere
carrying the mark `none` is inserted at the node; at the mark of a label `i`, a new sphere carrying
the marks `some i` and `none` bubbles off at that mark; at any other point, the mark `none` is put
there. The other marks `some j` are the marks `j` of `C`. -/
def addMark (x : GluedCurve C.data) : TreeCurve (Option L) :=
  if hn : x ∈ nodeSet C.data then C.bubbleNode ((mem_nodeSet _ x).1 hn).choose
  else if hm : ∃ i, Quotient.mk _ (C.marking.point i) = x then C.bubbleMark hm.choose
  else C.markAt x.out.1 x.out.2 (C.marking.out_snd_notMem_specialPoints hn hm)

/-- **The new mark at a node.** The tree with the new mark at the node of `f` is `C` with a new
sphere carrying the mark `none` inserted at that node. -/
@[simp]
theorem addMark_nodeOfFlag (f : C.Flag) : C.addMark (nodeOfFlag C.data f) = C.bubbleNode f := by
  have hn : nodeOfFlag C.data f ∈ nodeSet C.data := (mem_nodeSet _ _).2 ⟨f, rfl⟩
  rw [addMark, dite_eq_left hn,
    (nodeOfFlag_injective C.data ((mem_nodeSet _ _).1 hn).choose_spec : _ = f)]

/-- **The new mark at a mark.** The tree with the new mark at the mark of a label `i` is `C` with a
new sphere carrying the marks `some i` and `none` bubbled off at the mark of `i`. -/
@[simp]
theorem addMark_mk_marking_point (i : L) :
    C.addMark (Quotient.mk _ (C.marking.point i)) = C.bubbleMark i := by
  have hn : Quotient.mk _ (C.marking.point i) ∉ nodeSet C.data := by
    rw [← mem_preimage, preimage_nodeSet]
    exact C.marking.point_notMem_flagPointSet i
  have hm : ∃ j, Quotient.mk (gluedRelSetoid C.data) (C.marking.point j) =
      Quotient.mk _ (C.marking.point i) := ⟨i, rfl⟩
  rw [addMark, dite_eq_right hn, dite_eq_left hm,
    C.marking.point_injective ((C.marking.mk_eq_mk_point_iff _ _).1 hm.choose_spec)]

/-- **The new mark at a point that is not special.** The tree with the new mark at the image of a
point `z` of the component `v` that is neither a node point nor a mark is `C` with the mark `none`
at `z`. -/
theorem addMark_mk_of_notMem (v : C.V) (z : OnePoint ℂ) (hz : z ∉ C.marking.specialPoints v) :
    C.addMark (Quotient.mk _ ⟨v, z⟩) = C.markAt v z hz := by
  rw [Marking.mem_specialPoints_iff, not_or, not_exists] at hz
  have hn : Quotient.mk (gluedRelSetoid C.data) ⟨v, z⟩ ∉ nodeSet C.data := by
    rw [← mem_preimage, preimage_nodeSet]
    exact hz.1
  have hm : ¬ ∃ i, Quotient.mk (gluedRelSetoid C.data) (C.marking.point i) =
      Quotient.mk _ ⟨v, z⟩ :=
    fun ⟨i, hi⟩ ↦ hz.2 i ((C.marking.mk_eq_mk_point_iff _ _).1 hi.symm).symm
  have hout : (Quotient.mk (gluedRelSetoid C.data) ⟨v, z⟩).out = ⟨v, z⟩ :=
    (eq_of_mk_eq_of_notMem_flagPointSet hz.1 (Quotient.out_eq _).symm).symm
  rw [addMark, dite_eq_right hn, dite_eq_right hm]
  simp only [hout]

/-- **The tree with a new mark at a point of a stable tree of spheres is stable.** -/
theorem IsStable.addMark [Fintype L] {C : TreeCurve L} (hC : C.IsStable)
    (x : GluedCurve C.data) : (C.addMark x).IsStable := by
  obtain ⟨f, rfl⟩ | ⟨i, rfl⟩ | ⟨v, z, hz, rfl⟩ := C.marking.exists_eq_nodeOfFlag_or x
  · rw [addMark_nodeOfFlag]
    exact hC.bubbleNode C f
  · rw [addMark_mk_marking_point]
    exact hC.bubbleMark i
  · rw [addMark_mk_of_notMem C v z hz]
    exact hC.markAt v z hz

/-! ### Projections and cross ratios of the tree with the new mark -/

/-- **The projections of the marks of the tree with a new mark onto the components of `C`.** Each
component `v` of `C` has an image `g v` in `C.addMark x` onto which the new mark `none` projects
as `x` projects onto `v`, and each mark `some i` projects as the mark of `i` of `C` projects onto
`v`. -/
theorem exists_pointToward_addMark (x : GluedCurve C.data) :
    ∃ g : C.V → (C.addMark x).V, ∀ v,
      (C.addMark x).pointToward (g v) none = C.pointTowardPoint v x ∧
        ∀ i, (C.addMark x).pointToward (g v) (some i) = C.pointToward v i := by
  obtain ⟨f, rfl⟩ | ⟨i, rfl⟩ | ⟨w, z, hz, rfl⟩ := C.marking.exists_eq_nodeOfFlag_or x
  · rw [addMark_nodeOfFlag]
    refine ⟨some, fun v ↦ ⟨?_, pointToward_bubbleNode_some_some f v⟩⟩
    by_cases hv : v = C.data.fst f
    · subst hv
      rw [pointToward_bubbleNode_some_fst_none, pointTowardPoint_nodeOfFlag_fst]
    · rw [pointToward_bubbleNode_some_none_of_ne hv, pointTowardPoint_nodeOfFlag_of_ne_fst C hv]
  · rw [addMark_mk_marking_point]
    exact ⟨C.bubbleMarkComponent i, fun v ↦ ⟨by rw [pointToward_bubbleMarkComponent_none,
      pointTowardPoint_mk_marking_point], pointToward_bubbleMarkComponent_some C i v⟩⟩
  · rw [addMark_mk_of_notMem C w z hz]
    refine ⟨id, fun v ↦ ⟨?_, pointToward_markAt_some C w z hz v⟩⟩
    by_cases hv : v = w
    · subst hv
      rw [id_eq, pointToward_markAt_none_self, pointTowardPoint_mk_self]
    · rw [id_eq, pointToward_markAt_none_of_ne C w z hz hv,
        pointTowardPoint_mk_of_ne C (Ne.symm hv)]

/-- **The new mark keeps the cross ratios of the old marks.** The cross ratio of a quadruple of
old marks `some ∘ q` in `C.addMark x` is the cross ratio of `q` in `C`. -/
@[simp]
theorem crossRatios_addMark_some (x : GluedCurve C.data) (q : Fin 4 ↪ L) :
    (C.addMark x).crossRatios (q.trans Function.Embedding.some) = C.crossRatios q := by
  obtain ⟨g, hg⟩ := C.exists_pointToward_addMark x
  exact C.crossRatios_eq_of_pointToward_eq g fun v k ↦ (hg v).2 (q k)

/-- **The cross ratios of the tree with a new mark, read on a component of `C`.** For a quadruple
`q` of labels of `C.addMark x`, give the label `none` the projection of `x` onto a component `v`
of `C`, and each label `some i` the projection of the mark of `i`. If these four points are
injective away from one position, the cross ratio of `q` in `C.addMark x` is their extended cross
ratio. -/
theorem crossRatios_addMark (x : GluedCurve C.data) {q : Fin 4 ↪ Option L} {v : C.V} {k : Fin 4}
    (hv : InjOn (fun m ↦ (q m).elim (C.pointTowardPoint v x) (C.pointToward v)) {k}ᶜ) :
    (C.addMark x).crossRatios q =
      OnePoint.crossRatioExtend fun m ↦
        (q m).elim (C.pointTowardPoint v x) (C.pointToward v) := by
  obtain ⟨g, hg⟩ := C.exists_pointToward_addMark x
  have h : (fun m ↦ (q m).elim (C.pointTowardPoint v x) (C.pointToward v)) =
      fun m ↦ (C.addMark x).pointToward (g v) (q m) := by
    ext m
    rcases q m with _ | i
    · exact (hg v).1.symm
    · exact ((hg v).2 i).symm
  rw [h] at hv ⊢
  exact crossRatios_eq_crossRatioExtend hv

/-! ### Forgetting the new mark -/

variable [Fintype L] {C}

/-- **Forgetting the new mark gives the tree back.** For a stable tree of spheres `C` and a point
`x` of its glued curve, forgetting the mark `none` of `C.addMark x` gives a tree isomorphic to
`C`: both are stable and have the same cross ratios. Any such isomorphism is this one
(`eq_forgetAddMarkIso`). -/
def forgetAddMarkIso (hC : C.IsStable) (x : GluedCurve C.data) :
    ((C.addMark x).forget Function.Embedding.some).Iso C :=
  Classical.choice <| (nonempty_iso_iff_crossRatios_eq
    ((C.addMark x).isStable_forget _ (C.three_le_card_of_isStable hC)) hC).2 <| by
      funext q
      rw [crossRatios_forget, crossRatios_addMark_some]

/-- The isomorphism `forgetAddMarkIso hC x` is unique: any isomorphism from the tree obtained by
forgetting the new mark of `C.addMark x` to `C` is equal to it. -/
theorem eq_forgetAddMarkIso (hC : C.IsStable) (x : GluedCurve C.data)
    (e : ((C.addMark x).forget Function.Embedding.some).Iso C) : e = forgetAddMarkIso hC x :=
  (Iso.subsingleton_of_isStable
    ((C.addMark x).isStable_forget _ (C.three_le_card_of_isStable hC))).elim _ _

/-- **The isomorphism of forgetting the new mark carries the old marks to the marks of `C`.** The
map of glued curves of `forgetAddMarkIso hC x` sends the image under the contraction of the mark
`some j` of `C.addMark x` to the mark of `j` of `C`. -/
theorem gluedCurveHomeomorph_forgetAddMarkIso_contraction_some (hC : C.IsStable)
    (x : GluedCurve C.data) (j : L) :
    (forgetAddMarkIso hC x).toIso.gluedCurveHomeomorph
        ((C.addMark x).contraction Function.Embedding.some
          (Quotient.mk _ ((C.addMark x).marking.point (some j)))) =
      Quotient.mk _ (C.marking.point j) := by
  have h := (C.addMark x).contraction_mk_marking_point Function.Embedding.some j
  rw [Function.Embedding.some_apply] at h
  rw [h, NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso, Iso.apply_point]

variable (C) in
/-- **Forgetting the new mark of a bubbled mark joins it to the old mark.** When there are at
least three labels, the contraction that forgets the mark `none` of `C.bubbleMark i` sends the
mark `none` where it sends the mark `some i`: both lie on the new component, which it collapses
to a point, since the marks `some j` project onto that component at two points only, `0` for
`j = i` and `∞` otherwise. -/
theorem contraction_bubbleMark_mk_marking_point_none (h : 3 ≤ Fintype.card L) (i : L) :
    (C.bubbleMark i).contraction Function.Embedding.some
        (Quotient.mk _ ((C.bubbleMark i).marking.point none)) =
      (C.bubbleMark i).contraction Function.Embedding.some
        (Quotient.mk _ ((C.bubbleMark i).marking.point (some i))) := by
  have hc : (C.bubbleMark i).IsContractedBy Function.Embedding.some
      (C.bubbleMarkNewComponent i) := by
    rw [isContractedBy_iff_not_exists_injective_pointToward _ h]
    rintro ⟨q, hq⟩
    -- Two of the three labels differ from `i`, so their marks both project to `∞`.
    have hne {a b : Fin 3} (hab : a ≠ b) (ha : q a ≠ i) (hb : q b ≠ i) : False :=
      hab <| hq <| by
        simp only [Function.Embedding.some_apply,
          pointToward_bubbleMarkNewComponent_some_of_ne C i ha,
          pointToward_bubbleMarkNewComponent_some_of_ne C i hb]
    by_cases h0 : q 0 = i
    · exact hne (a := 1) (b := 2) (by decide) (fun h1 ↦ by simp [← h0] at h1)
        (fun h2 ↦ by simp [← h0] at h2)
    · by_cases h1 : q 1 = i
      · exact hne (a := 0) (b := 2) (by decide) h0 (fun h2 ↦ by simp [← h1] at h2)
      · exact hne (a := 0) (b := 1) (by decide) h0 h1
  obtain ⟨y, hy⟩ := (isContractedBy_iff _).1 hc
  have hmk (l : Option L)
      (hl : ((C.bubbleMark i).marking.point l).1 = C.bubbleMarkNewComponent i) :
      (C.bubbleMark i).contraction Function.Embedding.some
        (Quotient.mk _ ((C.bubbleMark i).marking.point l)) = y := by
    -- The mark is `⟨(…).1, (…).2⟩` by eta for the sigma type.
    rw [← hy ((C.bubbleMark i).marking.point l).2, ← hl]
  rw [hmk none (fst_marking_point_bubbleMark_none C i),
    hmk (some i) (fst_marking_point_bubbleMark_some_self C i)]

/-- **Forgetting the new mark at a mark gives the mark back.** For a stable tree `C` and the mark
`x` of a label `i`, the contraction that forgets the mark `none` of `C.addMark x`, followed by
the map of glued curves of the isomorphism `forgetAddMarkIso hC x` to `C`, sends the mark `none`
to `x`. -/
theorem gluedCurveHomeomorph_forgetAddMarkIso_contraction_none_mk_marking_point
    (hC : C.IsStable) (i : L) :
    (forgetAddMarkIso hC (Quotient.mk _ (C.marking.point i))).toIso.gluedCurveHomeomorph
        ((C.addMark (Quotient.mk _ (C.marking.point i))).contraction Function.Embedding.some
          (Quotient.mk _ ((C.addMark (Quotient.mk _ (C.marking.point i))).marking.point none))) =
      Quotient.mk _ (C.marking.point i) := by
  -- `C.addMark x` cannot be rewritten to `C.bubbleMark i` in the goal, where the type of
  -- `forgetAddMarkIso hC x` depends on it, so the contraction is rewritten first.
  have h : (C.addMark (Quotient.mk _ (C.marking.point i))).contraction Function.Embedding.some
        (Quotient.mk _ ((C.addMark (Quotient.mk _ (C.marking.point i))).marking.point none)) =
      (C.addMark (Quotient.mk _ (C.marking.point i))).contraction Function.Embedding.some
        (Quotient.mk _ ((C.addMark (Quotient.mk _ (C.marking.point i))).marking.point
          (some i))) := by
    rw [addMark_mk_marking_point]
    exact contraction_bubbleMark_mk_marking_point_none C (C.three_le_card_of_isStable hC) i
  rw [h, gluedCurveHomeomorph_forgetAddMarkIso_contraction_some]

/-- **Forgetting the new mark on the space of stable curves.** The projection `proj h` that
forgets the label `none` sends the point of `C.addMark x` to the point of `C`. -/
theorem proj_toModuli_addMark (hC : C.IsStable) (x : GluedCurve C.data)
    (h : 3 ≤ Fintype.card L) :
    proj h ((C.addMark x).toModuli (hC.addMark x)) = C.toModuli hC := by
  ext q
  rw [proj_apply, coe_toModuli, coe_toModuli, crossRatios_addMark_some]

end AddMark

end TreeCurve

end SymplecticGeometry.StableCurve

end
