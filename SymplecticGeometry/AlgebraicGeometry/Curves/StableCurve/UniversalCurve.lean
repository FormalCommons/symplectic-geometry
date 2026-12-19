/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleMark
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.MarkAtPoint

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
(`SymplecticGeometry.StableCurve.TreeCurve.exists_eq_nodeOfFlag_or`), and the three equations
`addMark_nodeOfFlag`, `addMark_mk_marking_point` and `addMark_mk_of_notMem` give `C.addMark x` in
each case; the components, nodes and marks of `C.addMark x` are then described by the lemmas of
the three constructions. Each of them keeps stability, so `C.addMark x` is stable when `C` is
(`SymplecticGeometry.StableCurve.TreeCurve.IsStable.addMark`).

The fibre of the universal curve over the class of a stable tree `C` is to be its glued curve, a
point `x` of it standing for the class of the stable tree `C.addMark x` with one more mark.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.addMark`: the tree of spheres with a new mark at a
  point of its glued curve.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_eq_nodeOfFlag_or`: a point of the glued curve
  is a node, a mark, or the image of a point that is not special.
* `SymplecticGeometry.StableCurve.TreeCurve.addMark_nodeOfFlag`,
  `SymplecticGeometry.StableCurve.TreeCurve.addMark_mk_marking_point`,
  `SymplecticGeometry.StableCurve.TreeCurve.addMark_mk_of_notMem`: the tree with the new mark at a
  node, at a mark, and at a point that is not special.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.addMark`: the tree with the new mark is
  stable when the tree is.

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

/-- A point of the glued curve that is neither a node nor a mark lifts to a point that is not
special on its component. -/
private theorem out_snd_notMem_specialPoints {x : GluedCurve C.data} (hn : x ∉ nodeSet C.data)
    (hm : ¬ ∃ i, Quotient.mk _ (C.marking.point i) = x) :
    x.out.2 ∉ C.marking.specialPoints x.out.1 := by
  rw [Marking.mem_specialPoints_iff]
  rintro (h | ⟨i, hi⟩)
  · rw [← preimage_nodeSet, mem_preimage, Quotient.out_eq] at h
    exact hn h
  · exact hm ⟨i, by rw [hi, Quotient.out_eq]⟩

/-- **A point of the glued curve is a node, a mark, or the image of a point that is not
special.** -/
theorem exists_eq_nodeOfFlag_or (x : GluedCurve C.data) :
    (∃ f, x = nodeOfFlag C.data f) ∨ (∃ i, x = Quotient.mk _ (C.marking.point i)) ∨
      ∃ v z, z ∉ C.marking.specialPoints v ∧ x = Quotient.mk _ ⟨v, z⟩ := by
  by_cases hn : x ∈ nodeSet C.data
  · obtain ⟨f, hf⟩ := (mem_nodeSet _ x).1 hn
    exact .inl ⟨f, hf.symm⟩
  by_cases hm : ∃ i, Quotient.mk _ (C.marking.point i) = x
  · obtain ⟨i, hi⟩ := hm
    exact .inr (.inl ⟨i, hi.symm⟩)
  exact .inr (.inr ⟨_, _, C.out_snd_notMem_specialPoints hn hm, (Quotient.out_eq x).symm⟩)

variable [DecidableEq L]

open Classical in
/-- **The tree of spheres with a new mark at a point of its glued curve.** At a node, a new sphere
carrying the mark `none` is inserted at the node; at the mark of a label `i`, a new sphere carrying
the marks `some i` and `none` bubbles off at that mark; at any other point, the mark `none` is put
there. The other marks `some j` are the marks `j` of `C`. -/
def addMark (x : GluedCurve C.data) : TreeCurve (Option L) :=
  if hn : x ∈ nodeSet C.data then C.bubbleNode ((mem_nodeSet _ x).1 hn).choose
  else if hm : ∃ i, Quotient.mk _ (C.marking.point i) = x then C.bubbleMark hm.choose
  else C.markAt x.out.1 x.out.2 (C.out_snd_notMem_specialPoints hn hm)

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
  -- The proof that the lifted point is not special depends on the lift, so the lift is
  -- generalized before it is replaced by `⟨v, z⟩`.
  generalize_proofs h
  revert h
  rw [hout]
  intro h
  rfl

/-- **The tree with a new mark at a point of a stable tree of spheres is stable.** -/
theorem IsStable.addMark [Fintype L] {C : TreeCurve L} (hC : C.IsStable)
    (x : GluedCurve C.data) : (C.addMark x).IsStable := by
  obtain ⟨f, rfl⟩ | ⟨i, rfl⟩ | ⟨v, z, hz, rfl⟩ := C.exists_eq_nodeOfFlag_or x
  · rw [addMark_nodeOfFlag]
    exact hC.bubbleNode C f
  · rw [addMark_mk_marking_point]
    exact hC.bubbleMark i
  · rw [addMark_mk_of_notMem C v z hz]
    exact hC.markAt v z hz

end TreeCurve

end SymplecticGeometry.StableCurve

end
