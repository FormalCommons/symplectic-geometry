/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleMark
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.MarkAtPoint
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DualGraph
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

At a point `x` that is not special, the contraction of `Forget.lean` that forgets the new mark
sends it to the point that this isomorphism carries to `x`: forgetting the new mark of
`C.markAt v z hz` without contracting gives back `C` (`reindex_some_markAt`), which is stable, so
the stabilization takes no step and the contraction acts as the identity up to isomorphism.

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
* `SymplecticGeometry.StableCurve.TreeCurve.not_isContractibleTail_reindex_bubbleNode`,
  `SymplecticGeometry.StableCurve.TreeCurve.eq_none_of_isUnmarkedBridge_reindex_bubbleNode`,
  `SymplecticGeometry.StableCurve.TreeCurve.stabilizeAux_succ_reindex_bubbleNode`: once the new
  mark of a sphere inserted at a node of a stable tree is forgotten, the new sphere is the only
  component to contract, and the stabilization contracts it and stops.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_pointToward_addMark`: the projections of the
  marks of the tree with the new mark onto the components of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_addMark_some`,
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_addMark`: the cross ratios of the tree with
  the new mark, on the old marks and on any quadruple of marks.
* `SymplecticGeometry.StableCurve.TreeCurve.proj_toModuli_addMark`: `proj` sends the point of
  the tree with the new mark to the point of the tree.
* `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_contraction_addMark_mk_of_notMem`:
  at a point `x` that is not special, the contraction that forgets the new mark sends it to the
  point that `forgetAddMarkIso` carries to `x`.
* `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_contraction_addMark_marking_point`:
  when the new mark is put at a mark of `C`, the contraction forgetting it, followed by
  `forgetAddMarkIso`, sends it to that mark.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u

variable {L : Type u} (C : TreeCurve L)

/-- Forgetting the new mark of the tree with a new mark at a point that is not special, without
contracting, gives the tree back. -/
@[simp]
theorem reindex_some_markAt (v : C.V) (z : OnePoint ℂ) (hz : z ∉ C.marking.specialPoints v) :
    (C.markAt v z hz).reindex Function.Embedding.some = C := by
  simp only [reindex, Marking.reindex_some_optionElim]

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

/-- **Forgetting the new mark at a mark gives the mark back.** For a stable tree `C` and the mark
`x` of a label `i`, the contraction that forgets the mark `none` of `C.addMark x`, followed by
the map of glued curves of the isomorphism `forgetAddMarkIso hC x` to `C`, sends the mark `none`
to `x`. -/
theorem gluedCurveHomeomorph_contraction_addMark_marking_point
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
    exact contraction_bubbleMark_mk_marking_point_none C i (C.three_le_card_of_isStable hC)
  have h' := (C.addMark (Quotient.mk _ (C.marking.point i))).contraction_mk_marking_point
    Function.Embedding.some i
  rw [Function.Embedding.some_apply] at h'
  rw [h, h', Iso.gluedCurveHomeomorph_mk_marking_point]

/-- **Forgetting the new mark on the space of stable curves.** The projection `proj h` that
forgets the label `none` sends the point of `C.addMark x` to the point of `C`. -/
theorem proj_toModuli_addMark (hC : C.IsStable) (x : GluedCurve C.data)
    (h : 3 ≤ Fintype.card L) :
    proj h ((C.addMark x).toModuli (hC.addMark x)) = C.toModuli hC := by
  ext q
  rw [proj_apply, coe_toModuli, coe_toModuli, crossRatios_addMark_some]

/-! ### The image of the new mark under the contraction -/

/-- **The contraction sends the new mark to the point, at a point that is not special.** For a
stable tree of spheres `C` and the image `x` of a point `z` of a component `v` that is neither a
node point nor a mark, the isomorphism `forgetAddMarkIso hC x` carries the image of the mark
`none` under the contraction that forgets it in `C.addMark x` to `x`. -/
theorem gluedCurveHomeomorph_contraction_addMark_mk_of_notMem (hC : C.IsStable) (v : C.V)
    (z : OnePoint ℂ) (hz : z ∉ C.marking.specialPoints v) :
    (forgetAddMarkIso hC (Quotient.mk _ ⟨v, z⟩)).toIso.gluedCurveHomeomorph
        ((C.addMark (Quotient.mk _ ⟨v, z⟩)).contraction Function.Embedding.some
          (Quotient.mk _ ((C.addMark (Quotient.mk _ ⟨v, z⟩)).marking.point none))) =
      Quotient.mk _ ⟨v, z⟩ := by
  -- Any isomorphism to `C` will do, so `C.addMark x` can be replaced by `C.markAt v z hz`.
  suffices h : ∀ (D : TreeCurve (Option L)), D = C.markAt v z hz →
      ∀ e : (D.forget Function.Embedding.some).Iso C,
        e.toIso.gluedCurveHomeomorph (D.contraction Function.Embedding.some
          (Quotient.mk _ (D.marking.point none))) = Quotient.mk _ ⟨v, z⟩ from
    h _ (addMark_mk_of_notMem C v z hz) _
  rintro D rfl e
  have hR : ((C.markAt v z hz).reindex Function.Embedding.some).IsStable := by
    rw [reindex_some_markAt]
    exact hC
  -- The tree with `none` forgotten is stable, and the identity of the glued curve of `C` is an
  -- isomorphism from it to `C`; so the stabilization changes nothing, up to isomorphism.
  have hf : ∀ l, NodalGluing.Iso.refl 𝓘(ℂ) ∞ C.data
      (((C.markAt v z hz).reindex Function.Embedding.some).marking.point l) =
        C.marking.point l := fun l ↦ by simp
  rw [contraction_def]
  refine (gluedCurveHomeomorph_stabilizeMap_of_isStable hR (Iso.mk' _ hf) e _).trans ?_
  -- The gluing data of the tree with `none` forgotten is that of `C` only up to unfolding
  -- `reindex`, so `Iso.coe_mk'` does not fire here under `simp` or `rw`: this step is a term.
  exact ((NodalGluing.Iso.gluedCurveHomeomorph_mk _ _).trans
    (congrArg (Quotient.mk _) ((congrFun (Iso.coe_mk' _ hf) _).trans
      ((NodalGluing.Iso.refl_apply _).trans (marking_point_markAt_none C v z hz)))))

end AddMark

/-! ### Forgetting the new mark of a sphere inserted at a node -/

section ForgetBubbleNode

variable [Fintype L] {C} (f : C.Flag)

/-- **Forgetting the new mark of a sphere inserted at a node of a stable tree leaves no tail to
contract.** Each component `some v` has the special points of the component `v` of the stable
tree `C`, at least three of them, and the component `none` carries two flag points. -/
theorem not_isContractibleTail_reindex_bubbleNode (hC : C.IsStable) (v : Option C.V) :
    ¬ ((C.bubbleNode f).reindex Function.Embedding.some).marking.IsContractibleTail v := by
  intro h
  -- The marks of `(C.bubbleNode f).reindex some` are those of `C.bubbleNode f` relabelled, by
  -- definition; in this form the components are seen to be `Option C.V`.
  replace h : ((C.bubbleNodeMarking f).reindex Function.Embedding.some).IsContractibleTail v := h
  cases v with
  | none =>
    have h0 := (h.flagPoint_fst_eq_iff (some f, true)).1 (by
      rw [flagPoint_true, sndPoint_bubbleNodeData_some_self])
    have h1 := (h.flagPoint_fst_eq_iff (none, false)).1 (by
      rw [flagPoint_false, fstPoint_bubbleNodeData_none])
    exact absurd (congrArg Prod.fst (h0.trans h1.symm)) (Option.some_ne_none f)
  | some w =>
    have h2 := h.encard_specialPoints_le_two
    rw [specialPoints_reindex_bubbleNodeMarking_some] at h2
    exact ((isStable_iff_forall_two_lt_encard C).1 hC w).not_ge h2

/-- **Forgetting the new mark of a sphere inserted at a node of a stable tree leaves the new
sphere as the only possible unmarked bridge.** Each component `some v` has the special points of
the component `v` of the stable tree `C`, at least three of them. -/
theorem eq_none_of_isUnmarkedBridge_reindex_bubbleNode (hC : C.IsStable) {v : Option C.V}
    (hv : ((C.bubbleNode f).reindex Function.Embedding.some).marking.IsUnmarkedBridge v) :
    v = none := by
  -- As in `not_isContractibleTail_reindex_bubbleNode`, the components are seen to be
  -- `Option C.V` in this form.
  replace hv : ((C.bubbleNodeMarking f).reindex Function.Embedding.some).IsUnmarkedBridge v := hv
  cases v with
  | none => rfl
  | some w =>
    have h2 := hv.encard_specialPoints_le_two
    rw [specialPoints_reindex_bubbleNodeMarking_some] at h2
    exact absurd h2 ((isStable_iff_forall_two_lt_encard C).1 hC w).not_ge

/-- **The stabilization contracts exactly the new bridge.** For a stable tree `C`, once the mark
`none` of `C.bubbleNode f` is forgotten, the only component to contract is the unmarked bridge
`none`. If the tree with that bridge contracted is stable, the stabilization stops there: any
number `n + 1` of its steps give that tree, with the map of glued curves of the contraction. -/
theorem stabilizeAux_succ_reindex_bubbleNode (hC : C.IsStable)
    (hb : ((C.bubbleNode f).reindex Function.Embedding.some).marking.IsUnmarkedBridge none)
    (hs : (((C.bubbleNode f).reindex Function.Embedding.some).contractBridgeOf hb).IsStable)
    (n : ℕ) :
    stabilizeAux (n + 1) ((C.bubbleNode f).reindex Function.Embedding.some) =
      ⟨((C.bubbleNode f).reindex Function.Embedding.some).contractBridgeOf hb,
        contractBridgeMap ((C.bubbleNode f).reindex Function.Embedding.some).data
          hb.flagPoint_fst_eq_iff hb.fst_flags_zero_ne_fst_flags_one⟩ :=
  stabilizeAux_succ_of_forall_isUnmarkedBridge_eq
    (not_isContractibleTail_reindex_bubbleNode f hC)
    (fun _ hv ↦ eq_none_of_isUnmarkedBridge_reindex_bubbleNode f hC hv) hb hs n

end ForgetBubbleNode

end TreeCurve

end SymplecticGeometry.StableCurve

end
