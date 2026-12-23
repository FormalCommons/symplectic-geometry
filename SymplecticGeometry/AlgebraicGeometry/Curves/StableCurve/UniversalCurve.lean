/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleMark
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.InjectiveContraction
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.MarkAtPoint
public import SymplecticGeometry.Logic.Embedding.Option
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DualGraph
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Cluster
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
import TauCeti.Logic.Function.Update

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

At a point `x` that is not special, the contraction of `Forget/Basic.lean` that forgets the new mark
sends it to the point that this isomorphism carries to `x`: forgetting the new mark of
`C.markAt v z hz` without contracting gives back `C` (`reindex_some_markAt`), which is stable, so
the stabilization takes no step and the contraction acts as the identity up to isomorphism.

At a node the tree is also recovered step by step. In `C.bubbleNode f` with the mark `none`
forgotten, the new sphere carries no mark and only the two nodes `some f` and `none`, so it is an
unmarked bridge (`isUnmarkedBridge_reindex_bubbleNode_none`). Contracting it
(`SymplecticGeometry.StableCurve.TreeCurve.contractBridge`) gives a tree isomorphic to `C`, for any
order of the two flag points of the bridge, by the isomorphism `contractBridgeBubbleNodeIso`
(built with `TauCeti.NodalGluing.Iso.ofMatching`): it is the identity on the sphere of each
component of `C`, and it sends the node that replaces the bridge to `f`, so the image of the
bridge in the contracted curve goes to the node of `f`. When `C` is stable, no tail is left and
the new sphere is the only unmarked bridge, so the stabilization makes exactly this one step
(`stabilizeAux_succ_reindex_bubbleNode`). As isomorphisms between stable trees are unique, the
contraction forgetting the new mark of `C.addMark x` at the node `x` of `f`, followed by
`forgetAddMarkIso`, sends the new mark to `x`. With the cases of a mark and of a point that is
not special, this gives the same for every point `x` (`gluedCurveHomeomorph_contraction_addMark`).

Sending `x` to the class of `C.addMark x` is a map `toFiber` from the glued curve of a stable
tree `C` to the fibre of `proj` over the class of `C`, and it is injective (`toFiber_injective`).
For a component `v` of `C`, stability gives three old marks that project onto `v` at pairwise
distinct points. In `C.addMark x`, the cross ratio of these three marks and the new mark is the
cross ratio of their projections and of the projection of `x` onto `v`, which it therefore
determines. So the cross ratios of `C.addMark x` determine the projections of `x` onto all
components, and hence `x`
(`SymplecticGeometry.StableCurve.TreeCurve.eq_of_forall_pointTowardPoint_eq`).

The map `toFiber` is also surjective (`toFiber_surjective`), hence bijective. A point of the
fibre is the point of a stable tree `D` with labels `Option L` (`exists_crossRatios_eq`).
Forgetting the mark `none` of `D` gives a stable tree with the cross ratios of `C`, so an
isomorphism `e` from it to `C`; let `x` be the point to which `e` carries the image of the mark
`none` under the contraction. For a quadruple of labels, three of them are old labels, and their
marks project onto some component `u` of `D` at pairwise distinct points. This component is not
contracted, so it is kept in coordinates in the forgotten tree, with the projections of all
points, and `e` moves these projections by a Möbius transformation onto a component of `C`.
There the cross ratio of the quadruple in `C.addMark x` is read off (`crossRatios_addMark`),
and it is the one in `D` (`crossRatios_addMark_gluedCurveHomeomorph_contraction`).

The map `toFiber` is continuous (`continuous_toFiber`): the space of stable curves carries the
topology of the product of spheres, so this is the continuity of each cross ratio of
`C.addMark x` in `x` (`continuous_crossRatios_addMark`). A quadruple of old labels has a
constant cross ratio. For a quadruple with the new label, three old marks project onto some
component `v` of `C` at pairwise distinct points, and the cross ratio is the extended cross ratio
of these and of the projection of `x` onto `v`. The projection is continuous on the glued curve
(`SymplecticGeometry.StableCurve.TreeCurve.continuous_pointTowardPoint`), and the extended cross
ratio is continuous in the moving point, also where it meets one of the three others
(`OnePoint.continuous_crossRatioExtend_update`). The glued curve of finitely many spheres is
compact and the space of stable curves is Hausdorff, so `toFiber` is a homeomorphism
`fiberHomeomorph` onto the fibre. It sends the mark of a label `i` to the section `markSection i`
of the universal curve (`fiberHomeomorph_mark`): on a component `v` as above the new mark then
projects as the mark of `i`, and the extended cross ratio gives the values of `markSection i`.

Two compatibilities of `fiberHomeomorph` follow from the same reading of cross ratios on a
component. For an embedding of labels `e : L' ↪ L`, forgetting along `e.optionMap` maps the fibre
over the point of `C` into the fibre over the point of `C.forget e` (`mapsTo_forget_optionMap`),
and there it is the contraction `C.contraction e` (`forget_fiberHomeomorph`): a component of
`C` on which three remaining labels project injectively is not contracted, and keeps the
projections of the point and of the marks (`crossRatios_addMark_contraction`). For an
isomorphism `f` of stable trees from `C` to `C'`, the two trees have the same point, and
`fiberHomeomorph` of `C'` after the map of glued curves of `f` is `fiberHomeomorph` of `C`
(`coe_fiberHomeomorph_gluedCurveHomeomorph`), since `f` moves the projections onto each
component by a Möbius transformation (`crossRatios_addMark_gluedCurveHomeomorph`).

The node locus `nodeLocus L` of the universal curve is described by cross ratios: a point lies in
it when the labels split into two sets, of at least two labels each, such that the cross ratio of
`(none, some b, some a, some a')` is `∞` whenever `a` and `a'` lie in one set and `b` in the
other. This is a closed condition (`isClosed_nodeLocus`). On the fibre over a stable tree `C` it
picks out the nodes (`fiberHomeomorph_symm_mem_nodeSet_iff`). At the node of a flag `f`, split the
labels by the two sides of `f`: on the new sphere the new mark sits at `1`, the labels of one side
at `0` and those of the other at `∞`, so each such cross ratio is `cr 1 p q q = ∞`. At the mark of
a label `i`, the new component carries `none`, `i` and the rest at `1`, `0` and `∞`, so the
quadruple `(none, some j, some i, some k)` with `k` on the side of `i` and `j` on the other has
cross ratio `1`. At a point that is not special, take a component on which three marks project to
distinct points; two of them lie in the same set, and a mark of the other set gives a quadruple
whose four projections are distinct, or distinct away from the last two, with cross ratio not `∞`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.addMark`: the tree of spheres with a new mark at a
  point of its glued curve.
* `SymplecticGeometry.StableCurve.TreeCurve.forgetAddMarkIso`,
  `SymplecticGeometry.StableCurve.TreeCurve.eq_forgetAddMarkIso`: for a stable tree `C`,
  forgetting the new mark of `C.addMark x` gives a tree isomorphic to `C`, by a unique
  isomorphism.
* `SymplecticGeometry.StableCurve.TreeCurve.toFiber`: the map from the glued curve of a stable tree
  to the fibre of `proj` over its class.
* `SymplecticGeometry.StableCurve.TreeCurve.contractBridgeBubbleNodeIso`: forgetting the new mark
  of `C.bubbleNode f` and contracting the new sphere gives a tree isomorphic to `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.fiberHomeomorph`: the homeomorphism from the glued
  curve of a stable tree to its fibre of `proj`.
* `SymplecticGeometry.StableCurve.nodeLocus`: the points of the universal curve where the new
  mark sits on a sphere with two nodes and no other mark, described by cross ratios.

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
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_addMark_snocNone`: the cross ratio of three
  marks that project onto a component at distinct points, followed by the new mark, is the cross
  ratio of their projections with that of the point.
* `SymplecticGeometry.StableCurve.TreeCurve.proj_toModuli_addMark`: `proj` sends the point of
  the tree with the new mark to the point of the tree.
* `SymplecticGeometry.StableCurve.TreeCurve.proj_toModuli_stabilize_addMark`: the same after
  stabilizing, for any tree.
* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_crossRatios_addMark_eq`,
  `SymplecticGeometry.StableCurve.TreeCurve.toFiber_injective`: a point of the glued curve of a
  stable tree is determined by the cross ratios of the tree with the new mark there, so `toFiber`
  is injective.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_addMark_gluedCurveHomeomorph_contraction`,
  `SymplecticGeometry.StableCurve.TreeCurve.toFiber_surjective`,
  `SymplecticGeometry.StableCurve.TreeCurve.toFiber_bijective`: the new mark at the point that
  comes from the contraction of a tree `D` gives back the cross ratios of `D`, so `toFiber` is
  surjective, and bijective.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_toModuli_addMark_eq`: every point of the fibre
  of `proj` over a stable tree is the point of the tree with a new mark.
* `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_contraction_addMark_mk_of_notMem`:
  at a point `x` that is not special, the contraction that forgets the new mark sends it to the
  point that `forgetAddMarkIso` carries to `x`.
* `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_contraction_addMark_marking_point`:
  when the new mark is put at a mark of `C`, the contraction forgetting it, followed by
  `forgetAddMarkIso`, sends it to that mark.
* `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_contraction_addMark_nodeOfFlag`:
  at the node of a flag, the contraction forgetting the new mark, followed by `forgetAddMarkIso`,
  sends it to that node.
* `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_contraction_addMark`: at every
  point `x`, the contraction forgetting the new mark, followed by `forgetAddMarkIso`, sends it to
  `x`; the three results above are its cases.
* `SymplecticGeometry.StableCurve.TreeCurve.isUnmarkedBridge_reindex_bubbleNode_none`: the new
  sphere at a node is an unmarked bridge once the new mark is forgotten.
* `TreeCurve.gluedCurveHomeomorph_contractBridgeBubbleNodeIso_contractBridgeMap_mk_none`:
  the contracted new sphere goes to the node.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.contractBridge_reindex_bubbleNode`:
  contracting the new sphere keeps stability.
* `SymplecticGeometry.StableCurve.TreeCurve.continuous_crossRatios_addMark`,
  `SymplecticGeometry.StableCurve.TreeCurve.continuous_toFiber`: the cross ratios of the tree with
  the new mark depend continuously on the point, so `toFiber` is continuous.
* `SymplecticGeometry.StableCurve.TreeCurve.fiberHomeomorph_apply`,
  `SymplecticGeometry.StableCurve.TreeCurve.fiberHomeomorph_mark`: the value of `fiberHomeomorph`,
  and its value at a mark.
* `SymplecticGeometry.StableCurve.TreeCurve.proj_fiberHomeomorph`,
  `SymplecticGeometry.StableCurve.TreeCurve.coe_fiberHomeomorph_eq_markSection_iff`: the image of
  a point lies over the point of the tree, and it is on the section of a label only at its mark.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_addMark_contraction`,
  `SymplecticGeometry.StableCurve.TreeCurve.mapsTo_forget_optionMap`,
  `SymplecticGeometry.StableCurve.TreeCurve.forget_fiberHomeomorph`: forgetting marks maps the
  fibre of a stable tree into the fibre of the forgotten tree, and there it is the contraction.
* `SymplecticGeometry.StableCurve.TreeCurve.forget_fiberHomeomorph_of_isStable_reindex`: when the
  remaining marks keep the tree stable, forgetting the others on the fibre does not move a point.
* `SymplecticGeometry.StableCurve.TreeCurve.injOn_forget_of_isStable_reindex`: so forgetting them
  is injective on that fibre.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_addMark_gluedCurveHomeomorph`,
  `SymplecticGeometry.StableCurve.TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph`,
  `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_fiberHomeomorph_symm`:
  `fiberHomeomorph` commutes with isomorphisms of stable trees.
* `SymplecticGeometry.StableCurve.isClosed_nodeLocus`: the node locus is closed.
* `SymplecticGeometry.StableCurve.markSection_notMem_nodeLocus`: the sections of the marks avoid
  the node locus.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_addMark_mem_nodeLocus_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.fiberHomeomorph_symm_mem_nodeSet_iff`: the new mark at a
  point of the glued curve of a stable tree is in the node locus exactly at a node, so the node
  locus meets the fibre in the image of the nodes.
* `SymplecticGeometry.StableCurve.TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff`: the image of a
  point under `fiberHomeomorph` is in the node locus exactly when the point is a node.
* `SymplecticGeometry.StableCurve.TreeCurve.not_isStable_reindex_some_addMark`,
  `SymplecticGeometry.StableCurve.notMem_nodeLocus_of_mem_reindexStableLocus`: forgetting the new
  mark at a node leaves an unmarked bridge, so a point of the universal curve whose stable trees
  stay stable with the new mark forgotten is off the node locus.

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
  simp only [reindex_withMarking, Marking.reindex_some_optionElim]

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

/-- **The cross ratio of three marks with the new mark.** If the marks of three labels `t`
project onto a component `v` of `C` at pairwise distinct points, the cross ratio of the quadruple
`some (t 0), some (t 1), some (t 2), none` in `C.addMark x` is the cross ratio of these three
projections with the projection of `x` onto `v`. -/
theorem crossRatios_addMark_snocNone (x : GluedCurve C.data) {v : C.V} {t : Fin 3 ↪ L}
    (ht : Function.Injective fun k ↦ C.pointToward v (t k)) :
    (C.addMark x).crossRatios t.snocNone =
      OnePoint.crossRatio (C.pointToward v (t 0)) (C.pointToward v (t 1)) (C.pointToward v (t 2))
        (C.pointTowardPoint v x) := by
  have ht' := Fin.injective_three_iff.1 ht
  have hinj : InjOn (fun m ↦ (t.snocNone m).elim (C.pointTowardPoint v x) (C.pointToward v))
      {3}ᶜ :=
    Fin.injOn_compl_singleton_three_iff.2 (by simpa using ht')
  rw [C.crossRatios_addMark x hinj, OnePoint.crossRatioExtend_of_pairwise_ne] <;>
    simp [ht']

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

/-- **Forgetting the new mark on the space of stable curves.** For a stable tree `C`, the
projection `proj` that forgets the label `none` sends the point of `C.addMark x` to the point
of `C`. -/
theorem proj_toModuli_addMark (hC : C.IsStable) (x : GluedCurve C.data) :
    proj (C.three_le_card_of_isStable hC) ((C.addMark x).toModuli (hC.addMark x)) =
      C.toModuli hC := by
  ext q
  rw [proj_apply, coe_toModuli, coe_toModuli, crossRatios_addMark_some]

/-- **Forgetting the new mark after stabilizing.** For a tree of spheres `C`, not necessarily
stable, and a point `x` of its glued curve, `proj` sends the point of the stabilization of
`C.addMark x` to the point of the stabilization of `C`: both have the cross ratios of `C` on the
old labels. -/
theorem proj_toModuli_stabilize_addMark (h : 3 ≤ Fintype.card L) (x : GluedCurve C.data) :
    proj h ((C.addMark x).stabilize.toModuli
      (isStable_stabilize (Fintype.le_card_option_of_le_card h) _)) =
      C.stabilize.toModuli (isStable_stabilize h _) := by
  ext q
  rw [proj_apply, coe_toModuli, coe_toModuli, crossRatios_stabilize, crossRatios_addMark_some,
    crossRatios_stabilize]

/-! ### The map from the glued curve to the fibre of `proj` -/

/-- **The point of the glued curve is determined by the cross ratios of the tree with the new
mark.** For a stable tree of spheres `C`, if the trees `C.addMark x` and `C.addMark y` with the
new mark at `x` and at `y` have the same cross ratios, then `x = y`. -/
theorem eq_of_crossRatios_addMark_eq (hC : C.IsStable) {x y : GluedCurve C.data}
    (hxy : (C.addMark x).crossRatios = (C.addMark y).crossRatios) : x = y := by
  refine C.eq_of_forall_pointTowardPoint_eq fun v ↦ ?_
  -- Three labels whose marks project onto `v` at pairwise distinct points, followed by the new
  -- mark, have the cross ratio of their projections onto `v` with that of the point.
  obtain ⟨q, hq⟩ := exists_embedding_injective_pointToward hC v
  have h := congrFun hxy q.snocNone
  rw [C.crossRatios_addMark_snocNone _ hq, C.crossRatios_addMark_snocNone _ hq] at h
  exact (OnePoint.crossRatio_bijective (Fin.injective_three_iff.1 hq)).injective h

/-- **The map from the glued curve of a stable tree to its fibre of `proj`.** For a stable tree
of spheres `C`, it sends a point `x` of the glued curve to the point of the space of stable curves
of the tree `C.addMark x` with the new mark at `x`; this point lies over the point of `C`
(`proj_toModuli_addMark`). It is injective (`toFiber_injective`). -/
def toFiber (hC : C.IsStable) (x : GluedCurve C.data) :
    proj (C.three_le_card_of_isStable hC) ⁻¹' {C.toModuli hC} :=
  ⟨(C.addMark x).toModuli (hC.addMark x), proj_toModuli_addMark hC x⟩

/-- The value of `toFiber`: the point of the tree with the new mark at `x`. -/
@[simp]
theorem coe_toFiber (hC : C.IsStable) (x : GluedCurve C.data) :
    (toFiber hC x : Moduli (Option L)) = (C.addMark x).toModuli (hC.addMark x) :=
  (rfl)

/-- **The map from the glued curve of a stable tree to its fibre of `proj` is injective.** -/
theorem toFiber_injective (hC : C.IsStable) :
    Function.Injective (toFiber hC) := fun x y hxy ↦ by
  refine eq_of_crossRatios_addMark_eq hC ?_
  rw [← coe_toModuli _ (hC.addMark x), ← coe_toModuli _ (hC.addMark y), ← coe_toFiber hC,
    ← coe_toFiber hC, hxy]

/-! ### Surjectivity of the map to the fibre -/

omit [Fintype L] in
/-- **The new mark at the image under an isomorphism.** For an isomorphism `f` of trees of
spheres from `C` to `C'` and a point `x` of the glued curve of `C`, the tree `C'` with the new
mark at the image of `x` has the cross ratios of `C.addMark x`: on each component, `f` moves the
projections of `x` and of the marks by one Möbius transformation. -/
theorem crossRatios_addMark_gluedCurveHomeomorph {C' : TreeCurve L} (f : C.Iso C')
    (x : GluedCurve C.data) :
    (C'.addMark (f.toIso.gluedCurveHomeomorph x)).crossRatios = (C.addMark x).crossRatios := by
  funext q
  by_cases hn : ∃ k, q k = none
  · obtain ⟨k, hk⟩ := hn
    obtain ⟨v, hv⟩ := C.exists_injOn_compl_pointTowardPoint hk
    specialize hv x
    -- `f` acts on `v` by a Möbius transformation.
    obtain ⟨g, hg⟩ := (f.toIso.componentDiffeomorph v).exists_coe_eq_smul (by simp)
    have hP : (fun m ↦ (q m).elim
        (C'.pointTowardPoint (f.toIso.vertexEquiv v) (f.toIso.gluedCurveHomeomorph x))
        (C'.pointToward (f.toIso.vertexEquiv v))) =
        fun m ↦ Matrix.ProjGenLinGroup.mk g • (q m).elim (C.pointTowardPoint v x)
          (C.pointToward v) := by
      funext m
      rcases q m with _ | i
      · rw [Option.elim_none, Option.elim_none, f.pointTowardPoint_vertexEquiv, hg]
        simp
      · rw [Option.elim_some, Option.elim_some, f.pointToward_vertexEquiv, hg]
        simp
    have hinj' := (MulAction.injective (Matrix.ProjGenLinGroup.mk g)).comp_injOn hv
    rw [Function.comp_def, ← hP] at hinj'
    rw [crossRatios_addMark C' _ hinj', hP, OnePoint.crossRatioExtend_smul,
      crossRatios_addMark C x hv]
  · push Not at hn
    obtain ⟨q', rfl⟩ := q.exists_eq_trans_some_of_ne_none hn
    rw [crossRatios_addMark_some, crossRatios_addMark_some, crossRatios_eq_of_iso f]

omit [Fintype L] in
/-- **The new mark at the image of a mark under the contraction.** Let `D` be a tree of spheres
with labels `Option L`, and `e` an isomorphism to `C` from the tree obtained by forgetting the
mark `none` of `D`. Put the new mark on `C` at the point `x` to which `e` carries the image of
the mark `none` of `D` under the contraction. Then `C.addMark x` has the cross ratios of `D`. -/
theorem crossRatios_addMark_gluedCurveHomeomorph_contraction
    {D : TreeCurve (Option L)} (e : (D.forget Function.Embedding.some).Iso C) :
    (C.addMark (e.toIso.gluedCurveHomeomorph (D.contraction Function.Embedding.some
      (Quotient.mk _ (D.marking.point none))))).crossRatios = D.crossRatios := by
  funext q
  -- A position `k` away from which the labels of `q` are old labels.
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, ∀ j : Fin 3, q (k.succAbove j) ≠ none := by
    by_cases hn : ∃ k, q k = none
    · obtain ⟨k, hk⟩ := hn
      exact ⟨k, fun j h ↦ k.succAbove_ne j (q.injective (h.trans hk.symm))⟩
    · exact ⟨0, fun j h ↦ hn ⟨_, h⟩⟩
  obtain ⟨q', hq'⟩ := q.exists_apply_eq_some_of_ne_none Fin.succAbove_right_injective hk
  -- A component `u` of `D` on which these three labels project to pairwise distinct points.
  obtain ⟨u, hu⟩ := D.exists_injective_pointToward (q'.trans Function.Embedding.some)
  have hinj : InjOn (fun m ↦ D.pointToward u (q m)) {k}ᶜ := fun m hm n hn hmn ↦ by
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (mem_compl_singleton_iff.1 hm)
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (mem_compl_singleton_iff.1 hn)
    simp only [hq'] at hmn
    rw [hu hmn]
  -- It is not contracted, so it is a component `w` of the forgotten tree, in coordinates.
  obtain ⟨w, hw⟩ := (not_isContractedBy_iff Function.Embedding.some).1 fun hc ↦
    not_exists_injective_pointToward_of_isContractedBy _ hc ⟨q', hu⟩
  rw [crossRatios_addMark_gluedCurveHomeomorph]
  -- On `w`, the projections of the image of the mark `none` and of the old marks are those on `u`.
  have hP : (fun m ↦ (q m).elim
      ((D.forget Function.Embedding.some).pointTowardPoint w
        (D.contraction Function.Embedding.some (Quotient.mk _ (D.marking.point none))))
      ((D.forget Function.Embedding.some).pointToward w)) =
      fun m ↦ D.pointToward u (q m) := by
    funext m
    rcases q m with _ | i
    · rw [Option.elim_none, pointTowardPoint_forget_of_contraction_mk_eq _ hw,
        pointTowardPoint_mk_marking_point]
    · rw [Option.elim_some, pointToward_forget_of_contraction_mk_eq _ hw,
        Function.Embedding.some_apply]
  rw [crossRatios_addMark _ _ (by rwa [hP]), hP, crossRatios_eq_crossRatioExtend hinj]

/-- **The map from the glued curve of a stable tree to its fibre of `proj` is surjective.** A
point of the fibre is the point of a stable tree `D` with labels `Option L`; the tree obtained
by forgetting the mark `none` of `D` is isomorphic to `C`, and `toFiber` sends the point to which
this isomorphism carries the image of the mark `none` under the contraction to the point of `D`
(`crossRatios_addMark_gluedCurveHomeomorph_contraction`). -/
theorem toFiber_surjective (hC : C.IsStable) : Function.Surjective (toFiber hC) := by
  have h := C.three_le_card_of_isStable hC
  rintro ⟨w, hw⟩
  obtain ⟨D, -, hDw⟩ := exists_crossRatios_eq w.property
  have hf : (D.forget Function.Embedding.some).crossRatios = C.crossRatios := by
    funext q
    rw [crossRatios_forget, hDw, ← proj_apply h, hw, coe_toModuli]
  obtain ⟨e⟩ := (nonempty_iso_iff_crossRatios_eq (D.isStable_forget _ h) hC).2 hf
  refine ⟨e.toIso.gluedCurveHomeomorph (D.contraction Function.Embedding.some
    (Quotient.mk _ (D.marking.point none))), Subtype.ext (Subtype.ext ?_)⟩
  rw [coe_toFiber, coe_toModuli, crossRatios_addMark_gluedCurveHomeomorph_contraction, hDw]

/-- **The map from the glued curve of a stable tree to its fibre of `proj` is bijective.** -/
theorem toFiber_bijective (hC : C.IsStable) : Function.Bijective (toFiber hC) :=
  ⟨toFiber_injective hC, toFiber_surjective hC⟩

/-- **Every point of the fibre of `proj` over a stable tree is given by a new mark.** If `w` lies
over the point of a stable tree of spheres `C`, then `w` is the point of `C.addMark x` for some
point `x` of the glued curve of `C`. -/
theorem exists_toModuli_addMark_eq (hC : C.IsStable) {h : 3 ≤ Fintype.card L}
    {w : Moduli (Option L)} (hw : proj h w = C.toModuli hC) :
    ∃ x : GluedCurve C.data, (C.addMark x).toModuli (hC.addMark x) = w :=
  let ⟨x, hx⟩ := toFiber_surjective hC ⟨w, hw⟩
  ⟨x, (coe_toFiber hC x).symm.trans (congrArg Subtype.val hx)⟩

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

/-! ### Forgetting the new mark at a node and contracting the new sphere -/

section ContractBridgeBubbleNode

open scoped Manifold ContDiff

variable (f : C.Flag)

/-- **The new sphere is an unmarked bridge once the new mark is forgotten.** In `C.bubbleNode f`
with the mark `none` forgotten, the only flag points on the new sphere `none` are its points `0`
and `∞`, of the two different nodes `some f` and `none`, and no mark lies on it. -/
theorem isUnmarkedBridge_reindex_bubbleNode_none :
    ((C.bubbleNode f).reindex Function.Embedding.some).marking.IsUnmarkedBridge none :=
  ⟨⟨![(some f, true), (none, false)],
    fun q ↦ C.fst_flagPoint_bubbleNodeData_eq_none_iff f q, Option.some_ne_none f⟩,
    fun l ↦ by
      simp only [marking_point_reindex, Function.Embedding.some_apply, bubbleNodeMarking_point_some,
        toOptionSigma_fst]
      exact Option.some_ne_none _⟩

/-- A node of `C.bubbleNode f` that does not start on the new sphere is a node of `C`. -/
private theorem isSome_of_bubbleNodeData_fst_ne {g : Option C.Flag}
    (h : (C.bubbleNodeData f).fst g ≠ none) : g.isSome :=
  Option.ne_none_iff_isSome.1 fun hg ↦ h (by rw [hg, bubbleNodeData_fst_none])

/-- The nodes of `C.bubbleNode f` on neither side of the new sphere are the nodes of `C` other
than `f`. -/
private def bubbleNodeFlagEquiv :
    {g : Option C.Flag // (C.bubbleNodeData f).fst g ≠ none ∧ (C.bubbleNodeData f).snd g ≠ none} ≃
      {g : C.Flag // g ≠ f} where
  toFun g := ⟨g.val.get (C.isSome_of_bubbleNodeData_fst_ne f g.property.1), fun h ↦
    g.property.2 (by
      rw [← Option.some_get (C.isSome_of_bubbleNodeData_fst_ne f g.property.1), h,
        bubbleNodeData_snd_some_self])⟩
  invFun g := ⟨some g.val, by simp [bubbleNodeData_snd_some_of_ne g.property]⟩
  left_inv g := Subtype.ext (Option.some_get _)
  right_inv g := rfl

open Classical in
/-- The nodes after contracting the new sphere are the nodes of `C`: the new node `none` is `f`. -/
private def contractBridgeBubbleNodeFlagEquiv :
    Option {g : Option C.Flag //
      (C.bubbleNodeData f).fst g ≠ none ∧ (C.bubbleNodeData f).snd g ≠ none} ≃ C.Flag :=
  (Equiv.optionCongr (C.bubbleNodeFlagEquiv f)).trans (Equiv.optionSubtypeNe f)

private theorem contractBridgeBubbleNodeFlagEquiv_none :
    C.contractBridgeBubbleNodeFlagEquiv f none = f :=
  (rfl)

private theorem contractBridgeBubbleNodeFlagEquiv_some (g : C.Flag)
    (hg : (C.bubbleNodeData f).fst (some g) ≠ none ∧ (C.bubbleNodeData f).snd (some g) ≠ none) :
    C.contractBridgeBubbleNodeFlagEquiv f (some ⟨some g, hg⟩) = g :=
  (rfl)

variable {f} {p : Fin 2 → Option C.Flag × Bool}
  (hbridge : ∀ q, (flagPoint ((C.bubbleNode f).reindex Function.Embedding.some).data q).1 =
    none ↔ q = p 0 ∨ q = p 1)
  (hp : (p 0).1 ≠ (p 1).1)
  (hm : ∀ l, (((C.bubbleNode f).reindex Function.Embedding.some).marking.point l).1 ≠ none)

/-- A point off the new sphere, seen as a point of `C`. -/
private theorem sigmaCongr_subtypeNeNone_of_sigmaMap {x : Σ _ : {i : Option C.V //
    i ≠ none}, OnePoint ℂ} {y : Σ _ : C.V, OnePoint ℂ}
    (h : Sigma.map Subtype.val (fun _ ↦ id) x = C.toOptionSigma y) :
    Diffeomorph.sigmaCongr (Equiv.subtypeNeNone C.V)
      (fun _ ↦ Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) x = y := by
  obtain ⟨⟨i, hi⟩, z⟩ := x
  obtain ⟨v, w⟩ := y
  simp only [Sigma.map, id_eq, toOptionSigma_mk, Sigma.mk.injEq, heq_eq_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [Diffeomorph.sigmaCongr_apply, Diffeomorph.coe_refl, id_eq,
    Equiv.subtypeNeNone_mk]

/-- The map of the normalizations matches the nodes. -/
private theorem exists_sigmaCongr_flagPoint_contractBridge_reindex_bubbleNode
    (q : Option {g : Option C.Flag //
      (C.bubbleNodeData f).fst g ≠ none ∧ (C.bubbleNodeData f).snd g ≠ none} × Bool) :
    ∃ b, Diffeomorph.sigmaCongr (Equiv.subtypeNeNone C.V)
      (fun _ ↦ Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞)
        (flagPoint (((C.bubbleNode f).reindex Function.Embedding.some).contractBridge
          hbridge hp hm).data q) =
      flagPoint C.data (C.contractBridgeBubbleNodeFlagEquiv f q.1, b) := by
  obtain ⟨_ | ⟨_ | g, hg⟩, c⟩ := q
  · -- The new node joins the two attaching points of the bridge, the two points of `f`.
    set k : Fin 2 := bif c then 1 else 0
    have hk : (flagPoint (C.bubbleNodeData f) (p k)).1 = none :=
      (hbridge (p k)).2 (by cases c <;> [exact Or.inl rfl; exact Or.inr rfl])
    obtain ⟨b, hb⟩ : ∃ b, flagPoint (C.bubbleNodeData f) ((p k).1, !(p k).2) =
        C.toOptionSigma (flagPoint C.data (f, b)) := by
      rcases (C.fst_flagPoint_bubbleNodeData_eq_none_iff f (p k)).1 hk with hk | hk <;> rw [hk]
      · exact ⟨false, by
          rw [Bool.not_true, flagPoint_false, flagPoint_false, fstPoint_bubbleNodeData_some]⟩
      · exact ⟨true, by
          rw [Bool.not_false, flagPoint_true, flagPoint_true, sndPoint_bubbleNodeData_none]⟩
    refine ⟨b, sigmaCongr_subtypeNeNone_of_sigmaMap C ?_⟩
    -- `rw [data_contractBridge]` fails here: the bridge `none` is elaborated in `Option C.V` and
    -- not in the components of the reindexed tree, which are the same type only by unfolding.
    exact (congrArg _ (flagPoint_contractBridge_none hbridge hp c)).trans
      ((sigmaMap_bridgeAttachPoint hbridge hp k).trans hb)
  · exact absurd (bubbleNodeData_fst_none C f) hg.1
  · -- An old node `g ≠ f` keeps its flag points.
    have hgf : g ≠ f := fun h ↦ hg.2 (by rw [h, bubbleNodeData_snd_some_self])
    refine ⟨c, sigmaCongr_subtypeNeNone_of_sigmaMap C
      ((sigmaMap_flagPoint_contractBridge_some hbridge hp ⟨some g, hg⟩ c).trans ?_)⟩
    exact flagPoint_bubbleNodeData_some_of_ne hgf c

/-- **Contracting the new sphere gives the tree back.** Forget the new mark `none` of
`C.bubbleNode f`, the tree with a new sphere inserted at the node `f`; the new sphere is then an
unmarked bridge (`isUnmarkedBridge_reindex_bubbleNode_none`), and contracting it gives a tree of
spheres isomorphic to `C`. The isomorphism is the identity of each sphere `some v ↦ v`
(`contractBridgeBubbleNodeIso_apply`); it sends the new node `none` to `f` and each old node
`some (some g)` to `g`. -/
def contractBridgeBubbleNodeIso :
    (((C.bubbleNode f).reindex Function.Embedding.some).contractBridge hbridge hp hm).Iso C :=
  Iso.mk' (NodalGluing.Iso.ofMatching (Equiv.subtypeNeNone C.V)
    (fun _ ↦ Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) (C.contractBridgeBubbleNodeFlagEquiv f)
    (C.exists_sigmaCongr_flagPoint_contractBridge_reindex_bubbleNode hbridge hp hm)) fun l ↦ by
      -- `rw` cannot rewrite with these two equations here, for the reason given in the proof
      -- above, so they are applied as terms.
      refine (congrFun (NodalGluing.Iso.coe_toDiffeomorph _) _).symm.trans ?_
      refine (DFunLike.congr_fun (NodalGluing.Iso.toDiffeomorph_ofMatching _) _).trans ?_
      exact sigmaCongr_subtypeNeNone_of_sigmaMap C
        ((Marking.sigmaMap_point_contractBridge hbridge hp _ hm l).trans
          (by rw [marking_point_reindex, Function.Embedding.some_apply, bubbleNode_marking,
            bubbleNodeMarking_point_some]))

/-- The isomorphism `contractBridgeBubbleNodeIso` is the identity of the sphere of each component
`some v`, onto the sphere of `v`. -/
@[simp]
theorem contractBridgeBubbleNodeIso_apply (v : C.V) (z : OnePoint ℂ) :
    contractBridgeBubbleNodeIso C hbridge hp hm ⟨⟨some v, Option.some_ne_none v⟩, z⟩ = ⟨v, z⟩ :=
  ((congrFun (Iso.coe_mk' _ _) _).trans (NodalGluing.Iso.ofMatching_apply _ _)).trans
    (congrArg (Sigma.mk · z) (Equiv.subtypeNeNone_mk v _))

/-- The isomorphism `contractBridgeBubbleNodeIso` sends each component `some v` to `v`. -/
@[simp]
theorem vertexEquiv_contractBridgeBubbleNodeIso (v : C.V) :
    (contractBridgeBubbleNodeIso C hbridge hp hm).toIso.vertexEquiv
      ⟨some v, Option.some_ne_none v⟩ = v :=
  DFunLike.congr_fun ((congrArg NodalGluing.Iso.vertexEquiv (Iso.toIso_mk' _ _)).trans
    (NodalGluing.Iso.vertexEquiv_ofMatching _)) _ |>.trans (Equiv.subtypeNeNone_mk v _)

/-- The isomorphism `contractBridgeBubbleNodeIso` sends the new node `none`, which joins the two
points of `f` once the new sphere is contracted, to `f`. -/
@[simp]
theorem edgeEquiv_contractBridgeBubbleNodeIso_none :
    (contractBridgeBubbleNodeIso C hbridge hp hm).toIso.edgeEquiv none = f :=
  (congrArg (fun e ↦ NodalGluing.Iso.edgeEquiv e none) (Iso.toIso_mk' _ _)).trans
    ((DFunLike.congr_fun (NodalGluing.Iso.edgeEquiv_ofMatching _) none).trans
      (contractBridgeBubbleNodeFlagEquiv_none C f))

/-- The isomorphism `contractBridgeBubbleNodeIso` sends each old node `some (some g)` to `g`. -/
@[simp]
theorem edgeEquiv_contractBridgeBubbleNodeIso_some (g : C.Flag)
    (hg : (C.bubbleNodeData f).fst (some g) ≠ none ∧ (C.bubbleNodeData f).snd (some g) ≠ none) :
    (contractBridgeBubbleNodeIso C hbridge hp hm).toIso.edgeEquiv (some ⟨some g, hg⟩) = g :=
  (congrArg (fun e ↦ NodalGluing.Iso.edgeEquiv e _) (Iso.toIso_mk' _ _)).trans
    ((DFunLike.congr_fun (NodalGluing.Iso.edgeEquiv_ofMatching _) _).trans
      (contractBridgeBubbleNodeFlagEquiv_some C f g hg))

/-- **The contracted new sphere is the node `f`.** The isomorphism `contractBridgeBubbleNodeIso`
sends the image of each point `z` of the new sphere under the contraction of the bridge, the new
node, to the node of `f`. -/
theorem gluedCurveHomeomorph_contractBridgeBubbleNodeIso_contractBridgeMap_mk_none
    (z : OnePoint ℂ) :
    (contractBridgeBubbleNodeIso C hbridge hp hm).toIso.gluedCurveHomeomorph
      (contractBridgeMap ((C.bubbleNode f).reindex Function.Embedding.some).data hbridge hp
        (Quotient.mk _ ⟨none, z⟩)) = nodeOfFlag C.data f :=
  (congrArg _ (contractBridgeMap_mk_of_fst_eq hbridge hp rfl)).trans
    ((NodalGluing.Iso.gluedCurveHomeomorph_nodeOfFlag _ none).trans
      (congrArg _ (edgeEquiv_contractBridgeBubbleNodeIso_none C hbridge hp hm)))

variable {C} in
/-- **Contracting the new sphere keeps stability.** If `C` is stable, so is the tree obtained from
`C.bubbleNode f` by forgetting the new mark and contracting the new sphere, since it is
isomorphic to `C` (`contractBridgeBubbleNodeIso`). -/
theorem IsStable.contractBridge_reindex_bubbleNode [Fintype L] (hC : C.IsStable) :
    (((C.bubbleNode f).reindex Function.Embedding.some).contractBridge hbridge hp hm).IsStable :=
  (contractBridgeBubbleNodeIso C hbridge hp hm).isStable_iff.2 hC

end ContractBridgeBubbleNode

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

/-! ### The image of the new mark at a node -/

section AddMarkNode

variable [DecidableEq L] [Fintype L] {C}

/-- **The contraction sends the new mark to the node.** For a stable tree of spheres `C` and the
node `x` of a flag `f`, the isomorphism `forgetAddMarkIso hC x` carries the image of the mark
`none` under the contraction that forgets it in `C.addMark x` to `x`. -/
theorem gluedCurveHomeomorph_contraction_addMark_nodeOfFlag (hC : C.IsStable) (f : C.Flag) :
    (forgetAddMarkIso hC (nodeOfFlag C.data f)).toIso.gluedCurveHomeomorph
        ((C.addMark (nodeOfFlag C.data f)).contraction Function.Embedding.some
          (Quotient.mk _ ((C.addMark (nodeOfFlag C.data f)).marking.point none))) =
      nodeOfFlag C.data f := by
  -- Any isomorphism to `C` will do, so `C.addMark x` can be replaced by `C.bubbleNode f`.
  suffices h : ∀ (D : TreeCurve (Option L)), D = C.bubbleNode f →
      ∀ e : (D.forget Function.Embedding.some).Iso C,
        e.toIso.gluedCurveHomeomorph (D.contraction Function.Embedding.some
          (Quotient.mk _ (D.marking.point none))) = nodeOfFlag C.data f from
    h _ (addMark_nodeOfFlag C f) _
  rintro D rfl
  have hb := isUnmarkedBridge_reindex_bubbleNode_none C f
  have hs := IsStable.contractBridge_reindex_bubbleNode hb.flagPoint_fst_eq_iff
    hb.fst_flags_zero_ne_fst_flags_one hb.point_fst_ne hC
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((C.bubbleNode f).reindex Function.Embedding.some).V))
  intro e
  -- The new mark is the point `1` of the new sphere `none`.
  rw [bubbleNode_marking, bubbleNodeMarking_point_none, contraction_def]
  -- The stabilization contracts the new sphere and stops. The type of `e` is that of the lemma by
  -- `forget_def`, which cannot be rewritten in it while the goal depends on `e`.
  refine (gluedCurveHomeomorph_stabilizeMap_of_stabilizeAux_eq
    (by rw [hn]; exact stabilizeAux_succ_reindex_bubbleNode f hC hb hs n) hs
    (contractBridgeBubbleNodeIso C _ _ _) e _).trans ?_
  exact gluedCurveHomeomorph_contractBridgeBubbleNodeIso_contractBridgeMap_mk_none C _ _ _ _

/-- **The contraction sends the new mark to the point.** For a stable tree of spheres `C` and a
point `x` of its glued curve, the isomorphism `forgetAddMarkIso hC x` carries the image of the
mark `none` under the contraction that forgets it in `C.addMark x` to `x`. -/
theorem gluedCurveHomeomorph_contraction_addMark (hC : C.IsStable) (x : GluedCurve C.data) :
    (forgetAddMarkIso hC x).toIso.gluedCurveHomeomorph
        ((C.addMark x).contraction Function.Embedding.some
          (Quotient.mk _ ((C.addMark x).marking.point none))) = x := by
  obtain ⟨f, rfl⟩ | ⟨i, rfl⟩ | ⟨v, z, hz, rfl⟩ := C.marking.exists_eq_nodeOfFlag_or x
  · exact gluedCurveHomeomorph_contraction_addMark_nodeOfFlag hC f
  · exact gluedCurveHomeomorph_contraction_addMark_marking_point hC i
  · exact gluedCurveHomeomorph_contraction_addMark_mk_of_notMem hC v z hz

end AddMarkNode

/-! ### The glued curve is homeomorphic to the fibre -/

section FiberHomeomorph

variable [DecidableEq L]

/-- **The cross ratios of the tree with a new mark depend continuously on the point.** For a
quadruple `q` of labels in `Option L`, the cross ratio of `q` in `C.addMark x` is a continuous
function of the point `x` of the glued curve. When `q` avoids the label `none` it does not depend
on `x`. Otherwise it is read on one component `v` of `C`, the same for all `x`, as the extended
cross ratio of the projections onto `v` of the three old marks and of `x`. -/
theorem continuous_crossRatios_addMark (q : Fin 4 ↪ Option L) :
    Continuous fun x : GluedCurve C.data ↦ (C.addMark x).crossRatios q := by
  by_cases hq : ∃ k, q k = none
  · obtain ⟨k, hk⟩ := hq
    -- A component `v` on which the marks of the three old labels project injectively.
    obtain ⟨v, hv⟩ := C.exists_injOn_compl_pointTowardPoint hk
    let g : Fin 4 → OnePoint ℂ := fun m ↦ (q m).elim OnePoint.infty (C.pointToward v)
    have hupd (y : OnePoint ℂ) :
        (fun m ↦ (q m).elim y (C.pointToward v)) = Function.update g k y := by
      funext m
      by_cases hm : m = k
      · rw [hm, hk, Function.update_self, Option.elim_none]
      · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp fun h ↦ hm (q.injective (h.trans hk.symm))
        rw [Function.update_of_ne hm, hi, Option.elim_some]
        simp only [g, hi, Option.elim_some]
    have heq : (fun x : GluedCurve C.data ↦ (C.addMark x).crossRatios q) =
        fun x ↦ OnePoint.crossRatioExtend (Function.update g k (C.pointTowardPoint v x)) :=
      funext fun x ↦ by
        rw [C.crossRatios_addMark x (v := v) (k := k) (hv x), hupd]
    rw [heq]
    -- `g` agrees away from `k` with the points that `hv` gives at any point of the glued curve.
    have hg : InjOn g {k}ᶜ := by
      have h := hv (Quotient.mk _ ⟨Classical.arbitrary C.V, OnePoint.infty⟩)
      rw [hupd] at h
      exact h.congr (Set.eqOn_update_of_notMem (Set.notMem_compl_iff.2 rfl) _).symm
    exact (OnePoint.continuous_crossRatioExtend_update hg).comp (C.continuous_pointTowardPoint v)
  · -- A quadruple of old labels.
    push Not at hq
    obtain ⟨q', rfl⟩ := q.exists_eq_trans_some_of_ne_none hq
    simpa only [crossRatios_addMark_some] using continuous_const

variable [Fintype L] {C}

/-- The map `toFiber` from the glued curve of a stable tree to its fibre of `proj` is
continuous. -/
@[fun_prop]
theorem continuous_toFiber (hC : C.IsStable) : Continuous (toFiber hC) := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun q ↦ ?_))
  simpa only [Function.comp_apply, coe_toFiber, coe_toModuli] using
    C.continuous_crossRatios_addMark q

/-- **The glued curve of a stable tree is homeomorphic to its fibre of `proj`.** For a stable tree
of spheres `C`, the map that sends a point `x` of the glued curve to the point of the tree
`C.addMark x` with a new mark at `x` (`fiberHomeomorph_apply`) is a homeomorphism onto the fibre
of `proj` over the point of `C`: it is a continuous bijection (`continuous_toFiber`,
`toFiber_bijective`), the glued curve is compact, and the fibre is Hausdorff. -/
def fiberHomeomorph (hC : C.IsStable) :
    GluedCurve C.data ≃ₜ proj (C.three_le_card_of_isStable hC) ⁻¹' {C.toModuli hC} :=
  (continuous_toFiber hC).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (toFiber_bijective hC))

-- Not `@[simp]`, so that `proj_fiberHomeomorph` can be: once `fiberHomeomorph hC x` is unfolded,
-- `hC` occurs only in proofs, from which `simp` cannot recover it to rewrite with
-- `proj_toModuli_addMark`.
/-- The value of `fiberHomeomorph` at `x` is `toFiber hC x`, the point of the tree `C.addMark x`
with a new mark at `x` (`coe_toFiber`). -/
theorem fiberHomeomorph_apply (hC : C.IsStable) (x : GluedCurve C.data) :
    fiberHomeomorph hC x = toFiber hC x :=
  (rfl)

/-- **Marks go to the mark sections.** For a stable tree of spheres `C`, `fiberHomeomorph` sends
the mark of a label `i` to the value at the point of `C` of the section `markSection i` of the
universal curve. -/
theorem fiberHomeomorph_mark (hC : C.IsStable) (i : L) :
    (fiberHomeomorph hC (Quotient.mk _ (C.marking.point i)) : Moduli (Option L)) =
      markSection i (C.toModuli hC) := by
  ext q
  rw [fiberHomeomorph_apply, coe_toFiber, coe_toModuli]
  by_cases hq : ∃ k, q k = none
  · obtain ⟨k, hk⟩ := hq
    -- On a component `v` where the marks of the three old labels project injectively, the new
    -- mark projects as the mark of `i`.
    obtain ⟨v, hv⟩ := C.exists_injOn_compl_pointTowardPoint hk
    specialize hv (Quotient.mk _ (C.marking.point i))
    have he : (fun m ↦ (q m).elim (C.pointTowardPoint v (Quotient.mk _ (C.marking.point i)))
        (C.pointToward v)) = fun m ↦ C.pointToward v ((q m).getD i) := by
      funext m
      rw [pointTowardPoint_mk_marking_point]
      cases q m <;> rfl
    rw [C.crossRatios_addMark _ hv, he]
    rw [he] at hv
    by_cases hinj : Function.Injective fun m ↦ (q m).getD i
    · rw [markSection_apply_of_injective i _ hinj, coe_toModuli]
      exact (crossRatios_eq_crossRatioExtend (q := ⟨_, hinj⟩) hv).symm
    · obtain ⟨a, b, ha, hb⟩ := q.exists_eq_none_eq_some_of_not_injective_getD hinj
      have hab : a ≠ b := fun h ↦ by simp [h, hb] at ha
      rw [markSection_apply_of_eq_none_of_eq_some i _ ha hb]
      obtain rfl : a = k := q.injective (ha.trans hk.symm)
      exact OnePoint.crossRatioExtend_eq_crossRatioOfPair hab (by simp [ha, hb]) hv
  · -- A quadruple of old labels.
    push Not at hq
    obtain ⟨q', rfl⟩ := q.exists_eq_trans_some_of_ne_none hq
    rw [crossRatios_addMark_some, markSection_apply_of_injective i _ (by simpa using q'.injective),
      coe_toModuli]
    congr

/-- **`fiberHomeomorph` lands in the fibre.** For a stable tree of spheres `C`, `proj` sends the
image under `fiberHomeomorph` of each point of the glued curve to the point of `C`. -/
@[simp]
theorem proj_fiberHomeomorph (hC : C.IsStable) (x : GluedCurve C.data) :
    proj (C.three_le_card_of_isStable hC) (fiberHomeomorph hC x) = C.toModuli hC :=
  (fiberHomeomorph hC x).property

/-- **Only the mark of `i` goes to the section of `i`.** For a stable tree of spheres `C`, the
image under `fiberHomeomorph` of a point `x` of the glued curve is the value of `markSection i` at
the point of `C` exactly when `x` is the mark of `i`. -/
theorem coe_fiberHomeomorph_eq_markSection_iff (hC : C.IsStable) (x : GluedCurve C.data)
    (i : L) :
    (fiberHomeomorph hC x : Moduli (Option L)) = markSection i (C.toModuli hC) ↔
      x = Quotient.mk _ (C.marking.point i) := by
  rw [← fiberHomeomorph_mark hC, Subtype.val_inj, (fiberHomeomorph hC).injective.eq_iff]

end FiberHomeomorph

/-! ### Forgetting marks and isomorphisms on the fibres -/

section ForgetFiber

variable [DecidableEq L]

/-- **The new mark under the contraction.** For an embedding of labels `e : L' ↪ L` and a point
`x` of the glued curve of a tree of spheres `C`, the tree `C.forget e` with the new mark at the
image of `x` under the contraction has the cross ratios of `C.addMark x` on the remaining labels,
read through `e.optionMap`. On a quadruple with the new label, three old labels project onto some
component of `C` at pairwise distinct points; that component is not contracted, and it keeps the
projections of `x` and of the marks. -/
theorem crossRatios_addMark_contraction {L' : Type*} [DecidableEq L'] (e : L' ↪ L)
    (x : GluedCurve C.data) (q : Fin 4 ↪ Option L') :
    ((C.forget e).addMark (C.contraction e x)).crossRatios q =
      (C.addMark x).crossRatios (q.trans e.optionMap) := by
  by_cases hn : ∃ k, q k = none
  · obtain ⟨k, hk⟩ := hn
    obtain ⟨q', hq'⟩ := q.exists_apply_eq_some_of_ne_none Fin.succAbove_right_injective
      fun j h ↦ k.succAbove_ne j (q.injective (h.trans hk.symm))
    -- A component `u` of `C` on which these three labels project to pairwise distinct points.
    obtain ⟨u, hu⟩ := C.exists_injective_pointToward (q'.trans e)
    -- It is not contracted, so it is a component `w` of the forgotten tree, in coordinates.
    obtain ⟨w, hw⟩ := (not_isContractedBy_iff e).1 fun hc ↦
      not_exists_injective_pointToward_of_isContractedBy e hc ⟨q', hu⟩
    have hP : (fun m ↦ (q m).elim ((C.forget e).pointTowardPoint w (C.contraction e x))
        ((C.forget e).pointToward w)) =
        fun m ↦ ((q.trans e.optionMap) m).elim (C.pointTowardPoint u x) (C.pointToward u) := by
      funext m
      rw [Function.Embedding.trans_apply]
      rcases q m with _ | i
      · simp [pointTowardPoint_forget_of_contraction_mk_eq e hw]
      · simp [pointToward_forget_of_contraction_mk_eq e hw]
    have hinj : InjOn (fun m ↦ ((q.trans e.optionMap) m).elim (C.pointTowardPoint u x)
        (C.pointToward u)) {k}ᶜ := fun m hm n hn hmn ↦ by
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (mem_compl_singleton_iff.1 hm)
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (mem_compl_singleton_iff.1 hn)
      simp only [Function.Embedding.trans_apply, hq', Function.Embedding.optionMap_apply,
        Option.map_some, Option.elim_some] at hmn
      rw [hu hmn]
    rw [crossRatios_addMark _ _ (by rwa [hP]), hP, crossRatios_addMark _ _ hinj]
  · push Not at hn
    obtain ⟨q', rfl⟩ := q.exists_eq_trans_some_of_ne_none hn
    rw [crossRatios_addMark_some, Function.Embedding.trans_assoc,
      Function.Embedding.some_trans_optionMap, ← Function.Embedding.trans_assoc,
      crossRatios_addMark_some, crossRatios_forget]

variable [Fintype L] {C}

omit [DecidableEq L] in
/-- **Forgetting marks maps fibres to fibres.** For a stable tree of spheres `C` and an embedding
of labels `e : L' ↪ L`, forgetting along `e.optionMap` on the universal curve maps the fibre of
`proj` over the point of `C` into the fibre over the point of `C.forget e`. -/
theorem mapsTo_forget_optionMap {L' : Type*} [Fintype L'] (e : L' ↪ L) (hC : C.IsStable)
    (h : 3 ≤ Fintype.card L') :
    MapsTo (StableCurve.forget e.optionMap (Fintype.le_card_option_of_le_card h))
      (proj (C.three_le_card_of_isStable hC) ⁻¹' {C.toModuli hC})
      (proj h ⁻¹' {(C.forget e).toModuli (C.isStable_forget e h)}) := fun w hw ↦ by
  rw [mem_preimage, mem_singleton_iff] at hw ⊢
  rw [proj_forget_optionMap e h (C.three_le_card_of_isStable hC), hw, toModuli_forget]

/-- **Forgetting marks on the fibre is the contraction.** For a stable tree of spheres `C` and an
embedding of labels `e : L' ↪ L` with at least three labels in `L'`, forgetting along
`e.optionMap` sends the image under `fiberHomeomorph` of a point `x` of the glued curve of `C` to
the image under `fiberHomeomorph` of `C.contraction e x`. So on the fibres of `proj`, which it
maps into each other (`mapsTo_forget_optionMap`), forgetting marks is the contraction read
through `fiberHomeomorph` on both sides. -/
theorem forget_fiberHomeomorph {L' : Type*} [DecidableEq L'] [Fintype L'] (e : L' ↪ L)
    (hC : C.IsStable) (h : 3 ≤ Fintype.card L') (x : GluedCurve C.data) :
    StableCurve.forget e.optionMap (Fintype.le_card_option_of_le_card h) (fiberHomeomorph hC x) =
      fiberHomeomorph (C.isStable_forget e h) (C.contraction e x) := by
  ext q
  rw [forget_apply, fiberHomeomorph_apply, fiberHomeomorph_apply, coe_toFiber, coe_toFiber,
    coe_toModuli, coe_toModuli, crossRatios_addMark_contraction]

/-- **Forgetting marks that stability does not need.** For a stable tree of spheres `C` and an
embedding of labels `e : L' ↪ L` such that `C` with only the marks of the labels of `L'` is still
stable, forgetting along `e.optionMap` sends the image under `fiberHomeomorph` of `C` of a point
`x` of its glued curve to the image of `x` under `fiberHomeomorph` of `C.reindex e`: the
stabilization takes no step (`stabilize_stabilizeMap_of_isStable`), so the contraction of
`forget_fiberHomeomorph` is the identity. -/
theorem forget_fiberHomeomorph_of_isStable_reindex {L' : Type*} [DecidableEq L'] [Fintype L']
    (e : L' ↪ L) (hC : C.IsStable) (h : (C.reindex e).IsStable) (x : GluedCurve C.data) :
    StableCurve.forget e.optionMap
        (Fintype.le_card_option_of_le_card ((C.reindex e).three_le_card_of_isStable h))
        (fiberHomeomorph hC x) = fiberHomeomorph h x := by
  rw [forget_fiberHomeomorph e hC ((C.reindex e).three_le_card_of_isStable h), contraction_def]
  exact stabilize_stabilizeMap_of_isStable h (motive := fun C' f ↦ ∀ hs : C'.IsStable,
    (fiberHomeomorph hs (f x) : Moduli (Option L')) = fiberHomeomorph h x) (fun _ ↦ rfl) _

omit [DecidableEq L] in
/-- **Forgetting marks that stability does not need is injective on the fibre.** For a stable
tree of spheres `C` and an embedding of labels `e : L' ↪ L` such that `C` with only the marks of
the labels of `L'` is still stable, forgetting along `e.optionMap` is injective on the fibre of
`proj` over the point of `C`: read through `fiberHomeomorph` on both sides, it is the identity of
the glued curve (`forget_fiberHomeomorph_of_isStable_reindex`). -/
theorem injOn_forget_of_isStable_reindex {L' : Type*} [Fintype L']
    (e : L' ↪ L) (hC : C.IsStable) (h : (C.reindex e).IsStable) :
    Set.InjOn
      (StableCurve.forget e.optionMap
        (Fintype.le_card_option_of_le_card ((C.reindex e).three_le_card_of_isStable h)))
      (proj (C.three_le_card_of_isStable hC) ⁻¹' {C.toModuli hC}) := by
  classical
  have h₃ := C.three_le_card_of_isStable hC
  intro w hw w' hw' hww'
  obtain ⟨x, hx⟩ := (fiberHomeomorph hC).surjective ⟨w, hw⟩
  obtain ⟨x', hx'⟩ := (fiberHomeomorph hC).surjective ⟨w', hw'⟩
  have hw₁ := forget_fiberHomeomorph_of_isStable_reindex e hC h x
  have hw₂ := forget_fiberHomeomorph_of_isStable_reindex e hC h x'
  rw [hx] at hw₁
  rw [hx'] at hw₂
  have : x = x' := (fiberHomeomorph h).injective (Subtype.ext (hw₁.symm.trans (hww'.trans hw₂)))
  rw [← Subtype.mk.injEq (p := (· ∈ proj h₃ ⁻¹' {C.toModuli hC})) w hw w' hw', ← hx, ← hx', this]

/-- **`fiberHomeomorph` commutes with isomorphisms.** For an isomorphism `f` between stable trees
of spheres `C` and `C'`, which have the same point (`toModuli_eq_of_iso`) and hence the same
fibre of `proj`, `fiberHomeomorph` of `C'` at the image under `f` of a point `x` of the glued
curve of `C` is `fiberHomeomorph` of `C` at `x`. -/
theorem coe_fiberHomeomorph_gluedCurveHomeomorph {C' : TreeCurve L} (f : C.Iso C')
    (hC : C.IsStable) (hC' : C'.IsStable) (x : GluedCurve C.data) :
    (fiberHomeomorph hC' (f.toIso.gluedCurveHomeomorph x) : Moduli (Option L)) =
      fiberHomeomorph hC x := by
  ext q
  rw [fiberHomeomorph_apply, fiberHomeomorph_apply, coe_toFiber, coe_toFiber, coe_toModuli,
    coe_toModuli, crossRatios_addMark_gluedCurveHomeomorph]

/-- **The inverse of `fiberHomeomorph` commutes with isomorphisms.** For an isomorphism `f`
between stable trees of spheres `C` and `C'` and a point `w` of the fibre of `proj` over their
common point, the map of glued curves of `f` sends the point of the glued curve of `C` that
`fiberHomeomorph` sends to `w` to the point of the glued curve of `C'` that it sends to `w`. -/
theorem gluedCurveHomeomorph_fiberHomeomorph_symm {C' : TreeCurve L} (f : C.Iso C')
    (hC : C.IsStable) (hC' : C'.IsStable) {h : 3 ≤ Fintype.card L} {w : Moduli (Option L)}
    (hw : proj h w = C.toModuli hC) (hw' : proj h w = C'.toModuli hC') :
    f.toIso.gluedCurveHomeomorph ((fiberHomeomorph hC).symm ⟨w, hw⟩) =
      (fiberHomeomorph hC').symm ⟨w, hw'⟩ := by
  refine (fiberHomeomorph hC').injective (Subtype.ext ?_)
  rw [coe_fiberHomeomorph_gluedCurveHomeomorph f hC hC', Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]

end ForgetFiber

end TreeCurve

/-! ### The node locus of the universal curve -/

section NodeLocus

variable {L : Type*} [Fintype L]

variable (L) in
/-- **The node locus of the universal curve.** The set of points `w` of `Moduli (Option L)` for
which the labels split into a set `A` and its complement, each with at least two elements, such
that the cross ratio of `w` at every quadruple `(none, some b, some a, some a')` with `a`, `a'` on
one side and `b` on the other is `∞`. In terms of stable trees, these are the points whose tree
carries the mark `none` on a component with no other mark and two nodes: the fibre over the point
of a stable tree `C` meets it in the image of the nodes of `C`
(`TreeCurve.fiberHomeomorph_symm_mem_nodeSet_iff`). -/
def nodeLocus : Set (Moduli (Option L)) :=
  {w : Moduli (Option L) | ∃ A : Set L, (∃ a ∈ A, ∃ a' ∈ A, a ≠ a') ∧ (∃ b ∉ A, ∃ b' ∉ A, b ≠ b') ∧
    ∀ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'), (a' ∈ A ↔ a ∈ A) →
      (b ∈ A ↔ a ∉ A) →
        (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (optionQuad b a a' hba hba' haa') = OnePoint.infty}

theorem nodeLocus_def : nodeLocus L =
    {w : Moduli (Option L) | ∃ A : Set L, (∃ a ∈ A, ∃ a' ∈ A, a ≠ a') ∧
      (∃ b ∉ A, ∃ b' ∉ A, b ≠ b') ∧
      ∀ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'), (a' ∈ A ↔ a ∈ A) →
        (b ∈ A ↔ a ∉ A) →
          (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (optionQuad b a a' hba hba' haa') =
            OnePoint.infty} :=
  (rfl)

theorem mem_nodeLocus_iff {w : Moduli (Option L)} :
    w ∈ nodeLocus L ↔ ∃ A : Set L, (∃ a ∈ A, ∃ a' ∈ A, a ≠ a') ∧ (∃ b ∉ A, ∃ b' ∉ A, b ≠ b') ∧
      ∀ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'), (a' ∈ A ↔ a ∈ A) →
        (b ∈ A ↔ a ∉ A) →
          (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (optionQuad b a a' hba hba' haa') =
            OnePoint.infty :=
  Iff.rfl

/-- **The node locus of the universal curve is closed**: it is a finite union, over the sets of
labels, of sets cut out by conditions `w q = OnePoint.infty` on coordinates. -/
theorem isClosed_nodeLocus : IsClosed (nodeLocus L) := by
  rw [nodeLocus_def, ofPred_exists]
  refine isClosed_iUnion_of_finite fun A ↦ ?_
  simp only [ofPred_and, ofPred_forall]
  refine isClosed_const.inter (isClosed_const.inter ?_)
  repeat refine isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq (Moduli.continuous_coe_apply _) continuous_const

/-- **The sections of the marks avoid the node locus.** For a set `A` of labels as in
`nodeLocus L`, take a second label `a'` on the side of `i` and a label `b` on the other side: the
cross ratio of `markSection i w` at `(none, some b, some i, some a')` is `1`, not `∞`. -/
theorem markSection_notMem_nodeLocus (i : L) (w : Moduli L) : markSection i w ∉ nodeLocus L := by
  intro hmem
  obtain ⟨A, ⟨a₁, ha₁, a₂, ha₂, ha⟩, ⟨b₁, hb₁, b₂, hb₂, hb⟩, hA⟩ := mem_nodeLocus_iff.1 hmem
  -- A label `a'` on the side of `i` other than `i`, and a label `b` on the other side.
  obtain ⟨a', b, hia', ha', hb⟩ :
      ∃ a' b : L, i ≠ a' ∧ (a' ∈ A ↔ i ∈ A) ∧ (b ∈ A ↔ i ∉ A) := by
    by_cases hi : i ∈ A
    · obtain ⟨a', ha'A, hia'⟩ : ∃ a' ∈ A, i ≠ a' := by
        by_cases h : i = a₁
        · exact ⟨a₂, ha₂, h ▸ ha⟩
        · exact ⟨a₁, ha₁, h⟩
      exact ⟨a', b₁, hia', by simp [hi, ha'A], by simp [hi, hb₁]⟩
    · obtain ⟨a', ha'A, hia'⟩ : ∃ a' ∉ A, i ≠ a' := by
        by_cases h : i = b₁
        · exact ⟨b₂, hb₂, h ▸ hb⟩
        · exact ⟨b₁, hb₁, h⟩
      exact ⟨a', a₁, hia', by simp [hi, ha'A], by simp [hi, ha₁]⟩
  have hbi : b ≠ i := by rintro rfl; tauto
  have hba' : b ≠ a' := by rintro rfl; tauto
  have h := hA b i a' hbi hba' hia' ha' hb
  rw [markSection_apply_of_eq_none_of_eq_some i w (a := 0) (b := 2) (by simp) (by simp)] at h
  simp at h

end NodeLocus

namespace TreeCurve

section NodeLocus

variable {L : Type*} {C : TreeCurve L} [Fintype L]

omit [Fintype L] in
/-- **Cross ratios of the node locus from projections onto a component.** On a component `v` of a
tree with labels `Option L`, let the marks of the labels in `A` project to `P₁`, those of the
other labels to `P₂ ≠ P₁`, and the mark `none` to neither. Then the cross ratio at
`(none, some b, some a, some a')` is `∞` whenever `a` and `a'` lie on one side of `A` and `b` on
the other: on `v` the last two points agree and the first three are distinct. -/
theorem crossRatios_optionQuad_eq_infty_of_pointToward {D : TreeCurve (Option L)} {v : D.V}
    {A : Set L} {P₁ P₂ : OnePoint ℂ} (hP : P₁ ≠ P₂) (h₁ : D.pointToward v none ≠ P₁)
    (h₂ : D.pointToward v none ≠ P₂) (hA : ∀ e ∈ A, D.pointToward v (some e) = P₁)
    (hAc : ∀ e ∉ A, D.pointToward v (some e) = P₂) {b a a' : L} (hba : b ≠ a) (hba' : b ≠ a')
    (haa' : a ≠ a') (ha' : a' ∈ A ↔ a ∈ A) (hb : b ∈ A ↔ a ∉ A) :
    D.crossRatios (optionQuad b a a' hba hba' haa') = OnePoint.infty := by
  have hn (e : L) : D.pointToward v none ≠ D.pointToward v (some e) := by
    by_cases he : e ∈ A
    · rw [hA e he]; exact h₁
    · rw [hAc e he]; exact h₂
  have hside : D.pointToward v (some a') = D.pointToward v (some a) ∧
      D.pointToward v (some b) ≠ D.pointToward v (some a) := by
    by_cases haA : a ∈ A
    · rw [hA a haA, hA a' (ha'.2 haA), hAc b fun h ↦ hb.1 h haA]
      exact ⟨rfl, hP.symm⟩
    · rw [hAc a haA, hAc a' (mt ha'.1 haA), hA b (hb.2 haA)]
      exact ⟨rfl, hP⟩
  simp only [crossRatios_eq_infty_iff_of_pairwise_ne (v := v), coe_optionQuad, Matrix.cons_val,
    hn, hside, ne_eq, not_false_eq_true]

/-- **A point of the universal curve read off a component is in the node locus.** For a stable
tree `D` with labels `Option L` and a component `v`, let the marks of the labels in `A` project to
`P₁`, those of the other labels to `P₂ ≠ P₁`, and the mark `none` to neither, with at least two
labels in `A` and two outside it. Then the point of `D` lies in `nodeLocus L`. -/
theorem toModuli_mem_nodeLocus_of_pointToward {D : TreeCurve (Option L)} (hD : D.IsStable)
    {v : D.V} {A : Set L} {P₁ P₂ : OnePoint ℂ} (hP : P₁ ≠ P₂) (h₁ : D.pointToward v none ≠ P₁)
    (h₂ : D.pointToward v none ≠ P₂) (hA : ∀ e ∈ A, D.pointToward v (some e) = P₁)
    (hAc : ∀ e ∉ A, D.pointToward v (some e) = P₂) (hA₂ : ∃ a ∈ A, ∃ a' ∈ A, a ≠ a')
    (hAc₂ : ∃ b ∉ A, ∃ b' ∉ A, b ≠ b') :
    D.toModuli hD ∈ nodeLocus L := by
  refine mem_nodeLocus_iff.2 ⟨A, hA₂, hAc₂, fun b a a' hba hba' haa' ha' hb ↦ ?_⟩
  rw [coe_toModuli]
  exact crossRatios_optionQuad_eq_infty_of_pointToward hP h₁ h₂ hA hAc hba hba' haa' ha' hb

open Classical in
/-- **The new mark at a node lies in the node locus**, with the labels split by the two sides of
the node. -/
private theorem toModuli_bubbleNode_mem_nodeLocus (hC : C.IsStable) (f : C.Flag) :
    (C.bubbleNode f).toModuli (IsStable.bubbleNode C f hC) ∈ nodeLocus L := by
  set A : Set L := {j | C.pointToward (C.data.snd f) j = (sndPoint C.data f).2}
  have hp (j : L) : (C.bubbleNode f).pointToward none (some j) =
      if j ∈ A then ((0 : ℂ) : OnePoint ℂ) else OnePoint.infty :=
    pointToward_bubbleNode_none_some f j
  -- On the new sphere the new mark sits at `1`, the labels of `A` at `0` and the others at `∞`.
  refine toModuli_mem_nodeLocus_of_pointToward _ (v := none) (A := A)
    (P₁ := ((0 : ℂ) : OnePoint ℂ)) (P₂ := OnePoint.infty) (OnePoint.coe_ne_infty _)
    (by rw [pointToward_bubbleNode_none_none]; simp)
    (by rw [pointToward_bubbleNode_none_none]; exact OnePoint.coe_ne_infty _)
    (fun j hj ↦ by rw [hp, ite_eq_left hj]) (fun j hj ↦ by rw [hp, ite_eq_right hj]) ?_ ?_
  · -- Two marks lie beyond the branch `(f, true)`, on the side of `C.data.fst f`.
    obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_crosses hC (f, true)
    rw [serreGraph_src_true] at hi hj
    have hmem {k : L} (hk : (serreGraph C.data).Crosses (C.data.snd f) (C.marking.point k).1
        (f, true)) : k ∈ A :=
      (pointToward_data_snd_eq_sndPoint_iff f k).2 hk
    exact ⟨i, hmem hi, j, hmem hj, hij⟩
  · -- Two marks lie beyond the branch `(f, false)`, on the side of `C.data.snd f`.
    obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_crosses hC (f, false)
    rw [serreGraph_src_false] at hi hj
    have hnmem {k : L} (hk : (serreGraph C.data).Crosses (C.data.fst f) (C.marking.point k).1
        (f, false)) : k ∉ A := by
      intro hkA
      have h := pointToward_bubbleNode_none_some_of_crosses_false hk
      rw [hp, ite_eq_left hkA] at h
      exact OnePoint.coe_ne_infty _ h
    exact ⟨i, hnmem hi, j, hnmem hj, hij⟩

variable [DecidableEq L]

omit [Fintype L] in
/-- **The new mark at a mark does not satisfy the condition of the node locus.** For labels `j`
and `k` other than `i`, the cross ratio of `(none, some j, some i, some k)` in `C.bubbleMark i` is
`1`: on the new component the four marks sit at `1`, `∞`, `0`, `∞`. -/
private theorem crossRatios_bubbleMark_optionQuad {i j k : L} (hji : j ≠ i) (hjk : j ≠ k)
    (hik : i ≠ k) :
    (C.bubbleMark i).crossRatios (optionQuad j i k hji hjk hik) = ((1 : ℂ) : OnePoint ℂ) := by
  have e0 : (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i)
      (optionQuad j i k hji hjk hik 0) = ((1 : ℂ) : OnePoint ℂ) := by
    simp
  have e1 : (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i)
      (optionQuad j i k hji hjk hik 1) = OnePoint.infty := by
    simp [hji]
  have e2 : (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i)
      (optionQuad j i k hji hjk hik 2) = ((0 : ℂ) : OnePoint ℂ) := by
    simp
  have e3 : (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i)
      (optionQuad j i k hji hjk hik 3) = OnePoint.infty := by
    simp [hik.symm]
  exact (crossRatios_eq_one_iff_of_pairwise_ne (by rw [e0, e1]; simp) (by rw [e0, e2]; simp)
    (by rw [e1, e2]; simp)).2 (e3.trans e1.symm)

/-- **The new mark at a point of the glued curve is in the node locus exactly at a node.** For a
stable tree `C` and a point `x` of its glued curve, the point of `C.addMark x` lies in
`nodeLocus L` exactly when `x` is a node. -/
theorem toModuli_addMark_mem_nodeLocus_iff (hC : C.IsStable) (x : GluedCurve C.data) :
    (C.addMark x).toModuli (hC.addMark x) ∈ nodeLocus L ↔ x ∈ nodeSet C.data := by
  rw [mem_nodeLocus_iff, coe_toModuli]
  refine ⟨fun ⟨A, ⟨a₁, ha₁, a₂, ha₂, ha⟩, ⟨b₁, hb₁, b₂, hb₂, hb⟩, H⟩ ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hx
    obtain ⟨f, rfl⟩ | ⟨i, rfl⟩ | ⟨v, z, hz, rfl⟩ := C.marking.exists_eq_nodeOfFlag_or x
    · exact hx ((mem_nodeSet _ _).2 ⟨f, rfl⟩)
    · -- At the mark of `i`: a label `k ≠ i` on the side of `i` and a label `j` on the other side.
      obtain ⟨j, k, hji, hki, hjk, hk, hj⟩ : ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (k ∈ A ↔ i ∈ A) ∧
          (j ∈ A ↔ i ∉ A) := by
        by_cases hi : i ∈ A
        · obtain ⟨k, hk, hki⟩ : ∃ k ∈ A, k ≠ i := by
            by_cases h : a₁ = i
            · exact ⟨a₂, ha₂, fun h' ↦ ha (h.trans h'.symm)⟩
            · exact ⟨a₁, ha₁, h⟩
          exact ⟨b₁, k, fun h ↦ hb₁ (h ▸ hi), hki, fun h ↦ hb₁ (h ▸ hk), by tauto, by tauto⟩
        · obtain ⟨k, hk, hki⟩ : ∃ k ∉ A, k ≠ i := by
            by_cases h : b₁ = i
            · exact ⟨b₂, hb₂, fun h' ↦ hb (h.trans h'.symm)⟩
            · exact ⟨b₁, hb₁, h⟩
          exact ⟨a₁, k, fun h ↦ hi (h ▸ ha₁), hki, fun h ↦ hk (h ▸ ha₁), by tauto, by tauto⟩
      have h := H j i k hji hjk hki.symm hk hj
      rw [addMark_mk_marking_point, crossRatios_bubbleMark_optionQuad] at h
      exact OnePoint.coe_ne_infty _ h
    · -- At a point that is not special: the new mark projects onto `v` away from all marks.
      rw [addMark_mk_of_notMem C v z hz] at H
      have hzp (j : L) : z ≠ C.pointToward v j :=
        fun h ↦ hz (h ▸ C.pointToward_mem_specialPoints v j)
      -- A cross ratio `(none, some b, some c, some c')` read on `v`, with the projections of `b`
      -- and `c`, and of `c` and `c'`, distinct, is not `∞`.
      have key (b c c' : L) (hcc' : c ≠ c') (hc' : c' ∈ A ↔ c ∈ A) (hb : b ∈ A ↔ c ∉ A)
          (hbc : C.pointToward v b ≠ C.pointToward v c)
          (hcp : C.pointToward v c ≠ C.pointToward v c') : False := by
        have h := H b c c' (by rintro rfl; tauto) (by rintro rfl; tauto) hcc' hc' hb
        have h' := (crossRatios_eq_infty_iff_of_pairwise_ne (C := C.markAt v z hz) (v := v)
          (by simpa [pointToward_markAt_none_self, pointToward_markAt_some] using hzp b)
          (by simpa [pointToward_markAt_none_self, pointToward_markAt_some] using hzp c)
          (by simpa [pointToward_markAt_some] using hbc)).1 h
        simp only [coe_optionQuad, Matrix.cons_val, pointToward_markAt_some] at h'
        exact hcp h'.symm
      -- Two of three labels with distinct projections onto `v` lie on the same side of `A`.
      obtain ⟨t, ht⟩ := exists_embedding_injective_pointToward hC v
      obtain ⟨k, l, hkl, hkl'⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun m ↦ t m ∈ A) (by simp)
      replace hkl' : t l ∈ A ↔ t k ∈ A := iff_of_eq hkl'.symm
      have hp : C.pointToward v (t k) ≠ C.pointToward v (t l) := ht.ne hkl
      obtain ⟨b, hb⟩ : ∃ b, b ∈ A ↔ t k ∉ A := by
        by_cases h : t k ∈ A
        · exact ⟨b₁, by tauto⟩
        · exact ⟨a₁, by tauto⟩
      by_cases hbk : C.pointToward v b = C.pointToward v (t k)
      · exact key b (t l) (t k) (t.injective.ne hkl.symm) hkl'.symm (by tauto)
          (fun h ↦ hp (hbk.symm.trans h))
          hp.symm
      · exact key b (t k) (t l) (t.injective.ne hkl) hkl' hb hbk hp
  · obtain ⟨f, rfl⟩ := (mem_nodeSet _ _).1 hx
    have h := toModuli_bubbleNode_mem_nodeLocus hC f
    rw [mem_nodeLocus_iff, coe_toModuli] at h
    rwa [addMark_nodeOfFlag]

/-- **The node locus meets each fibre in the nodes.** For a stable tree of spheres `C`, a point of
the fibre of `proj` over the point of `C` lies in `nodeLocus L` exactly when its preimage under
`fiberHomeomorph` is a node of the glued curve of `C`. -/
theorem fiberHomeomorph_symm_mem_nodeSet_iff (hC : C.IsStable)
    (w : proj (C.three_le_card_of_isStable hC) ⁻¹' {C.toModuli hC}) :
    (fiberHomeomorph hC).symm w ∈ nodeSet C.data ↔ (w : Moduli (Option L)) ∈ nodeLocus L := by
  conv_rhs => rw [← (fiberHomeomorph hC).apply_symm_apply w]
  rw [fiberHomeomorph_apply, coe_toFiber, toModuli_addMark_mem_nodeLocus_iff hC]

/-- **The image of a point is in the node locus exactly at a node.** For a stable tree of spheres
`C`, the image under `fiberHomeomorph` of a point `x` of the glued curve lies in `nodeLocus L`
exactly when `x` is a node. -/
theorem coe_fiberHomeomorph_mem_nodeLocus_iff (hC : C.IsStable) (x : GluedCurve C.data) :
    (fiberHomeomorph hC x : Moduli (Option L)) ∈ nodeLocus L ↔ x ∈ nodeSet C.data := by
  rw [← fiberHomeomorph_symm_mem_nodeSet_iff, Homeomorph.symm_apply_apply]

/-- **Forgetting the new mark at a node does not keep the tree stable.** For a node `x` of the
glued curve of `C`, the tree `C.addMark x` with the mark `none` forgotten is not stable: the new
sphere becomes a bridge with no mark. -/
theorem not_isStable_reindex_some_addMark {x : GluedCurve C.data} (hx : x ∈ nodeSet C.data) :
    ¬ ((C.addMark x).reindex Function.Embedding.some).IsStable := by
  obtain ⟨f, rfl⟩ := (mem_nodeSet _ x).1 hx
  rw [addMark_nodeOfFlag]
  exact fun h ↦ h.not_isUnmarkedBridge none (isUnmarkedBridge_reindex_bubbleNode_none C f)

end NodeLocus

end TreeCurve

section NodeLocus

variable {L : Type*} [Fintype L]

/-- **Where forgetting the moving point keeps the tree stable, the point is not a node.** A point
`w` of the universal curve `Moduli (Option L)` whose stable trees stay stable with the mark `none`
forgotten is not in the node locus. -/
theorem notMem_nodeLocus_of_mem_reindexStableLocus {w : Moduli (Option L)}
    (hw : w ∈ reindexStableLocus (Function.Embedding.some : L ↪ Option L)) :
    w ∉ nodeLocus L := by
  classical
  rw [mem_reindexStableLocus_iff] at hw
  intro hwn
  obtain ⟨C, hC, hCw⟩ := TreeCurve.exists_toModuli_eq w
  have hL : 3 ≤ Fintype.card L := by
    simpa using (C.reindex Function.Embedding.some).three_le_card_of_isStable (hw C hC hCw)
  obtain ⟨D, hD, hDw⟩ := TreeCurve.exists_toModuli_eq (proj hL w)
  obtain ⟨x, hx⟩ := TreeCurve.exists_toModuli_addMark_eq hD hDw.symm
  rw [← hx, TreeCurve.toModuli_addMark_mem_nodeLocus_iff hD] at hwn
  exact TreeCurve.not_isStable_reindex_some_addMark hwn (hw _ _ hx)

end NodeLocus

end SymplecticGeometry.StableCurve

end
