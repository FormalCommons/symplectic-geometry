/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smoothing
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DeleteComponent
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractBridge
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DualGraph
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# Forgetting marks on trees of spheres

Forgetting marked points of a tree of spheres and contracting the components that become
unstable is the map of trees that covers the projection `StableCurve.forget` of the spaces of
cross ratios. This file builds that operation from single steps.

The first step forgets marks and contracts nothing. For an embedding of labels `e : L' ↪ L`,
`C.reindex e` is the tree of spheres `C` with only the marks of the labels in the range of `e`,
the mark of `l` being the mark of `e l` of `C` (Tau Ceti's `TauCeti.NodalGluing.Marking.reindex`).
Its components, nodes and gluing data are those of `C`, so the paths in the tree, and with them
the projections of the remaining marks onto the components, do not change
(`TreeCurve.pointToward_reindex`). Its cross ratios are therefore those of `C` on the
quadruples of remaining labels (`TreeCurve.crossRatios_reindex`). An isomorphism `C ≅ C'` is
one of `C.reindex e ≅ C'.reindex e` (`TreeCurve.Iso.reindex`); conversely, an isomorphism
`C.reindex e ≅ D` carries the marks of `C` to marks on `D` that make it isomorphic to `C`
(`TreeCurve.exists_withMarking_iso_of_iso_reindex`). The curve `C.reindex e` need
not be stable even when `C` is.

The second step contracts a tail: a component `v` with a single node and at most one mark.
`C.contractTail htail hm` is the tree of spheres on the other components, with Tau Ceti's
`TauCeti.NodalGluing.FlagPairData.deleteComponent` as gluing data and
`TauCeti.NodalGluing.Marking.contractTail` as marks; its Serre graph is the subtree on the
components other than the leaf `v`
(`TauCeti.NodalGluing.isTree_serreGraph_deleteComponent_of_tail`).
Tau Ceti's `TauCeti.NodalGluing.contractTailMap` collapses the tail onto the other point of its
node and carries marks to marks (`TreeCurve.contractTailMap_mk_marking_point`).
The paths between the remaining components do not pass through the tail, so the projections onto
them of the points of the glued curve do not change (`TreeCurve.pointTowardPoint_contractTailMap`),
nor those of the marks (`TreeCurve.pointToward_contractTail`), and neither do the cross ratios
(`TreeCurve.crossRatios_contractTail`).

The third step contracts an unmarked bridge: a component `v` with no mark whose only flag points
`p 0` and `p 1` belong to two different nodes. `C.contractBridge hbridge hp hm` is the tree of
spheres on the other components, with Tau Ceti's `TauCeti.NodalGluing.FlagPairData.contractBridge`
as gluing data, in which the two nodes of the bridge give way to one node joining their other
points, and with the marks of `TauCeti.NodalGluing.Marking.contractBridge`, which are those of `C`.
Its Serre graph is the collapse of an edge of the tree
(`TauCeti.NodalGluing.isTree_serreGraph_contractBridge`). Tau Ceti's
`TauCeti.NodalGluing.contractBridgeMap` collapses the bridge onto the new node and carries marks
to marks (`TreeCurve.contractBridgeMap_mk_marking_point`). A path between two remaining
components that went through the bridge now crosses the new node instead, at the same flag points,
so the projections onto them of the points of the glued curve do not change
(`TreeCurve.pointTowardPoint_contractBridgeMap`), nor those of the marks
(`TreeCurve.pointToward_contractBridge`), and neither do the cross ratios
(`TreeCurve.crossRatios_contractBridge`).

A tree of spheres with at least three labels that is not stable always has a component to
contract (`TreeCurve.exists_tail_or_bridge_of_not_isStable`): a tail, attached by a single node,
with at most one mark, or a bridge, attached by two different nodes, with no mark (the predicates
`TauCeti.NodalGluing.Marking.IsContractibleTail` and `TauCeti.NodalGluing.Marking.IsUnmarkedBridge`
of `NodalGluing/Basic.lean`, applied to `C.marking`). This is Tau Ceti's criterion
`TauCeti.DualGraph.isStable_iff_forall_not_isRationalTail_and_not_isRationalBridge` in the
stable range, applied to the dual graph of the curve, whose components all have genus zero.
A choice of the flag points that these two predicates assert to exist
(`Marking.IsContractibleTail.flag`, `Marking.IsUnmarkedBridge.flags`) gives the hypotheses
of `TreeCurve.contractTail` and `TreeCurve.contractBridge`.

Iterating these contractions gives the stabilization. `C.stabilize` contracts a tail with at
most one mark while there is one, and otherwise an unmarked bridge, at most as many times as `C`
has components; since each step removes a component, the result is stable when there are at least
three labels (`TreeCurve.isStable_stabilize`). `C.stabilizeMap` is the composite of the maps of
glued curves of the steps. Forgetting the marks outside the range of `e` is then
`C.forget e = (C.reindex e).stabilize`, with the contraction map
`C.contraction e : GluedCurve C.data → GluedCurve (C.forget e).data`. Properties that each step
keeps pass to the composite by induction along the steps (`TreeCurve.stabilizeAux_induction`):
the contraction is continuous and surjective and carries marks to marks, and the cross ratios of
`C.forget e` are those of `C` on the remaining labels (`TreeCurve.crossRatios_forget`). So the
point of `C.forget e` in the space of stable curves is the image of the point of `C` under
`StableCurve.forget` (`TreeCurve.toModuli_forget`).

The same induction shows what the contraction does to each component `v` of `C`. A step sends the
sphere of the component it removes to one point (Tau Ceti's
`TauCeti.NodalGluing.contractTailMap_mk_of_fst_eq` and
`TauCeti.NodalGluing.contractBridgeMap_mk_of_fst_eq`), and the sphere of every other component
to the sphere of the same component, point by point (`TreeCurve.contractTailMap_mk_of_ne`,
`TreeCurve.contractBridgeMap_mk_of_ne`). So either `C.contraction e` collapses the sphere of `v`
to a point (`TreeCurve.IsContractedBy`), or it sends the point `z` of that sphere to the point `z`
of the sphere of a component `w` of `C.forget e` (`TreeCurve.not_isContractedBy_iff`). The two
cases exclude each other because no node of a tree joins a component to itself, so the sphere of a
component embeds in the glued curve (`TreeCurve.isClosedEmbedding_mk_sigmaMk`); in the second case
the contraction therefore embeds the sphere of `v` onto that of `w`
(`TreeCurve.isClosedEmbedding_contraction_mk`). Two components kept in this way go to different
components (`TreeCurve.eq_of_contraction_mk_eq`). Every component of `C.forget e` arises in this
way (`TreeCurve.exists_contraction_mk_eq`): the contraction map is surjective, the sphere of a
component of `C.forget e` is infinite, and the collapsed components and the other kept components
meet it in finitely many points. So the kept components of `C` are the components of
`C.forget e` (`TreeCurve.forgetComponentEquiv`).

Which components are contracted is read off the projections of the remaining marks. A component
that a step removes, a tail with at most one mark or an unmarked bridge, has at most two special
points (`TauCeti.NodalGluing.Marking.IsContractibleTail.encard_specialPoints_le_two`,
`TauCeti.NodalGluing.Marking.IsUnmarkedBridge.encard_specialPoints_le_two`), while three labels
with pairwise distinct projections give three special points
(`TreeCurve.three_le_encard_specialPoints_of_injective_pointToward`), and the other steps keep
the projections; so no three remaining labels have marks with pairwise distinct projections onto
a contracted component. A component that is not contracted keeps the projections of the points
of the glued curve as a component of `C.forget e`
(`TreeCurve.pointTowardPoint_forget_of_contraction_mk_eq`). Since a point of a glued curve is
determined by its projections, two points of the glued curve of `C` have the same image under the
contraction exactly when they have the same projections onto the kept components
(`TreeCurve.contraction_eq_contraction_iff`). The projections are kept in particular for the marks
(`TreeCurve.pointToward_forget_of_contraction_mk_eq`), and when at least
three labels remain, `C.forget e` is stable, so three labels have pairwise distinct projections
onto it (`TreeCurve.exists_embedding_injective_pointToward`). This gives the criterion
`TreeCurve.isContractedBy_iff_not_exists_injective_pointToward`. With fewer labels it fails,
since some component is never contracted (`TreeCurve.exists_not_isContractedBy`).

A stable tree of spheres has neither a tail with at most one mark nor an unmarked bridge
(`TreeCurve.IsStable.not_isContractibleTail`, `TreeCurve.IsStable.not_isUnmarkedBridge`), since
contracting either would be a stabilization step of its dual graph. Conversely, an unstable tree
with at least three labels has one or the other (`TreeCurve.exists_tail_or_bridge_of_not_isStable`),
so this characterizes stability when there are at least three labels
(`TreeCurve.isStable_iff_forall_not_isContractibleTail_and_not_isUnmarkedBridge`).

So the stabilization takes no step on a stable tree and returns it with the identity map
(`TreeCurve.stabilizeAux_of_isStable`, `TreeCurve.stabilize_of_isStable`); in particular its
map of glued curves is injective (`TreeCurve.injective_stabilizeMap_of_isStable`), and so is the
contraction when `C.reindex e` is stable
(`TreeCurve.injective_contraction_of_isStable_reindex`). An injective contraction collapses no
component, since the sphere of a component embeds in the glued curve
(`TreeCurve.not_isContractedBy_of_injective_contraction`), and conversely, by the fibres of the
contraction, a contraction that collapses no component is injective, whatever the number of
remaining labels (`TreeCurve.injective_contraction_iff_forall_not_isContractedBy`). An
isomorphism out
of the stabilization of a stable tree, applied after its contraction, therefore acts as any
isomorphism out of the tree (`TreeCurve.gluedCurveHomeomorph_stabilizeMap_of_isStable`). This is
a case of `TreeCurve.gluedCurveHomeomorph_stabilizeMap_of_stabilizeAux_eq`: when the steps of
the stabilization are known and end at a stable tree, the contraction followed by an isomorphism
acts as the map of the steps followed by any isomorphism out of that tree. So `C.forget e` is
`C.reindex e` whenever `C.reindex e` is stable
(`TreeCurve.forget_eq_reindex_of_isStable_reindex`). When `C` is stable
and `e` is surjective, `C.reindex e` is stable too, so `C.forget e` is `C.reindex e`
(`TreeCurve.forget_eq_reindex_of_surjective`), its contraction is injective, and no component
of `C` is contracted (`TreeCurve.not_isContractedBy_of_surjective`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.reindex`: a tree of spheres with the marks outside the
  range of an embedding of labels forgotten.
* `SymplecticGeometry.StableCurve.TreeCurve.contractTail`: a tree of spheres with a tail
  contracted.
* `SymplecticGeometry.StableCurve.TreeCurve.contractBridge`: a tree of spheres with an unmarked
  bridge contracted.
* `SymplecticGeometry.StableCurve.TreeCurve.contractTailOf`,
  `SymplecticGeometry.StableCurve.TreeCurve.contractBridgeOf`: these two contractions at the flag
  points chosen by `Marking.IsContractibleTail` and `Marking.IsUnmarkedBridge`.
* `SymplecticGeometry.StableCurve.TreeCurve.stabilize`,
  `SymplecticGeometry.StableCurve.TreeCurve.stabilizeMap`: the stabilization of a tree of spheres,
  by contracting tails and unmarked bridges, and the map of glued curves that contracts them.
* `SymplecticGeometry.StableCurve.TreeCurve.forget`: a tree of spheres with the marks outside the
  range of an embedding of labels forgotten, then stabilized.
* `SymplecticGeometry.StableCurve.TreeCurve.contraction`: the map of glued curves from a tree of
  spheres to the tree with marks forgotten that contracts the components made unstable.
* `SymplecticGeometry.StableCurve.TreeCurve.IsContractedBy`: a component whose sphere the
  contraction map sends to a single point.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reindex_refl`,
  `SymplecticGeometry.StableCurve.TreeCurve.reindex_reindex`: forgetting no mark changes
  nothing, and forgetting marks twice is forgetting them along the composite embedding.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_reindex`: forgetting marks does not
  change the projections of the remaining marks.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_reindex`: forgetting marks does not change
  the cross ratios of the remaining labels.
* `SymplecticGeometry.StableCurve.TreeCurve.contractTailMap_mk_marking_point`: contracting a tail
  carries the mark of each label to the mark of that label.
* `SymplecticGeometry.StableCurve.TreeCurve.pointTowardPoint_contractTailMap`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_contractTail`,
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_contractTail`: contracting a tail does not
  change the projections of points and of marks onto the remaining components, nor the cross
  ratios.
* `SymplecticGeometry.StableCurve.TreeCurve.contractBridgeMap_mk_marking_point`: contracting an
  unmarked bridge carries the mark of each label to the mark of that label.
* `SymplecticGeometry.StableCurve.TreeCurve.pointTowardPoint_contractBridgeMap`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_contractBridge`,
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_contractBridge`: contracting an unmarked
  bridge does not change the projections of points and of marks onto the remaining components,
  nor the cross ratios.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_tail_or_bridge_of_not_isStable`: an unstable
  tree of spheres with at least three labels has a tail with at most one mark or a bridge with no
  mark.
* `TreeCurve.isStable_iff_forall_not_isContractibleTail_and_not_isUnmarkedBridge` (in
  `SymplecticGeometry.StableCurve`): a tree of spheres with at least three labels is stable
  exactly when it has neither a tail with at most one mark nor a bridge with no mark.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_stabilize`,
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_stabilize`: the stabilization is stable
  when there are at least three labels, and keeps the cross ratios; its contraction map is
  continuous and surjective and carries marks to marks
  (`SymplecticGeometry.StableCurve.TreeCurve.stabilizeMap_mk_marking_point`).
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_forget`: forgetting marks gives a stable tree
  of spheres when at least three labels remain.
* `SymplecticGeometry.StableCurve.TreeCurve.continuous_contraction`,
  `SymplecticGeometry.StableCurve.TreeCurve.contraction_surjective`,
  `SymplecticGeometry.StableCurve.TreeCurve.contraction_mk_marking_point`: the contraction map is
  continuous and surjective, and carries the mark of `e l` to the mark of `l`.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_forget`: forgetting marks keeps the cross
  ratios of the remaining labels.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_forget`: forgetting marks on stable trees
  covers `SymplecticGeometry.StableCurve.forget` on the space of stable curves.
* `SymplecticGeometry.StableCurve.TreeCurve.not_isContractedBy_iff`: a component that the
  contraction map does not collapse is kept in coordinates as a component of the curve with marks
  forgotten; `SymplecticGeometry.StableCurve.TreeCurve.isClosedEmbedding_contraction_mk`: its
  sphere then embeds; `SymplecticGeometry.StableCurve.TreeCurve.eq_of_contraction_mk_eq`: two such
  components go to different components;
  `SymplecticGeometry.StableCurve.TreeCurve.exists_contraction_mk_eq`: every component of the
  curve with marks forgotten is the image, in coordinates, of a component of `C`;
  `SymplecticGeometry.StableCurve.TreeCurve.forgetComponentEquiv`: the resulting bijection between
  the kept components of `C` and the components of the curve with marks forgotten.
* `SymplecticGeometry.StableCurve.TreeCurve.contraction_eq_contraction_iff`: the fibres of the
  contraction map, through the projections onto the components that it keeps;
  `SymplecticGeometry.StableCurve.TreeCurve.injective_contraction_iff_forall_not_isContractedBy`:
  the contraction map is injective exactly when it collapses no component.
* `SymplecticGeometry.StableCurve.TreeCurve.isContractedBy_iff_not_exists_injective_pointToward`:
  when at least three labels remain, a component is contracted exactly when no three of them have
  marks with pairwise distinct projections onto it;
  `TreeCurve.exists_not_isContractedBy_and_not_exists_injective_pointToward`:
  with fewer labels the criterion fails.
* `SymplecticGeometry.StableCurve.TreeCurve.isContractedBy_of_forall_pointToward_ne`: when at
  least three labels remain, a component `u' ≠ v` is contracted when no remaining mark projects
  onto `v` at the flag point toward `u'`.
* `SymplecticGeometry.StableCurve.TreeCurve.stabilizeAux_of_isStable`,
  `SymplecticGeometry.StableCurve.TreeCurve.stabilize_of_isStable`,
  `SymplecticGeometry.StableCurve.TreeCurve.stabilize_stabilizeMap_of_isStable`: the
  stabilization of a stable tree is the tree itself, with the identity map;
  `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_stabilizeMap_of_isStable`: so
  its contraction acts on glued curves as an isomorphism;
  `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_stabilizeMap_of_stabilizeAux_eq`:
  more generally, when known steps of the stabilization of a tree end at a stable tree, the
  contraction acts as the map of those steps, up to isomorphism.
* `SymplecticGeometry.StableCurve.TreeCurve.forget_eq_reindex_of_isStable_reindex`: forgetting
  marks contracts nothing when the remaining marks keep the tree stable.
* `SymplecticGeometry.StableCurve.TreeCurve.forget_eq_reindex_of_surjective`,
  `SymplecticGeometry.StableCurve.TreeCurve.not_isContractedBy_of_surjective`: forgetting no mark
  of a stable tree only relabels its marks, and contracts no component.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], for the contraction of tails and
  bridges, as cited in Tau Ceti's `NodalGluing/Contraction.lean`.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u v

variable {L : Type u} {L' : Type v} (C : TreeCurve L) (e : L' ↪ L)

/-- **Forgetting marks without contracting.** For an embedding of labels `e : L' ↪ L`, the tree
of spheres with the components, nodes and gluing data of `C`, and with the mark of `l : L'` at
the mark of `e l` of `C`: the marks of the labels outside the range of `e` are forgotten.
Its components are those of `C`, by definition, so that statements can use a component of `C`
as one of `C.reindex e`. -/
@[expose] def reindex : TreeCurve L' :=
  C.withMarking (C.marking.reindex e)

/-- Forgetting no mark gives the same tree of spheres. -/
@[simp]
theorem reindex_refl : C.reindex (Function.Embedding.refl L) = C := by
  cases C
  simp only [reindex, Marking.reindex_refl]

/-- Forgetting marks twice is forgetting the marks outside the range of the composite embedding
of labels. -/
@[simp]
theorem reindex_reindex {L'' : Type*} (e' : L'' ↪ L') :
    (C.reindex e).reindex e' = C.reindex (e'.trans e) := by
  simp only [reindex, Marking.reindex_reindex]

/-- Forgetting marks keeps the gluing data. -/
@[simp]
theorem data_reindex : (C.reindex e).data = C.data :=
  (rfl)

/-- The marks left after forgetting are those of `C` relabelled along `e`. -/
theorem marking_reindex : (C.reindex e).marking = C.marking.reindex e :=
  (rfl)

/-- The mark of `l` after forgetting is the mark of `e l`. -/
@[simp]
theorem marking_point_reindex (l : L') : (C.reindex e).marking.point l = C.marking.point (e l) :=
  (congrArg (·.point l) (marking_reindex C e)).trans (Marking.point_reindex _ _ _)

/-- Forgetting marks does not change the flag point of a component toward another. -/
@[simp]
theorem flagPointToward_reindex (u w : C.V) :
    (C.reindex e).flagPointToward u w = C.flagPointToward u w :=
  -- `C.reindex e` unfolds to `C.withMarking _`, which a rewrite cannot reach: the components
  -- `u` and `w` are typed by those of `C.reindex e`.
  flagPointToward_withMarking C _ u w

/-- Forgetting marks does not change the projection of a point of the glued curve onto a
component. -/
@[simp]
theorem pointTowardPoint_reindex (v : C.V) (x : GluedCurve C.data) :
    (C.reindex e).pointTowardPoint v x = C.pointTowardPoint v x :=
  -- `C.reindex e` unfolds to `C.withMarking _`, as in `flagPointToward_reindex`.
  pointTowardPoint_withMarking C _ v x

/-- **Forgetting marks keeps the projections.** The projection of the mark of `l` onto a
component after forgetting is the projection of the mark of `e l` of `C`. -/
@[simp]
theorem pointToward_reindex (v : C.V) (l : L') :
    (C.reindex e).pointToward v l = C.pointToward v (e l) :=
  -- `C.reindex e` unfolds to `C.withMarking _`, as in `flagPointToward_reindex`.
  pointToward_withMarking_of_point_eq C (marking_point_reindex C e l) v

/-- **Forgetting marks keeps the cross ratios.** The cross ratio of a quadruple `q` of remaining
labels is the cross ratio of `C` of the quadruple `q.trans e`. -/
@[simp]
theorem crossRatios_reindex (q : Fin 4 ↪ L') :
    (C.reindex e).crossRatios q = C.crossRatios (q.trans e) :=
  C.crossRatios_eq_of_pointToward_eq (C' := C.reindex e) id fun v k ↦ by simp

/-- **Relabelling the marks along a bijection keeps stability.** -/
@[simp]
theorem isStable_reindex_equiv_iff [Fintype L] [Fintype L'] (e : L' ≃ L) :
    (C.reindex e.toEmbedding).IsStable ↔ C.IsStable := by
  rw [isStable_iff_forall_two_lt_encard, isStable_iff_forall_two_lt_encard]
  -- The components and the gluing data of `C.reindex e.toEmbedding` are those of `C`.
  exact forall_congr' fun v ↦ iff_of_eq
    (congrArg (2 < Set.encard ·) (Marking.specialPoints_reindex C.marking e v))

/-- **Relabelling the marks along a surjective embedding keeps stability.** -/
theorem isStable_reindex_iff_of_surjective [Fintype L] [Fintype L'] (he : Function.Surjective e) :
    (C.reindex e).IsStable ↔ C.IsStable :=
  isStable_reindex_equiv_iff C (e.equivOfSurjective he)

/-- **Forgetting marks keeps isomorphisms.** An isomorphism `C ≅ C'` is an isomorphism
`C.reindex e ≅ C'.reindex e`: the trees of spheres keep their gluing data, and the mark of `l`
of each is the mark of `e l`. -/
def Iso.reindex {C C' : TreeCurve L} (f : C.Iso C') (e : L' ↪ L) :
    (C.reindex e).Iso (C'.reindex e) :=
  Iso.mk' f.toIso fun l ↦ by
    rw [marking_point_reindex, marking_point_reindex]
    exact f.apply_point (e l)

/-- The isomorphism after forgetting marks acts as the isomorphism before. -/
@[simp]
theorem Iso.coe_reindex {C C' : TreeCurve L} (f : C.Iso C') (e : L' ↪ L) :
    ⇑(f.reindex e) = ⇑f :=
  Iso.coe_mk' ..

/-- The isomorphism after forgetting marks has the isomorphism of nodal curves of the isomorphism
before. -/
@[simp]
theorem Iso.toIso_reindex {C C' : TreeCurve L} (f : C.Iso C') (e : L' ↪ L) :
    (f.reindex e).toIso = f.toIso :=
  Iso.toIso_mk' ..

/-- **Marks can be added along an isomorphism.** If forgetting the marks of `C` outside the range
of `e` gives a tree of spheres isomorphic to `D`, then `D` carries marks `P` labelled by `L`,
whose relabelling along `e` is the marking of `D`, such that `C` is isomorphic to `D` with the
marks `P`. The marks `P` are those of `C`, carried to `D` by the isomorphism. -/
theorem exists_withMarking_iso_of_iso_reindex {C : TreeCurve L} {D : TreeCurve L'} (e : L' ↪ L)
    (f : (C.reindex e).Iso D) :
    ∃ P : Marking D.data L, P.reindex e = D.marking ∧ Nonempty (C.Iso (D.withMarking P)) := by
  refine ⟨C.marking.map f.toIso, Marking.ext fun l ↦ ?_,
    ⟨Iso.mk' f.toIso fun l ↦ (Marking.point_map _ _ l).symm⟩⟩
  -- `rw [Marking.point_map]` fails here: `C.marking` is a marking of `(C.reindex e).data` only up
  -- to unfolding `reindex`.
  rw [Marking.point_reindex]
  refine (Marking.point_map _ _ _).trans ?_
  rw [AuxiliaryIso.coe_toIso, ← f.apply_point l, marking_point_reindex]

/-! ### Contracting a tail -/

section ContractTail

variable {v : C.V} {p₀ : C.Flag × Bool} (htail : ∀ p, (flagPoint C.data p).1 = v ↔ p = p₀)
  (hm : {l | (C.marking.point l).1 = v}.Subsingleton)

/-- **Contracting a tail.** For a tail `v` of `C`, a component with exactly one flag point `p₀`,
carrying at most one mark, the tree of spheres on the other components and on the nodes other than
that of `p₀` (Tau Ceti's `TauCeti.NodalGluing.FlagPairData.deleteComponent`), with a mark on the
tail moved to the other point of its node and the other marks kept
(`TauCeti.NodalGluing.Marking.contractTail`). Its components are the components of `C` other
than `v`, by definition. -/
@[expose] def contractTail : TreeCurve L where
  V := {i // i ≠ v}
  Flag := {f : C.Flag // C.data.fst f ≠ v ∧ C.data.snd f ≠ v}
  data := C.data.deleteComponent v
  marking := C.marking.contractTail htail hm
  isTree := isTree_serreGraph_deleteComponent_of_tail C.isTree htail

/-- Contracting a tail deletes it from the gluing data. -/
@[simp]
theorem data_contractTail : (C.contractTail htail hm).data = C.data.deleteComponent v :=
  (rfl)

/-- The marks after contracting a tail are those of Tau Ceti's `Marking.contractTail`. -/
theorem marking_contractTail :
    (C.contractTail htail hm).marking = C.marking.contractTail htail hm :=
  (rfl)

/-- After contracting a tail, a mark that sat on the tail is at the attaching point, the other
point of the node of the tail. -/
@[simp]
theorem marking_point_contractTail_of_fst_eq {l : L} (hl : (C.marking.point l).1 = v) :
    (C.contractTail htail hm).marking.point l = attachPoint C.data htail :=
  (congrArg (·.point l) (marking_contractTail C htail hm)).trans
    (Marking.point_contractTail_of_fst_eq htail C.marking hm hl)

/-- After contracting a tail, a mark that did not sit on the tail stays where it was. -/
@[simp]
theorem marking_point_contractTail_of_fst_ne {l : L} (hl : (C.marking.point l).1 ≠ v) :
    (C.contractTail htail hm).marking.point l =
      ⟨⟨(C.marking.point l).1, hl⟩, (C.marking.point l).2⟩ :=
  (congrArg (·.point l) (marking_contractTail C htail hm)).trans
    (Marking.point_contractTail_of_fst_ne htail C.marking hm hl)

/-- **Contracting a tail carries marks to marks.** Tau Ceti's `contractTailMap`, the map of glued
curves that collapses the tail onto the other point of its node, sends the mark of each label of
`C` to the mark of the same label of `C.contractTail htail hm`. -/
theorem contractTailMap_mk_marking_point (l : L) :
    contractTailMap C.data htail (Quotient.mk _ (C.marking.point l)) =
      Quotient.mk _ ((C.contractTail htail hm).marking.point l) :=
  contractTailMap_mk_point htail C.marking hm l

/-- **Contracting a tail keeps the other components in coordinates.** The point `z` of the sphere
of a component `u` other than the tail goes to the point `z` of the sphere of `u` in
`C.contractTail htail hm`. -/
theorem contractTailMap_mk_of_ne {u : C.V} (hu : u ≠ v) (z : OnePoint ℂ) :
    contractTailMap C.data htail (Quotient.mk _ ⟨u, z⟩) =
      Quotient.mk _ (⟨⟨u, hu⟩, z⟩ : Σ _ : (C.contractTail htail hm).V, OnePoint ℂ) :=
  contractTailMap_mk_sigmaMap htail ⟨⟨u, hu⟩, z⟩

variable {C htail hm}

/-- **Contracting a tail keeps the flag points toward other components.** For distinct components
`u` and `w` other than the tail, the flag point on `u` toward `w` does not change. -/
theorem flagPointToward_contractTail {u w : (C.contractTail htail hm).V} (huw : u ≠ w) :
    (C.contractTail htail hm).flagPointToward u w = C.flagPointToward u.val w.val := by
  refine (flagPointToward_eq_apply_flagPointToward huw (fun e ↦ (e.1.val, e.2)) id
    (fun e hu _ ↦ ?_) (fun _ _ he ↦ (crosses_serreGraph_deleteComponent_iff_of_tail htail).1 he)
    fun e _ _ ↦ ?_).symm
  · exact (congrArg Sigma.fst (sigmaMap_flagPoint_deleteComponent (d := C.data) e)).symm.trans
      (congrArg Subtype.val hu)
  · exact (congrArg Sigma.snd (sigmaMap_flagPoint_deleteComponent (d := C.data) e)).symm

/-- **Contracting a tail keeps the projections of points.** The projection onto a component `u`
of `C.contractTail htail hm` of the image of a point `x` under Tau Ceti's `contractTailMap` is the
projection of `x` onto `u` in `C`. -/
@[simp]
theorem pointTowardPoint_contractTailMap (u : (C.contractTail htail hm).V)
    (x : GluedCurve C.data) :
    (C.contractTail htail hm).pointTowardPoint u (contractTailMap C.data htail x) =
      C.pointTowardPoint u.val x := by
  -- A point off the tail stays where it is.
  have hoff : ∀ q : Σ _ : C.V, OnePoint ℂ, q.1 ≠ v →
      (C.contractTail htail hm).pointTowardPoint u
          (contractTailMap C.data htail (Quotient.mk _ q)) =
        C.pointTowardPoint u.val (Quotient.mk _ q) := fun ⟨w, z⟩ hw ↦ by
    rw [contractTailMap_mk_of_ne C htail hm hw z]
    exact (pointTowardPoint_mk_map Subtype.val_injective (fun _ ↦ id)
      (fun h ↦ (flagPointToward_contractTail h).symm) u ⟨w, hw⟩ z).symm
  induction x using Quotient.inductionOn with
  | h q =>
    by_cases hq : q.1 = v
    · -- The tail goes to the image of the flag point `p₀`, which is also the image of the other
      -- point of its node, off the tail.
      have hp₀ : (flagPoint C.data p₀).1 = v := (htail p₀).2 rfl
      have hne := fst_flagPoint_ne_of_tail htail
      have hnode : (Quotient.mk _ (flagPoint C.data p₀) : GluedCurve C.data) =
          Quotient.mk _ (flagPoint C.data (p₀.1, !p₀.2)) := by
        rw [mk_flagPoint, mk_flagPoint]
      rw [contractTailMap_mk_of_fst_eq htail hq, ← contractTailMap_mk_of_fst_eq htail hp₀, hnode,
        hoff _ hne, ← hnode]
      simp only [pointTowardPoint_mk, hp₀, hq, Ne.symm u.property, ↓reduceIte]
    · exact hoff q hq

/-- **Contracting a tail keeps the projections.** The projection of the mark of `l` onto a
component `u` of `C.contractTail htail hm` is its projection onto `u` in `C`. -/
@[simp]
theorem pointToward_contractTail (u : (C.contractTail htail hm).V) (l : L) :
    (C.contractTail htail hm).pointToward u l = C.pointToward u.val l := by
  exact ((C.contractTail htail hm).pointTowardPoint_mk_marking_point u l).symm.trans <|
    (congrArg ((C.contractTail htail hm).pointTowardPoint u)
      (contractTailMap_mk_marking_point C htail hm l)).symm.trans <|
    (pointTowardPoint_contractTailMap u _).trans (C.pointTowardPoint_mk_marking_point u.val l)

/-- **Contracting a tail keeps the cross ratios.** -/
@[simp]
theorem crossRatios_contractTail (q : Fin 4 ↪ L) :
    (C.contractTail htail hm).crossRatios q = C.crossRatios q :=
  ((C.contractTail htail hm).crossRatios_eq_of_pointToward_eq Subtype.val
    fun u k ↦ (pointToward_contractTail u (q k)).symm).symm

end ContractTail

/-! ### Contracting an unmarked bridge -/

section ContractBridge

variable {v : C.V} {p : Fin 2 → C.Flag × Bool}
  (hbridge : ∀ q, (flagPoint C.data q).1 = v ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)
  (hm : ∀ l, (C.marking.point l).1 ≠ v)

/-- **Contracting an unmarked bridge.** For a bridge `v` of `C`, a component whose only flag points
are `p 0` and `p 1`, of two different nodes, and which carries no mark, the tree of spheres on the
other components in which the two nodes of the bridge are replaced by one node `none` joining their
other points (Tau Ceti's `TauCeti.NodalGluing.FlagPairData.contractBridge`), with every mark kept
(`TauCeti.NodalGluing.Marking.contractBridge`). Its components are the components of `C` other
than `v`, by definition. -/
@[expose] def contractBridge : TreeCurve L where
  V := {i // i ≠ v}
  Flag := Option {f : C.Flag // C.data.fst f ≠ v ∧ C.data.snd f ≠ v}
  data := C.data.contractBridge hbridge hp
  marking := C.marking.contractBridge hbridge hp hm
  isTree := isTree_serreGraph_contractBridge C.isTree

/-- The gluing data after contracting a bridge are those of Tau Ceti's
`FlagPairData.contractBridge`. -/
@[simp]
theorem data_contractBridge :
    (C.contractBridge hbridge hp hm).data = C.data.contractBridge hbridge hp :=
  (rfl)

/-- The marks after contracting a bridge are those of Tau Ceti's `Marking.contractBridge`. -/
theorem marking_contractBridge :
    (C.contractBridge hbridge hp hm).marking = C.marking.contractBridge hbridge hp hm :=
  (rfl)

/-- After contracting an unmarked bridge, every mark stays where it was. -/
@[simp]
theorem marking_point_contractBridge (l : L) :
    (C.contractBridge hbridge hp hm).marking.point l =
      ⟨⟨(C.marking.point l).1, hm l⟩, (C.marking.point l).2⟩ :=
  (congrArg (·.point l) (marking_contractBridge C hbridge hp hm)).trans
    (Marking.point_contractBridge hbridge hp C.marking hm l)

/-- **Contracting a bridge carries marks to marks.** Tau Ceti's `contractBridgeMap`, the map of
glued curves that collapses the bridge onto the new node, sends the mark of each label of `C` to
the mark of the same label of `C.contractBridge hbridge hp hm`. -/
theorem contractBridgeMap_mk_marking_point (l : L) :
    contractBridgeMap C.data hbridge hp (Quotient.mk _ (C.marking.point l)) =
      Quotient.mk _ ((C.contractBridge hbridge hp hm).marking.point l) :=
  contractBridgeMap_mk_point hbridge hp C.marking hm l

/-- **Contracting a bridge keeps the other components in coordinates.** The point `z` of the
sphere of a component `u` other than the bridge goes to the point `z` of the sphere of `u` in
`C.contractBridge hbridge hp hm`. -/
theorem contractBridgeMap_mk_of_ne {u : C.V} (hu : u ≠ v) (z : OnePoint ℂ) :
    contractBridgeMap C.data hbridge hp (Quotient.mk _ ⟨u, z⟩) =
      Quotient.mk _ (⟨⟨u, hu⟩, z⟩ : Σ _ : (C.contractBridge hbridge hp hm).V, OnePoint ℂ) :=
  contractBridgeMap_mk_sigmaMap hbridge hp ⟨⟨u, hu⟩, z⟩

variable {C hbridge hp hm}

/-- **Contracting a bridge keeps the flag points toward other components.** For distinct
components `u` and `w` other than the bridge, the flag point on `u` toward `w` does not change. -/
theorem flagPointToward_contractBridge {u w : (C.contractBridge hbridge hp hm).V} (huw : u ≠ w) :
    (C.contractBridge hbridge hp hm).flagPointToward u w = C.flagPointToward u.val w.val := by
  obtain ⟨⟨_ | f, c⟩, hu, he⟩ := exists_crosses_of_ne (C := C.contractBridge hbridge hp hm) huw
  · -- A branch of the new node: its flag point is an attaching point of the bridge, and the path
    -- of `C` leaves `u` along the node of that attaching point, toward the bridge.
    have hc := flagPoint_contractBridge_none hbridge hp c
    have he' := (crosses_serreGraph_contractBridge_none_iff C.isTree.isAcyclic _ hc).1 he
    have hu' : (serreGraph C.data).src ((p (bif c then 1 else 0)).1,
        !(p (bif c then 1 else 0)).2) = u.val := by
      rw [serreGraph_src, ← coe_fst_bridgeAttachPoint hbridge hp, ← hc, ← serreGraph_src]
      exact congrArg Subtype.val hu
    rw [flagPointToward_eq_flagPoint hu he, flagPointToward_eq_flagPoint hu' he']
    exact (congrArg Sigma.snd hc).trans
      (congrArg Sigma.snd (sigmaMap_bridgeAttachPoint hbridge hp _))
  · -- A branch of an old node, with the same flag point in `C`.
    have he' := (crosses_serreGraph_contractBridge_some_iff C.isTree.isAcyclic).1 he
    have hflag := sigmaMap_flagPoint_contractBridge_some hbridge hp f c
    rw [flagPointToward_eq_flagPoint hu he, flagPointToward_eq_flagPoint (e := (f.val, c))
      ((congrArg Sigma.fst hflag).symm.trans (congrArg Subtype.val hu)) he']
    exact congrArg Sigma.snd hflag

/-- **Contracting an unmarked bridge keeps the projections of points.** The projection onto a
component `u` of `C.contractBridge hbridge hp hm` of the image of a point `x` under Tau Ceti's
`contractBridgeMap` is the projection of `x` onto `u` in `C`. -/
@[simp]
theorem pointTowardPoint_contractBridgeMap (u : (C.contractBridge hbridge hp hm).V)
    (x : GluedCurve C.data) :
    (C.contractBridge hbridge hp hm).pointTowardPoint u (contractBridgeMap C.data hbridge hp x) =
      C.pointTowardPoint u.val x := by
  -- A point off the bridge stays where it is.
  have hoff : ∀ q : Σ _ : C.V, OnePoint ℂ, q.1 ≠ v →
      (C.contractBridge hbridge hp hm).pointTowardPoint u
          (contractBridgeMap C.data hbridge hp (Quotient.mk _ q)) =
        C.pointTowardPoint u.val (Quotient.mk _ q) := fun ⟨w, z⟩ hw ↦ by
    rw [contractBridgeMap_mk_of_ne C hbridge hp hm hw z]
    exact (pointTowardPoint_mk_map Subtype.val_injective (fun _ ↦ id)
      (fun h ↦ (flagPointToward_contractBridge h).symm) u ⟨w, hw⟩ z).symm
  induction x using Quotient.inductionOn with
  | h q =>
    by_cases hq : q.1 = v
    · -- The bridge goes to the new node, the image of the flag point `p 0`, which is also the
      -- image of the other point of its node, off the bridge.
      have hp0 : (flagPoint C.data (p 0)).1 = v := (hbridge _).2 (.inl rfl)
      have hne := fst_flagPoint_ne_of_bridge hbridge hp 0
      have hnode : (Quotient.mk _ (flagPoint C.data (p 0)) : GluedCurve C.data) =
          Quotient.mk _ (flagPoint C.data ((p 0).1, !(p 0).2)) := by
        rw [mk_flagPoint, mk_flagPoint]
      rw [contractBridgeMap_mk_of_fst_eq hbridge hp hq,
        ← contractBridgeMap_mk_of_fst_eq hbridge hp hp0, hnode, hoff _ hne, ← hnode]
      simp only [pointTowardPoint_mk, hp0, hq, Ne.symm u.property, ↓reduceIte]
    · exact hoff q hq

/-- **Contracting an unmarked bridge keeps the projections.** The projection of the mark of `l`
onto a component `u` of `C.contractBridge hbridge hp hm` is its projection onto `u` in `C`. -/
@[simp]
theorem pointToward_contractBridge (u : (C.contractBridge hbridge hp hm).V) (l : L) :
    (C.contractBridge hbridge hp hm).pointToward u l = C.pointToward u.val l := by
  exact ((C.contractBridge hbridge hp hm).pointTowardPoint_mk_marking_point u l).symm.trans <|
    (congrArg ((C.contractBridge hbridge hp hm).pointTowardPoint u)
      (contractBridgeMap_mk_marking_point C hbridge hp hm l)).symm.trans <|
    (pointTowardPoint_contractBridgeMap u _).trans (C.pointTowardPoint_mk_marking_point u.val l)

/-- **Contracting an unmarked bridge keeps the cross ratios.** -/
@[simp]
theorem crossRatios_contractBridge (q : Fin 4 ↪ L) :
    (C.contractBridge hbridge hp hm).crossRatios q = C.crossRatios q :=
  ((C.contractBridge hbridge hp hm).crossRatios_eq_of_pointToward_eq Subtype.val
    fun u k ↦ (pointToward_contractBridge u (q k)).symm).symm

end ContractBridge

/-! ### Tails and bridges to contract -/

section TailBridge

/-- **An unstable tree of spheres has a component to contract.** If a tree of spheres with at least
three labels is not stable, it has a component that is a tail carrying at most one mark or a bridge
carrying no mark. -/
theorem exists_tail_or_bridge_of_not_isStable [Fintype L] (hL : 3 ≤ Fintype.card L)
    (hC : ¬ C.IsStable) :
    ∃ v : C.V, C.marking.IsContractibleTail v ∨ C.marking.IsUnmarkedBridge v := by
  rw [isStable_def, DualGraph.isStable_iff_forall_not_isRationalTail_and_not_isRationalBridge
    (by omega)] at hC
  obtain ⟨v, hv⟩ := not_forall.mp hC
  refine ⟨v, (not_and_or.mp hv).imp (fun ht ↦ ?_) fun hb ↦ ?_⟩
  · exact ((isRationalTail_dualGraph_and_numMarkings_le_one_iff _ _).mp (not_not.mp ht)).2
  · exact ((isRationalBridge_dualGraph_and_forall_marking_ne_iff _ _).mp (not_not.mp hb)).2

variable {C}

/-- **A stable tree of spheres has no tail to contract**: no component is a tail carrying at most
one mark. Contracting one would be a stabilization step of the dual graph, which a stable graph
does not admit (Tau Ceti's `TauCeti.DualGraph.IsStable.not_stabilizationStep`). -/
theorem IsStable.not_isContractibleTail [Fintype L] (hC : C.IsStable) (v : C.V) :
    ¬ C.marking.IsContractibleTail v := fun h ↦
  ((isStable_def C).1 hC).not_stabilizationStep
    (stabilizationStep_dualGraph_contractTail (fun _ ↦ 0) C.marking h rfl)

/-- **A stable tree of spheres has no bridge to contract**: no component is a bridge carrying no
mark. Contracting one would be a stabilization step of the dual graph, which a stable graph does
not admit (Tau Ceti's `TauCeti.DualGraph.IsStable.not_stabilizationStep`). -/
theorem IsStable.not_isUnmarkedBridge [Fintype L] (hC : C.IsStable) (v : C.V) :
    ¬ C.marking.IsUnmarkedBridge v := fun h ↦
  ((isStable_def C).1 hC).not_stabilizationStep
    (stabilizationStep_dualGraph_contractBridge (fun _ ↦ 0) C.marking h rfl)

/-- **Stability by tails and bridges.** A tree of spheres with at least three labels is stable if
and only if no component is a tail carrying at most one mark or a bridge carrying no mark. -/
theorem isStable_iff_forall_not_isContractibleTail_and_not_isUnmarkedBridge [Fintype L]
    (hL : 3 ≤ Fintype.card L) :
    C.IsStable ↔ ∀ v, ¬ C.marking.IsContractibleTail v ∧ ¬ C.marking.IsUnmarkedBridge v := by
  refine ⟨fun hC v ↦ ⟨hC.not_isContractibleTail v, hC.not_isUnmarkedBridge v⟩, fun h ↦ ?_⟩
  by_contra hC
  obtain ⟨v, hv | hv⟩ := C.exists_tail_or_bridge_of_not_isStable hL hC
  exacts [(h v).1 hv, (h v).2 hv]

variable (C)

/-- **Contracting a tail at its chosen flag point.** For a tail `v` of `C` with at most one mark,
this is `TreeCurve.contractTail` at the flag point `hv.flag` of `v`. -/
@[expose, reducible]
def contractTailOf {v : C.V} (hv : C.marking.IsContractibleTail v) : TreeCurve L :=
  C.contractTail hv.flagPoint_fst_eq_iff hv.subsingleton_marks

theorem contractTailOf_def {v : C.V} (hv : C.marking.IsContractibleTail v) :
    C.contractTailOf hv = C.contractTail hv.flagPoint_fst_eq_iff hv.subsingleton_marks :=
  (rfl)

/-- **Contracting an unmarked bridge at its chosen flag points.** For an unmarked bridge `v` of
`C`, this is `TreeCurve.contractBridge` at the two flag points `hv.flags` of `v`. -/
@[expose, reducible]
def contractBridgeOf {v : C.V} (hv : C.marking.IsUnmarkedBridge v) : TreeCurve L :=
  C.contractBridge hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one hv.point_fst_ne

theorem contractBridgeOf_def {v : C.V} (hv : C.marking.IsUnmarkedBridge v) :
    C.contractBridgeOf hv =
      C.contractBridge hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one
        hv.point_fst_ne :=
  (rfl)

end TailBridge

/-! ### Stabilization and forgetting marks -/

section Stabilize

variable {L : Type u}

open Classical in
/-- At most `n` steps of the **stabilization** of a tree of spheres, with the map of glued curves
that they compose to. While `C` has a tail carrying at most one mark, contract one, and otherwise,
while `C` has a bridge carrying no mark, contract one; stop after `n` steps or when neither is
left. The map is the composite of Tau Ceti's `TauCeti.NodalGluing.contractTailMap` and
`TauCeti.NodalGluing.contractBridgeMap` of the steps. Each step removes a component, so the
number of components of `C` is enough steps (`TreeCurve.isStable_stabilizeAux`). -/
def stabilizeAux :
    ℕ → (C : TreeCurve L) → Σ C' : TreeCurve L, (GluedCurve C.data → GluedCurve C'.data)
  | 0, C => ⟨C, id⟩
  | n + 1, C =>
    if ht : ∃ v : C.V, C.marking.IsContractibleTail v then
      ⟨(stabilizeAux n (C.contractTailOf ht.choose_spec)).1,
        (stabilizeAux n (C.contractTailOf ht.choose_spec)).2 ∘
            contractTailMap C.data ht.choose_spec.flagPoint_fst_eq_iff⟩
    else if hb : ∃ v : C.V, C.marking.IsUnmarkedBridge v then
      ⟨(stabilizeAux n (C.contractBridgeOf hb.choose_spec)).1,
        (stabilizeAux n (C.contractBridgeOf hb.choose_spec)).2 ∘
            contractBridgeMap C.data hb.choose_spec.flagPoint_fst_eq_iff
              hb.choose_spec.fst_flags_zero_ne_fst_flags_one⟩
    else ⟨C, id⟩

/-- **Induction along the steps of the stabilization.** A property `P C r` of a tree of spheres
`C` and of a tree `r.1` with a map of glued curves `r.2` out of `C` holds for `C` and
`stabilizeAux n C` if it holds for `C` with the identity, and if it passes from the contraction of
a tail carrying at most one mark, or of a bridge carrying no mark, with `r`, to `C` with `r.1`
and the composite of `r.2` with the contraction map. -/
theorem stabilizeAux_induction
    (P : (C : TreeCurve L) → (Σ C' : TreeCurve L, (GluedCurve C.data → GluedCurve C'.data)) → Prop)
    (refl : ∀ C, P C ⟨C, id⟩)
    (tail : ∀ (C : TreeCurve L) {v : C.V} (hv : C.marking.IsContractibleTail v) r,
      P (C.contractTailOf hv) r →
        P C ⟨r.1, r.2 ∘ contractTailMap C.data hv.flagPoint_fst_eq_iff⟩)
    (bridge : ∀ (C : TreeCurve L) {v : C.V} (hv : C.marking.IsUnmarkedBridge v) r,
      P (C.contractBridgeOf hv) r →
        P C ⟨r.1, r.2 ∘ contractBridgeMap C.data hv.flagPoint_fst_eq_iff
          hv.fst_flags_zero_ne_fst_flags_one⟩)
    (n : ℕ) (C : TreeCurve L) : P C (stabilizeAux n C) := by
  induction n generalizing C with
  | zero => exact refl C
  | succ n ih =>
    rw [stabilizeAux]
    split
    · exact tail C _ _ (ih _)
    · split
      · exact bridge C _ _ (ih _)
      · exact refl C

/-- The steps of the stabilization keep the cross ratios. -/
theorem crossRatios_stabilizeAux (n : ℕ) (C : TreeCurve L) (q : Fin 4 ↪ L) :
    (stabilizeAux n C).1.crossRatios q = C.crossRatios q :=
  stabilizeAux_induction (fun C r ↦ r.1.crossRatios q = C.crossRatios q) (fun _ ↦ rfl)
    (fun _ _ _ _ h ↦ h.trans (crossRatios_contractTail q))
    (fun _ _ _ _ h ↦ h.trans (crossRatios_contractBridge q)) n C

/-- The map of glued curves of the steps of the stabilization is continuous. -/
theorem continuous_stabilizeAux (n : ℕ) (C : TreeCurve L) : Continuous (stabilizeAux n C).2 :=
  stabilizeAux_induction (fun _ r ↦ Continuous r.2) (fun _ ↦ continuous_id)
    (fun _ _ _ _ h ↦ h.comp (continuous_contractTailMap _))
    (fun _ _ _ _ h ↦ h.comp (continuous_contractBridgeMap _ _)) n C

/-- The map of glued curves of the steps of the stabilization is surjective. -/
theorem stabilizeAux_surjective (n : ℕ) (C : TreeCurve L) :
    Function.Surjective (stabilizeAux n C).2 :=
  stabilizeAux_induction (fun _ r ↦ Function.Surjective r.2) (fun _ ↦ Function.surjective_id)
    (fun _ _ _ _ h ↦ h.comp (contractTailMap_surjective _))
    (fun _ _ _ _ h ↦ h.comp (contractBridgeMap_surjective _ _)) n C

/-- The map of glued curves of the steps of the stabilization carries the mark of each label to
the mark of that label. -/
theorem stabilizeAux_mk_marking_point (n : ℕ) (C : TreeCurve L) (l : L) :
    (stabilizeAux n C).2 (Quotient.mk _ (C.marking.point l)) =
      Quotient.mk _ ((stabilizeAux n C).1.marking.point l) :=
  stabilizeAux_induction
    (fun C r ↦ r.2 (Quotient.mk _ (C.marking.point l)) = Quotient.mk _ (r.1.marking.point l))
    (fun _ ↦ rfl)
    (fun C _ hv r h ↦ (congrArg r.2 (contractTailMap_mk_marking_point C
      hv.flagPoint_fst_eq_iff hv.subsingleton_marks l)).trans h)
    (fun C _ hv r h ↦ (congrArg r.2 (contractBridgeMap_mk_marking_point C
      hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one hv.point_fst_ne l)).trans
        h) n C

/-- At least as many steps of the stabilization as there are components give a stable tree of
spheres, when there are at least three labels. -/
theorem isStable_stabilizeAux [Fintype L] (hL : 3 ≤ Fintype.card L) (n : ℕ) (C : TreeCurve L)
    (hn : Fintype.card C.V ≤ n) : (stabilizeAux n C).1.IsStable := by
  induction n generalizing C with
  | zero => exact absurd hn (Fintype.card_pos (α := C.V)).not_ge
  | succ n ih =>
    rw [stabilizeAux]
    split_ifs with ht hb
    · refine ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le ?_ hn))
      exact Fintype.card_subtype_lt (p := (· ≠ ht.choose)) (not_not.2 rfl)
    · refine ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le ?_ hn))
      exact Fintype.card_subtype_lt (p := (· ≠ hb.choose)) (not_not.2 rfl)
    · by_contra hC
      obtain ⟨v, h | h⟩ := C.exists_tail_or_bridge_of_not_isStable hL hC
      exacts [ht ⟨v, h⟩, hb ⟨v, h⟩]

/-- **The stabilization of a tree of spheres**: contract tails carrying at most one mark and
bridges carrying no mark, one at a time, at most as many times as `C` has components
(`TreeCurve.stabilizeAux`). -/
@[expose] def stabilize (C : TreeCurve L) : TreeCurve L :=
  (stabilizeAux (Fintype.card C.V) C).1

/-- The definition of the stabilization of a tree of spheres. -/
theorem stabilize_def (C : TreeCurve L) : C.stabilize = (stabilizeAux (Fintype.card C.V) C).1 :=
  (rfl)

/-- **The contraction of the stabilization**: the composite of the maps of glued curves of Tau
Ceti's `TauCeti.NodalGluing.contractTailMap` and `TauCeti.NodalGluing.contractBridgeMap` of the
steps of the stabilization. -/
def stabilizeMap (C : TreeCurve L) : GluedCurve C.data → GluedCurve C.stabilize.data :=
  (stabilizeAux (Fintype.card C.V) C).2

/-- The definition of the contraction of the stabilization. -/
theorem stabilizeMap_def (C : TreeCurve L) :
    C.stabilizeMap = (stabilizeAux (Fintype.card C.V) C).2 :=
  (rfl)

/-- **The stabilization is stable**, when there are at least three labels. -/
theorem isStable_stabilize [Fintype L] (hL : 3 ≤ Fintype.card L) (C : TreeCurve L) :
    C.stabilize.IsStable := by
  rw [stabilize_def]
  exact isStable_stabilizeAux hL _ C le_rfl

/-- **The stabilization takes no step on a stable tree**: for a stable tree of spheres `C`, any
number of steps of the stabilization give `C` itself, with the identity map of glued curves. -/
theorem stabilizeAux_of_isStable [Fintype L] {C : TreeCurve L} (hC : C.IsStable) (n : ℕ) :
    stabilizeAux n C = ⟨C, id⟩ := by
  cases n with
  | zero => rw [stabilizeAux]
  | succ n =>
    rw [stabilizeAux]
    split_ifs with ht hb
    · exact absurd ht.choose_spec (hC.not_isContractibleTail _)
    · exact absurd hb.choose_spec (hC.not_isUnmarkedBridge _)
    · rfl

/-- **The stabilization of a stable tree is the tree itself, with the identity map.** For a stable
tree of spheres `C`, any property of a tree of spheres `C'` and a map from the glued curve of `C`
to that of `C'` that holds for `C` and the identity holds for the stabilization of `C` and its map
of glued curves. -/
theorem stabilize_stabilizeMap_of_isStable [Fintype L] {C : TreeCurve L} (hC : C.IsStable)
    {motive : (C' : TreeCurve L) → (GluedCurve C.data → GluedCurve C'.data) → Prop}
    (h : motive C id) : motive C.stabilize C.stabilizeMap := by
  -- `stabilizeAux_of_isStable` is an equality in a Σ-type: generalize it to substitute it.
  have key : ∀ r : Σ C' : TreeCurve L, (GluedCurve C.data → GluedCurve C'.data),
      r = ⟨C, id⟩ → motive r.1 r.2 := by
    rintro _ rfl
    exact h
  rw [stabilizeMap_def]
  exact key _ (stabilizeAux_of_isStable hC _)

/-- **The stabilization map of a stable tree is injective**: the stabilization of a stable tree
of spheres takes no step, so its map of glued curves is the identity. -/
theorem injective_stabilizeMap_of_isStable [Fintype L] {C : TreeCurve L} (hC : C.IsStable) :
    Function.Injective C.stabilizeMap :=
  stabilize_stabilizeMap_of_isStable hC (motive := fun _ f ↦ Function.Injective f)
    Function.injective_id

/-- **The stabilization contracts a single bridge.** If a tree of spheres `C` has no tail
carrying at most one mark, and `v` is its only bridge carrying no mark, then a step of the
stabilization contracts `v`. If the tree with `v` contracted is stable, the stabilization stops
there: any number `n + 1` of its steps give that tree, with the map of glued curves of the
contraction. -/
theorem stabilizeAux_succ_of_forall_isUnmarkedBridge_eq [Fintype L] {C : TreeCurve L} {v : C.V}
    (ht : ∀ u, ¬ C.marking.IsContractibleTail u)
    (hu : ∀ u, C.marking.IsUnmarkedBridge u → u = v) (hv : C.marking.IsUnmarkedBridge v)
    (hs : (C.contractBridgeOf hv).IsStable) (n : ℕ) :
    stabilizeAux (n + 1) C = ⟨C.contractBridgeOf hv,
      contractBridgeMap C.data hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one⟩ := by
  rw [stabilizeAux, dite_eq_right fun ⟨u, h⟩ ↦ ht u h, dite_eq_left ⟨v, hv⟩]
  generalize_proofs hb
  -- The bridge that the stabilization chooses is `v`, the only one.
  obtain rfl := hu _ hb.choose_spec
  rw [stabilizeAux_of_isStable hs]
  -- The two sides differ by the projections of a pair and by `id ∘ g = g`.
  rfl

/-- **The stabilization of a stable tree is the tree itself.** -/
theorem stabilize_of_isStable [Fintype L] {C : TreeCurve L} (hC : C.IsStable) :
    C.stabilize = C := by
  rw [stabilize_def, stabilizeAux_of_isStable hC]

/-- **The contraction of the stabilization, when its steps are known.** If the steps of the
stabilization of `C` give a stable tree `C'` with the map of glued curves `g`, then an
isomorphism `e` from the stabilization of `C` to a tree `C''`, applied after the contraction
`C.stabilizeMap`, acts on the glued curve of `C` as `g` followed by any isomorphism
`e₀ : C'.Iso C''`. -/
theorem gluedCurveHomeomorph_stabilizeMap_of_stabilizeAux_eq [Fintype L]
    {C C' C'' : TreeCurve L} {g : GluedCurve C.data → GluedCurve C'.data}
    (h : stabilizeAux (Fintype.card C.V) C = ⟨C', g⟩) (hC' : C'.IsStable) (e₀ : C'.Iso C'')
    (e : C.stabilize.Iso C'') (x : GluedCurve C.data) :
    e.toIso.gluedCurveHomeomorph (C.stabilizeMap x) = e₀.toIso.gluedCurveHomeomorph (g x) := by
  revert e
  -- Unfold `stabilize_def` and `stabilizeMap_def` at once: the type of `e` and the point that
  -- it is applied to both depend on the steps, so neither can be rewritten alone.
  change ∀ e : (stabilizeAux (Fintype.card C.V) C).1.Iso C'',
    e.toIso.gluedCurveHomeomorph ((stabilizeAux (Fintype.card C.V) C).2 x) = _
  rw [h]
  intro e
  rw [(Iso.subsingleton_of_isStable hC').elim e e₀]

/-- **The contraction of the stabilization of a stable tree is the identity, up to isomorphism.**
For a stable tree of spheres `C`, an isomorphism `e` from its stabilization to a tree `C'`, applied
after the contraction `C.stabilizeMap`, acts on the glued curve of `C` as any isomorphism
`e₀ : C.Iso C'`. -/
theorem gluedCurveHomeomorph_stabilizeMap_of_isStable [Fintype L] {C C' : TreeCurve L}
    (hC : C.IsStable) (e₀ : C.Iso C') (e : C.stabilize.Iso C') (x : GluedCurve C.data) :
    e.toIso.gluedCurveHomeomorph (C.stabilizeMap x) = e₀.toIso.gluedCurveHomeomorph x :=
  gluedCurveHomeomorph_stabilizeMap_of_stabilizeAux_eq (stabilizeAux_of_isStable hC _) hC e₀ e x

/-- **The stabilization keeps the cross ratios.** -/
@[simp]
theorem crossRatios_stabilize (C : TreeCurve L) (q : Fin 4 ↪ L) :
    C.stabilize.crossRatios q = C.crossRatios q := by
  rw [stabilize_def]
  exact crossRatios_stabilizeAux _ C q

/-- The contraction of the stabilization is continuous. -/
@[fun_prop]
theorem continuous_stabilizeMap (C : TreeCurve L) : Continuous C.stabilizeMap := by
  rw [stabilizeMap_def]
  exact continuous_stabilizeAux _ C

/-- The contraction of the stabilization is surjective. -/
theorem stabilizeMap_surjective (C : TreeCurve L) : Function.Surjective C.stabilizeMap := by
  rw [stabilizeMap_def]
  exact stabilizeAux_surjective _ C

/-- The contraction of the stabilization carries the mark of each label to the mark of that
label. -/
theorem stabilizeMap_mk_marking_point (C : TreeCurve L) (l : L) :
    C.stabilizeMap (Quotient.mk _ (C.marking.point l)) =
      Quotient.mk _ (C.stabilize.marking.point l) := by
  rw [stabilizeMap_def]
  exact stabilizeAux_mk_marking_point _ C l

end Stabilize

/-- **Forgetting marks and stabilizing.** For an embedding of labels `e : L' ↪ L`, the tree of
spheres obtained from `C` by forgetting the marks of the labels outside the range of `e`
(`TreeCurve.reindex`) and then contracting tails carrying at most one mark and bridges carrying
no mark, one at a time, until none is left (`TreeCurve.stabilize`). It is stable when `L'` has at
least three elements (`TreeCurve.isStable_forget`). -/
@[expose] def forget : TreeCurve L' :=
  (C.reindex e).stabilize

/-- The definition of forgetting marks on a tree of spheres. -/
theorem forget_def : C.forget e = (C.reindex e).stabilize :=
  (rfl)

/-- **Forgetting marks gives a stable tree of spheres**, when at least three labels remain. -/
theorem isStable_forget [Fintype L'] (h : 3 ≤ Fintype.card L') : (C.forget e).IsStable := by
  rw [forget_def]
  exact isStable_stabilize h _

/-- **The contraction map of forgetting marks.** The map of glued curves from `C` to
`C.forget e` that contracts the components that forgetting the marks outside the range of `e`
makes unstable: the composite of Tau Ceti's `TauCeti.NodalGluing.contractTailMap` and
`TauCeti.NodalGluing.contractBridgeMap` of the steps of the stabilization. -/
def contraction : GluedCurve C.data → GluedCurve (C.forget e).data :=
  (C.reindex e).stabilizeMap

/-- The definition of the contraction map of forgetting marks. -/
theorem contraction_def : C.contraction e = (C.reindex e).stabilizeMap :=
  (rfl)

/-- The contraction map of forgetting marks is continuous. -/
@[fun_prop]
theorem continuous_contraction : Continuous (C.contraction e) := by
  rw [contraction_def]
  exact continuous_stabilizeMap _

/-- The contraction map of forgetting marks is surjective. -/
theorem contraction_surjective : Function.Surjective (C.contraction e) := by
  rw [contraction_def]
  exact stabilizeMap_surjective _

/-- **If no component needs to be contracted, the contraction is injective.** When the tree
`C` with only the marks of the labels in the range of `e` is stable, the contraction map of
forgetting the other marks is injective. -/
theorem injective_contraction_of_isStable_reindex [Fintype L'] (h : (C.reindex e).IsStable) :
    Function.Injective (C.contraction e) := by
  rw [contraction_def]
  exact injective_stabilizeMap_of_isStable h

/-- **The contraction map carries marks to marks**: the mark of `e l` of `C` goes to the mark of
`l` of `C.forget e`. -/
theorem contraction_mk_marking_point (l : L') :
    C.contraction e (Quotient.mk _ (C.marking.point (e l))) =
      Quotient.mk _ ((C.forget e).marking.point l) := by
  rw [← marking_point_reindex C e l, contraction_def]
  exact stabilizeMap_mk_marking_point _ l

/-- **Forgetting marks keeps the cross ratios.** The cross ratio of `C.forget e` of a quadruple
`q` of remaining labels is the cross ratio of `C` of the quadruple `q.trans e`. -/
@[simp]
theorem crossRatios_forget (q : Fin 4 ↪ L') :
    (C.forget e).crossRatios q = C.crossRatios (q.trans e) := by
  rw [forget_def, crossRatios_stabilize, crossRatios_reindex]

/-- **Forgetting marks contracts nothing when the remaining marks keep the tree stable.** If
the tree `C.reindex e`, with only the marks of the labels in the range of `e`, is stable, then
`C.forget e` is `C.reindex e`. -/
theorem forget_eq_reindex_of_isStable_reindex [Fintype L'] (h : (C.reindex e).IsStable) :
    C.forget e = C.reindex e := by
  rw [forget_def, stabilize_of_isStable h]

/-- **Forgetting marks on trees covers forgetting marks on the space of stable curves.** For a
stable tree of spheres `C`, the projection `StableCurve.forget e h` of its point is the point of
`C.forget e`. -/
theorem toModuli_forget [Fintype L] [Fintype L'] (hC : C.IsStable) (h : 3 ≤ Fintype.card L') :
    StableCurve.forget e h (C.toModuli hC) = (C.forget e).toModuli (C.isStable_forget e h) := by
  ext q
  simp

/-- **The point of a tree with fewer marks.** For a stable tree `C` that stays stable with only the
marks of the labels of `L'`, the projection `StableCurve.forget e _` of the point of `C` is the
point of `C.reindex e`. -/
theorem toModuli_reindex [Fintype L] [Fintype L'] (hC : C.IsStable)
    (h : (C.reindex e).IsStable) :
    StableCurve.forget e ((C.reindex e).three_le_card_of_isStable h) (C.toModuli hC) =
      (C.reindex e).toModuli h := by
  rw [toModuli_forget]
  congr 1
  exact C.forget_eq_reindex_of_isStable_reindex e h

/-! ### The components that the contraction collapses -/

section Components

variable {C}

/-- Each step of the stabilization, and so their composite, collapses each component to a point
or keeps it in coordinates as a component of the result. -/
private theorem stabilizeAux_mk_dichotomy (n : ℕ) (C : TreeCurve L) (v : C.V) :
    (∃ x, ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v, z⟩) = x) ∨
      ∃ w, ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩ := by
  refine stabilizeAux_induction (fun C r ↦ ∀ v : C.V, (∃ x, ∀ z, r.2 (Quotient.mk _ ⟨v, z⟩) = x) ∨
      ∃ w, ∀ z, r.2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (fun _ v ↦ .inr ⟨v, fun _ ↦ rfl⟩) ?_ ?_ n C v
  · intro C u hu r ih v
    by_cases hv : v = u
    · exact .inl ⟨_, fun z ↦ congrArg r.2 (contractTailMap_mk_of_fst_eq (d := C.data)
        hu.flagPoint_fst_eq_iff (x := ⟨v, z⟩) hv)⟩
    · have hstep (z : OnePoint ℂ) :=
        congrArg r.2 (contractTailMap_mk_of_ne C _ hu.subsingleton_marks hv z)
      exact (ih ⟨v, hv⟩).imp (fun ⟨x, hx⟩ ↦ ⟨x, fun z ↦ (hstep z).trans (hx z)⟩)
        fun ⟨w, hw⟩ ↦ ⟨w, fun z ↦ (hstep z).trans (hw z)⟩
  · intro C u hu r ih v
    by_cases hv : v = u
    · exact .inl ⟨_, fun z ↦ congrArg r.2 (contractBridgeMap_mk_of_fst_eq (d := C.data)
        hu.flagPoint_fst_eq_iff hu.fst_flags_zero_ne_fst_flags_one (x := ⟨v, z⟩) hv)⟩
    · have hstep (z : OnePoint ℂ) :=
        congrArg r.2 (contractBridgeMap_mk_of_ne C _ _ hu.point_fst_ne hv z)
      exact (ih ⟨v, hv⟩).imp (fun ⟨x, hx⟩ ↦ ⟨x, fun z ↦ (hstep z).trans (hx z)⟩)
        fun ⟨w, hw⟩ ↦ ⟨w, fun z ↦ (hstep z).trans (hw z)⟩

/-- The steps of the stabilization send two different components that they keep in coordinates
to different components. -/
private theorem stabilizeAux_mk_injective (n : ℕ) (C : TreeCurve L) {v v' : C.V}
    {w : (stabilizeAux n C).1.V}
    (hv : ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (hv' : ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v', z⟩) = Quotient.mk _ ⟨w, z⟩) :
    v = v' := by
  refine stabilizeAux_induction (fun C r ↦ ∀ (v v' : C.V) (w : r.1.V),
      (∀ z, r.2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩) →
      (∀ z, r.2 (Quotient.mk _ ⟨v', z⟩) = Quotient.mk _ ⟨w, z⟩) → v = v')
    (fun C v v' w hv hv' ↦ ?_) ?_ ?_ n C v v' w hv hv'
  · exact (eq_of_forall_mk_sigmaMk_eq hv).trans (eq_of_forall_mk_sigmaMk_eq hv').symm
  · intro C u hu r ih v v' w hv hv'
    have hne (x : C.V) (hx : ∀ z, r.2 (contractTailMap C.data hu.flagPoint_fst_eq_iff
        (Quotient.mk _ ⟨x, z⟩)) = Quotient.mk _ ⟨w, z⟩) : x ≠ u := fun hxu ↦
      not_forall_mk_sigmaMk_eq w _ fun z ↦ (hx z).symm.trans (congrArg r.2
        (contractTailMap_mk_of_fst_eq (d := C.data) hu.flagPoint_fst_eq_iff (x := ⟨x, z⟩) hxu))
    have hstep (x : C.V) (hx : x ≠ u) (z : OnePoint ℂ) :=
      congrArg r.2 (contractTailMap_mk_of_ne C _ hu.subsingleton_marks hx z)
    exact congrArg Subtype.val (ih ⟨v, hne v hv⟩ ⟨v', hne v' hv'⟩ w
      (fun z ↦ (hstep v _ z).symm.trans (hv z)) fun z ↦ (hstep v' _ z).symm.trans (hv' z))
  · intro C u hu r ih v v' w hv hv'
    have hne (x : C.V) (hx : ∀ z, r.2 (contractBridgeMap C.data hu.flagPoint_fst_eq_iff
        hu.fst_flags_zero_ne_fst_flags_one (Quotient.mk _ ⟨x, z⟩)) = Quotient.mk _ ⟨w, z⟩) :
        x ≠ u := fun hxu ↦
      not_forall_mk_sigmaMk_eq w _ fun z ↦ (hx z).symm.trans (congrArg r.2
        (contractBridgeMap_mk_of_fst_eq (d := C.data) hu.flagPoint_fst_eq_iff
          hu.fst_flags_zero_ne_fst_flags_one (x := ⟨x, z⟩) hxu))
    have hstep (x : C.V) (hx : x ≠ u) (z : OnePoint ℂ) :=
      congrArg r.2 (contractBridgeMap_mk_of_ne C _ _ hu.point_fst_ne hx z)
    exact congrArg Subtype.val (ih ⟨v, hne v hv⟩ ⟨v', hne v' hv'⟩ w
      (fun z ↦ (hstep v _ z).symm.trans (hv z)) fun z ↦ (hstep v' _ z).symm.trans (hv' z))

variable (C) in
/-- A component `v` of `C` is **contracted by forgetting the marks** outside the range of `e`
when the contraction map `C.contraction e` sends its whole sphere to one point. Otherwise it is
kept in coordinates as a component of `C.forget e` (`TreeCurve.not_isContractedBy_iff`). -/
def IsContractedBy (v : C.V) : Prop :=
  ∃ x, ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = x

/-- The definition of a component contracted by forgetting marks. -/
theorem isContractedBy_iff {v : C.V} :
    C.IsContractedBy e v ↔ ∃ x, ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = x :=
  Iff.rfl

/-- **A component that is not contracted is kept in coordinates.** A component `v` of `C` is not
contracted by forgetting the marks outside the range of `e` exactly when there is a component `w`
of `C.forget e` such that the contraction map sends the point `z` of the sphere of `v` to the
point `z` of the sphere of `w`, for every `z`. So each component is either collapsed to a point
or kept in coordinates, and not both. -/
theorem not_isContractedBy_iff {v : C.V} :
    ¬ C.IsContractedBy e v ↔ ∃ w : (C.forget e).V,
      ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ⟨x, hx⟩ ↦
    not_forall_mk_sigmaMk_eq w x fun z ↦ (hw z).symm.trans (hx z)⟩
  rw [isContractedBy_iff, contraction_def, stabilizeMap_def] at h
  rw [contraction_def, stabilizeMap_def]
  exact (stabilizeAux_mk_dichotomy _ (C.reindex e) v).resolve_left h

/-- **A component that is not contracted maps homeomorphically onto its image.** The contraction
map restricted to the sphere of a component `v` that is not contracted is a closed embedding: it is
the inclusion of the sphere of the component `w` of `C.forget e` given by
`TreeCurve.not_isContractedBy_iff`. -/
theorem isClosedEmbedding_contraction_mk {v : C.V} (h : ¬ C.IsContractedBy e v) :
    Topology.IsClosedEmbedding fun z : OnePoint ℂ ↦ C.contraction e (Quotient.mk _ ⟨v, z⟩) := by
  obtain ⟨w, hw⟩ := (not_isContractedBy_iff e).1 h
  convert (C.forget e).isClosedEmbedding_mk_sigmaMk w using 1
  exact funext hw

/-- **Components that are not contracted go to different components.** If the contraction map
keeps two components `v` and `v'` of `C` in coordinates as the same component `w` of
`C.forget e`, then `v = v'`. -/
theorem eq_of_contraction_mk_eq {v v' : C.V} {w : (C.forget e).V}
    (hv : ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (hv' : ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v', z⟩) = Quotient.mk _ ⟨w, z⟩) :
    v = v' :=
  stabilizeAux_mk_injective _ (C.reindex e) hv hv'

/-- No three labels project to pairwise distinct points of a component that the steps of the
stabilization collapse to a point: the component that a step removes has at most two special
points, and the other steps keep the projections. -/
private theorem stabilizeAux_mk_not_injective (n : ℕ) (C : TreeCurve L) {v : C.V}
    (hv : ∃ x, ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v, z⟩) = x) (q : Fin 3 → L) :
    ¬ Function.Injective fun k ↦ C.pointToward v (q k) := by
  refine stabilizeAux_induction (fun C r ↦ ∀ v : C.V, (∃ x, ∀ z, r.2 (Quotient.mk _ ⟨v, z⟩) = x) →
      ¬ Function.Injective fun k ↦ C.pointToward v (q k))
    (fun C v ⟨x, hx⟩ ↦ absurd hx (not_forall_mk_sigmaMk_eq v x)) ?_ ?_ n C v hv
  · intro C u hu r ih v ⟨x, hx⟩ hq
    by_cases hvu : v = u
    · subst hvu
      exact absurd (hu.encard_specialPoints_le_two.trans_lt (by decide))
        (three_le_encard_specialPoints_of_injective_pointToward hq).not_gt
    · refine ih ⟨v, hvu⟩ ⟨x, fun z ↦ (congrArg r.2
        (contractTailMap_mk_of_ne C _ hu.subsingleton_marks hvu z)).symm.trans (hx z)⟩ ?_
      convert hq using 2
      exact pointToward_contractTail _ _
  · intro C u hu r ih v ⟨x, hx⟩ hq
    by_cases hvu : v = u
    · subst hvu
      exact absurd (hu.encard_specialPoints_le_two.trans_lt (by decide))
        (three_le_encard_specialPoints_of_injective_pointToward hq).not_gt
    · refine ih ⟨v, hvu⟩ ⟨x, fun z ↦ (congrArg r.2
        (contractBridgeMap_mk_of_ne C _ _ hu.point_fst_ne hvu z)).symm.trans (hx z)⟩ ?_
      convert hq using 2
      exact pointToward_contractBridge _ _

/-- The steps of the stabilization keep the projections of points onto a component that they keep
in coordinates. -/
private theorem pointTowardPoint_stabilizeAux (n : ℕ) (C : TreeCurve L) {v : C.V}
    {w : (stabilizeAux n C).1.V}
    (hv : ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (x : GluedCurve C.data) :
    (stabilizeAux n C).1.pointTowardPoint w ((stabilizeAux n C).2 x) = C.pointTowardPoint v x := by
  refine stabilizeAux_induction (fun C r ↦ ∀ (v : C.V) (w : r.1.V),
      (∀ z, r.2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩) →
        ∀ x, r.1.pointTowardPoint w (r.2 x) = C.pointTowardPoint v x)
    -- With no step, `r` is `⟨C, id⟩`, whose projections reduce to those of `C`.
    (fun C v w hv x ↦ by rw [eq_of_forall_mk_sigmaMk_eq hv]; rfl) ?_ ?_ n C v w hv x
  · intro C u hu r ih v w hv x
    have hvu : v ≠ u := fun hvu ↦ not_forall_mk_sigmaMk_eq w _ fun z ↦ (hv z).symm.trans
      (congrArg r.2 (contractTailMap_mk_of_fst_eq (d := C.data) hu.flagPoint_fst_eq_iff
        (x := ⟨v, z⟩) hvu))
    exact (ih ⟨v, hvu⟩ w (fun z ↦ (congrArg r.2
      (contractTailMap_mk_of_ne C _ hu.subsingleton_marks hvu z)).symm.trans (hv z)) _).trans
        (pointTowardPoint_contractTailMap (hm := hu.subsingleton_marks) _ x)
  · intro C u hu r ih v w hv x
    have hvu : v ≠ u := fun hvu ↦ not_forall_mk_sigmaMk_eq w _ fun z ↦ (hv z).symm.trans
      (congrArg r.2 (contractBridgeMap_mk_of_fst_eq (d := C.data) hu.flagPoint_fst_eq_iff
        hu.fst_flags_zero_ne_fst_flags_one (x := ⟨v, z⟩) hvu))
    exact (ih ⟨v, hvu⟩ w (fun z ↦ (congrArg r.2
      (contractBridgeMap_mk_of_ne C _ _ hu.point_fst_ne hvu z)).symm.trans (hv z)) _).trans
        (pointTowardPoint_contractBridgeMap (hm := hu.point_fst_ne) _ x)

/-- **A component kept in coordinates keeps the projections of points.** If the contraction map
sends the point `z` of the sphere of a component `v` of `C` to the point `z` of the sphere of a
component `w` of `C.forget e`, for every `z`, then the projection onto `w` of the image of a point
`x` of the glued curve of `C` is the projection of `x` onto `v`. -/
theorem pointTowardPoint_forget_of_contraction_mk_eq {v : C.V} {w : (C.forget e).V}
    (hv : ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (x : GluedCurve C.data) :
    (C.forget e).pointTowardPoint w (C.contraction e x) = C.pointTowardPoint v x := by
  rw [contraction_def, stabilizeMap_def] at hv ⊢
  exact (pointTowardPoint_stabilizeAux _ (C.reindex e) hv x).trans
    (pointTowardPoint_reindex C e v x)

/-- **A component kept in coordinates keeps the projections.** If the contraction map sends the
point `z` of the sphere of a component `v` of `C` to the point `z` of the sphere of a component
`w` of `C.forget e`, for every `z`, then the projection of the mark of `l` onto `w` is the
projection of the mark of `e l` of `C` onto `v`. -/
theorem pointToward_forget_of_contraction_mk_eq {v : C.V} {w : (C.forget e).V}
    (hv : ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (l : L') : (C.forget e).pointToward w l = C.pointToward v (e l) := by
  rw [← pointTowardPoint_mk_marking_point, ← contraction_mk_marking_point,
    pointTowardPoint_forget_of_contraction_mk_eq e hv, pointTowardPoint_mk_marking_point]

/-- **No three remaining labels see a contracted component.** If the contraction map collapses
the sphere of a component `v` of `C` to a point, then no three labels of `L'` have marks whose
projections onto `v` are pairwise distinct. -/
theorem not_exists_injective_pointToward_of_isContractedBy {v : C.V}
    (hv : C.IsContractedBy e v) :
    ¬ ∃ q : Fin 3 ↪ L', Function.Injective fun k ↦ C.pointToward v (e (q k)) := by
  rintro ⟨q, hq⟩
  rw [isContractedBy_iff, contraction_def, stabilizeMap_def] at hv
  exact stabilizeAux_mk_not_injective _ (C.reindex e) hv q
    (by simpa only [pointToward_reindex] using hq)

/-- **The components contracted by forgetting marks.** When at least three labels remain, a
component `v` of `C` is contracted by forgetting the marks outside the range of `e` exactly when
no three labels of `L'` have marks whose projections onto `v` are pairwise distinct. -/
theorem isContractedBy_iff_not_exists_injective_pointToward [Fintype L']
    (h : 3 ≤ Fintype.card L') {v : C.V} :
    C.IsContractedBy e v ↔
      ¬ ∃ q : Fin 3 ↪ L', Function.Injective fun k ↦ C.pointToward v (e (q k)) := by
  refine ⟨not_exists_injective_pointToward_of_isContractedBy e,
    fun hv ↦ by_contra fun hc ↦ hv ?_⟩
  -- A component that is not contracted is kept as a component of the stable tree `C.forget e`,
  -- which three labels see, with the same projections.
  obtain ⟨w, hw⟩ := (not_isContractedBy_iff e).1 hc
  obtain ⟨q, hq⟩ := exists_embedding_injective_pointToward (C.isStable_forget e h) w
  exact ⟨q, by simpa only [pointToward_forget_of_contraction_mk_eq e hw] using hq⟩

/-- **A component beyond every remaining mark is contracted.** Let at least three labels remain,
and let `u' ≠ v` be components such that no remaining mark projects onto `v` at the flag point
toward `u'`. Then `u'` is contracted, since every remaining mark projects onto `u'` at its flag
point toward `v`. -/
theorem isContractedBy_of_forall_pointToward_ne [Fintype L'] (h : 3 ≤ Fintype.card L')
    {u' v : C.V} (hu' : u' ≠ v) (hl : ∀ l, C.pointToward v (e l) ≠ C.flagPointToward v u') :
    C.IsContractedBy e u' := by
  rw [isContractedBy_iff_not_exists_injective_pointToward e h]
  rintro ⟨q, hq⟩
  have hk k := pointToward_eq_flagPointToward_of_pointToward_ne hu'.symm (hl (q k))
  exact absurd (hq ((hk 0).trans (hk 1).symm)) (by decide)

/-- **Every component of the forgotten tree comes from a component of `C`.** For each component
`w'` of `C.forget e` there is a component `u` of `C` that the contraction map keeps in coordinates
as `w'`: it sends the point `z` of the sphere of `u` to the point `z` of the sphere of `w'`, for
every `z`. -/
theorem exists_contraction_mk_eq (w' : (C.forget e).V) :
    ∃ u : C.V, ∀ z : OnePoint ℂ,
      C.contraction e (Quotient.mk _ ⟨u, z⟩) = Quotient.mk _ ⟨w', z⟩ := by
  by_contra! h
  -- Every point of the sphere of `w'` would be a flag point, or the image of a collapsed
  -- component, and there are finitely many of each.
  let g : C.V → GluedCurve (C.forget e).data :=
    fun u ↦ C.contraction e (Quotient.mk _ ⟨u, OnePoint.infty⟩)
  refine Set.infinite_univ (α := OnePoint ℂ) ((((flagPointSet_finite (C.forget e).data).preimage
    (sigma_mk_injective (i := w')).injOn).union ((Set.finite_range g).preimage
      ((C.forget e).isClosedEmbedding_mk_sigmaMk w').injective.injOn)).subset fun z _ ↦ ?_)
  obtain ⟨y, hy⟩ := C.contraction_surjective e (Quotient.mk _ ⟨w', z⟩)
  obtain ⟨⟨u, z'⟩, rfl⟩ := Quotient.exists_rep y
  by_cases hu : C.IsContractedBy e u
  · obtain ⟨x, hx⟩ := (isContractedBy_iff e).1 hu
    exact .inr ⟨u, (hx _).trans ((hx z').symm.trans hy)⟩
  obtain ⟨w'', hw''⟩ := (not_isContractedBy_iff e).1 hu
  rcases eq_or_mem_flagPointSet_of_gluedRel (C.forget e).data
    ((gluedRelSetoid_r _ _ _).1 (Quotient.exact ((hw'' z').symm.trans hy))) with h' | h'
  · -- Then `u` is kept as `w'`.
    obtain ⟨rfl, -⟩ := Sigma.mk.inj h'
    obtain ⟨z₀, hz₀⟩ := h u
    exact absurd (hw'' z₀) hz₀
  · exact .inl h'.2

/-- **The kept components of `C` are the components of the forgotten tree.** The bijection
between the components of `C` that the contraction map of forgetting the marks outside the range
of `e` does not collapse and the components of `C.forget e`: it sends `v` to the component as
which the contraction map keeps `v` in coordinates (`TreeCurve.not_isContractedBy_iff`). -/
def forgetComponentEquiv : {v : C.V // ¬ C.IsContractedBy e v} ≃ (C.forget e).V :=
  .ofBijective (fun v ↦ ((not_isContractedBy_iff e).1 v.property).choose) <| by
    have hspec (v : {v : C.V // ¬ C.IsContractedBy e v}) :=
      ((not_isContractedBy_iff e).1 v.property).choose_spec
    refine ⟨fun v v' h ↦ Subtype.ext (eq_of_contraction_mk_eq e (hspec v) ?_), fun w ↦ ?_⟩
    · dsimp only at h
      rw [h]
      exact hspec v'
    · obtain ⟨u, hu⟩ := exists_contraction_mk_eq e w
      exact ⟨⟨u, (not_isContractedBy_iff e).2 ⟨w, hu⟩⟩,
        eq_of_forall_mk_sigmaMk_eq fun z ↦ (hspec _ z).symm.trans (hu z)⟩

/-- The contraction map sends the point `z` of the sphere of a kept component `v` of `C` to the
point `z` of the sphere of `forgetComponentEquiv e v`. -/
@[simp]
theorem contraction_mk_forgetComponentEquiv (v : {v : C.V // ¬ C.IsContractedBy e v})
    (z : OnePoint ℂ) :
    C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨forgetComponentEquiv e v, z⟩ :=
  ((not_isContractedBy_iff e).1 v.property).choose_spec z

/-- The contraction map sends the point `z` of the sphere of `(forgetComponentEquiv e).symm w` to
the point `z` of the sphere of `w`. -/
theorem contraction_mk_forgetComponentEquiv_symm (w : (C.forget e).V) (z : OnePoint ℂ) :
    C.contraction e (Quotient.mk _ ⟨(forgetComponentEquiv e).symm w, z⟩) =
      Quotient.mk _ ⟨w, z⟩ := by
  rw [contraction_mk_forgetComponentEquiv, Equiv.apply_symm_apply]

/-- `forgetComponentEquiv e v` is the only component of `C.forget e` as which the contraction map
keeps `v` in coordinates. -/
theorem forgetComponentEquiv_eq_iff {v : {v : C.V // ¬ C.IsContractedBy e v}}
    {w : (C.forget e).V} :
    forgetComponentEquiv e v = w ↔
      ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩ := by
  refine ⟨fun h z ↦ h ▸ contraction_mk_forgetComponentEquiv e v z, fun h ↦ ?_⟩
  exact eq_of_forall_mk_sigmaMk_eq fun z ↦
    (contraction_mk_forgetComponentEquiv e v z).symm.trans (h z)

/-- The projection onto the component `forgetComponentEquiv e v` of `C.forget e` of the image of a
point `x` under the contraction map is the projection of `x` onto `v`. -/
@[simp]
theorem pointTowardPoint_forget_forgetComponentEquiv (v : {v : C.V // ¬ C.IsContractedBy e v})
    (x : GluedCurve C.data) :
    (C.forget e).pointTowardPoint (forgetComponentEquiv e v) (C.contraction e x) =
      C.pointTowardPoint v x :=
  pointTowardPoint_forget_of_contraction_mk_eq e (contraction_mk_forgetComponentEquiv e v) x

/-- The projection of the mark of `l` onto the component `forgetComponentEquiv e v` of
`C.forget e` is the projection of the mark of `e l` of `C` onto `v`. -/
@[simp]
theorem pointToward_forget_forgetComponentEquiv (v : {v : C.V // ¬ C.IsContractedBy e v})
    (l : L') :
    (C.forget e).pointToward (forgetComponentEquiv e v) l = C.pointToward v (e l) :=
  pointToward_forget_of_contraction_mk_eq e (contraction_mk_forgetComponentEquiv e v) l

/-- **The fibres of the contraction map.** Two points of the glued curve of `C` have the same
image under the contraction map of forgetting the marks outside the range of `e` exactly when
they have the same projection onto every component of `C` that this map does not collapse. -/
theorem contraction_eq_contraction_iff {x y : GluedCurve C.data} :
    C.contraction e x = C.contraction e y ↔
      ∀ v, ¬ C.IsContractedBy e v → C.pointTowardPoint v x = C.pointTowardPoint v y := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ eq_of_forall_pointTowardPoint_eq fun w ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (not_isContractedBy_iff e).1 hv
    rw [← pointTowardPoint_forget_of_contraction_mk_eq e hw x, h,
      pointTowardPoint_forget_of_contraction_mk_eq e hw y]
  · obtain ⟨u, hu⟩ := exists_contraction_mk_eq e w
    rw [pointTowardPoint_forget_of_contraction_mk_eq e hu,
      pointTowardPoint_forget_of_contraction_mk_eq e hu]
    exact h u ((not_isContractedBy_iff e).2 ⟨w, hu⟩)

variable (C) in
/-- **Some component is not contracted.** Whatever labels remain, the contraction map of
forgetting marks keeps some component of `C` in coordinates. -/
theorem exists_not_isContractedBy : ∃ v : C.V, ¬ C.IsContractedBy e v := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (C.forget e).V)
  obtain ⟨u, hu⟩ := exists_contraction_mk_eq e w
  exact ⟨u, (not_isContractedBy_iff e).2 ⟨w, hu⟩⟩

variable (C) in
/-- **The criterion needs three labels.** With fewer than three labels left, no three labels have
marks with pairwise distinct projections onto any component, yet some component is not
contracted: the stabilization may stop at a single component, which no step contracts. So
`TreeCurve.isContractedBy_iff_not_exists_injective_pointToward` fails without its hypothesis
on the number of labels. -/
theorem exists_not_isContractedBy_and_not_exists_injective_pointToward [Fintype L']
    (h : Fintype.card L' < 3) :
    ∃ v : C.V, ¬ C.IsContractedBy e v ∧
      ¬ ∃ q : Fin 3 ↪ L', Function.Injective fun k ↦ C.pointToward v (e (q k)) := by
  obtain ⟨v, hv⟩ := C.exists_not_isContractedBy e
  exact ⟨v, hv, fun ⟨q, _⟩ ↦ h.not_ge (by simpa using Fintype.card_le_of_embedding q)⟩

/-- With no label left, a sphere with marks labelled by its own points is not contracted,
although no three labels have marks with pairwise distinct projections onto it. -/
example := exists_not_isContractedBy_and_not_exists_injective_pointToward
  (ofConfig (.refl (OnePoint ℂ))) (Function.Embedding.ofIsEmpty (α := Empty)) (by simp)

variable (C) in
/-- **An injective contraction collapses no component.** If the contraction map of forgetting the
marks outside the range of `e` is injective, then no component of `C` is contracted by it. -/
theorem not_isContractedBy_of_injective_contraction (h : Function.Injective (C.contraction e))
    (v : C.V) :
    ¬ C.IsContractedBy e v := by
  intro hv
  obtain ⟨_, hx⟩ := (isContractedBy_iff e).1 hv
  exact C.not_forall_mk_sigmaMk_eq v _ fun z ↦ h ((hx z).trans (hx OnePoint.infty).symm)

variable (C) in
/-- **The contraction is injective exactly when it collapses no component.** The contraction map
of forgetting the marks outside the range of `e` is injective exactly when no component of `C` is
contracted by it, whatever the number of remaining labels. -/
theorem injective_contraction_iff_forall_not_isContractedBy :
    Function.Injective (C.contraction e) ↔ ∀ v : C.V, ¬ C.IsContractedBy e v :=
  ⟨C.not_isContractedBy_of_injective_contraction e, fun h _ _ hxy ↦
    eq_of_forall_pointTowardPoint_eq fun v ↦ (contraction_eq_contraction_iff e).1 hxy v (h v)⟩

end Components

/-! ### Forgetting no mark of a stable tree -/

section Stable

variable {C}

variable [Fintype L]

/-- **Forgetting no mark of a stable tree only relabels the marks.** If `C` is stable and the
embedding of labels `e : L' ↪ L` is surjective, then `C.forget e` is `C.reindex e`. -/
theorem forget_eq_reindex_of_surjective (hC : C.IsStable) (he : Function.Surjective e) :
    C.forget e = C.reindex e := by
  have := Fintype.ofInjective e e.injective
  exact C.forget_eq_reindex_of_isStable_reindex e ((isStable_reindex_iff_of_surjective C e he).2 hC)

/-- **Forgetting no mark of a stable tree contracts no component.** If `C` is stable and the
embedding of labels `e : L' ↪ L` is surjective, then no component of `C` is contracted by
`C.contraction e`. -/
theorem not_isContractedBy_of_surjective (hC : C.IsStable) (he : Function.Surjective e)
    (v : C.V) : ¬ C.IsContractedBy e v := by
  have := Fintype.ofInjective e e.injective
  exact C.not_isContractedBy_of_injective_contraction e
    (C.injective_contraction_of_isStable_reindex e
      ((isStable_reindex_iff_of_surjective C e he).2 hC)) v

end Stable

end TreeCurve

end SymplecticGeometry.StableCurve

end
