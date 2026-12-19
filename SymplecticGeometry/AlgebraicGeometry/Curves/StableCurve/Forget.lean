/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DeleteComponent
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractionStep

/-!
# Forgetting marks on trees of spheres

Forgetting marked points of a tree of spheres and contracting the components that become
unstable is the map of trees that covers the projection `StableCurve.forget` of the spaces of
cross ratios. This file is meant for the single steps of that operation.

The first step forgets marks and contracts nothing. For an embedding of labels `e : L' ↪ L`,
`C.reindex e` is the tree of spheres `C` with only the marks of the labels in the range of `e`,
the mark of `l` being the mark of `e l` of `C` (Tau Ceti's `TauCeti.NodalGluing.Marking.reindex`).
Its components, nodes and gluing data are those of `C`, so the paths in the tree, and with them
the projections of the remaining marks onto the components, do not change
(`TreeCurve.pointToward_reindex`). Its cross ratios are therefore those of `C` on the
quadruples of remaining labels (`TreeCurve.crossRatios_reindex`). The curve `C.reindex e` need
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
them do not change (`TreeCurve.pointToward_contractTail`), and neither do the cross ratios
(`TreeCurve.crossRatios_contractTail`).

A tree of spheres with at least three labels that is not stable always has a component to
contract (`TreeCurve.exists_tail_or_bridge_of_not_isStable`): a tail, attached by a single node,
with at most one mark, or a bridge, attached by two different nodes, with no mark. This is Tau
Ceti's criterion
`TauCeti.DualGraph.isStable_iff_forall_not_isRationalTail_and_not_isRationalBridge` in the
stable range, applied to the dual graph of the curve, whose components all have genus zero.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.reindex`: a tree of spheres with the marks outside the
  range of an embedding of labels forgotten.
* `SymplecticGeometry.StableCurve.TreeCurve.contractTail`: a tree of spheres with a tail
  contracted.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_of_pointToward_eq`: two trees of
  spheres whose projections agree along a map of components and an embedding of labels have the
  same cross ratios along that embedding; each step below keeps the cross ratios by this lemma.
* `SymplecticGeometry.StableCurve.TreeCurve.reindex_refl`,
  `SymplecticGeometry.StableCurve.TreeCurve.reindex_reindex`: forgetting no mark changes
  nothing, and forgetting marks twice is forgetting them along the composite embedding.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_reindex`: forgetting marks does not
  change the projections of the remaining marks.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_reindex`: forgetting marks does not change
  the cross ratios of the remaining labels.
* `SymplecticGeometry.StableCurve.TreeCurve.contractTailMap_mk_marking_point`: contracting a tail
  carries the mark of each label to the mark of that label.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_contractTail`,
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_contractTail`: contracting a tail does not
  change the projections onto the remaining components, nor the cross ratios.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_tail_or_bridge_of_not_isStable`: an unstable
  tree of spheres with at least three labels has a tail with at most one mark or a bridge with no
  mark.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], for the contraction of tails, as
  cited in Tau Ceti's `NodalGluing/Contraction.lean`.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u v

variable {L : Type u} {L' : Type v} (C : TreeCurve L) (e : L' ↪ L)

/-- **Cross ratios are unchanged where the projections are.** Let `C'` be a tree of spheres with
labels `L'`, `e : L' ↪ L` an embedding of labels and `f` a map from the components of `C'` to
those of `C` such that the projection of the mark of each `l` onto each component `u` of `C'` is
the projection of the mark of `e l` onto `f u` in `C`. Then the cross ratio of `C'` of a
quadruple `q` is the cross ratio of `C` of `q.trans e`. -/
theorem crossRatios_eq_of_pointToward_eq {C' : TreeCurve L'} (f : C'.V → C.V)
    (h : ∀ u l, C'.pointToward u l = C.pointToward (f u) (e l)) (q : Fin 4 ↪ L') :
    C'.crossRatios q = C.crossRatios (q.trans e) := by
  obtain ⟨u, hu⟩ := C'.exists_injOn_compl_pointToward q
  have hu' : InjOn (fun m ↦ C.pointToward (f u) (q.trans e m)) {3}ᶜ := by
    simpa only [h, Function.Embedding.trans_apply] using hu
  rw [crossRatios_eq_crossRatioExtend hu, crossRatios_eq_crossRatioExtend hu']
  simp only [h, Function.Embedding.trans_apply]

/-- **Forgetting marks without contracting.** For an embedding of labels `e : L' ↪ L`, the tree
of spheres with the components, nodes and gluing data of `C`, and with the mark of `l : L'` at
the mark of `e l` of `C`: the marks of the labels outside the range of `e` are forgotten.
Its components are those of `C`, by definition, so that statements can use a component of `C`
as one of `C.reindex e`. -/
@[expose] def reindex : TreeCurve L' where
  V := C.V
  Flag := C.Flag
  data := C.data
  marking := C.marking.reindex e
  isTree := C.isTree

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
  -- The two unfolded sides agree because `C.reindex e` has the gluing data of `C`.
  (flagPointToward_def (C.reindex e) u w).trans (flagPointToward_def C u w).symm

/-- **Forgetting marks keeps the projections.** The projection of the mark of `l` onto a
component after forgetting is the projection of the mark of `e l` of `C`. -/
@[simp]
theorem pointToward_reindex (v : C.V) (l : L') :
    (C.reindex e).pointToward v l = C.pointToward v (e l) := by
  refine (pointToward_def (C.reindex e) v l).trans ?_
  simp only [marking_point_reindex, flagPointToward_reindex, pointToward_def C v (e l)]
  -- The decidability instance of the condition blocks `simp`; compare the conditions alone.
  congr 1
  simp only [marking_point_reindex]
  rfl

/-- **Forgetting marks keeps the cross ratios.** The cross ratio of a quadruple `q` of remaining
labels is the cross ratio of `C` of the quadruple `q.trans e`. -/
@[simp]
theorem crossRatios_reindex (q : Fin 4 ↪ L') :
    (C.reindex e).crossRatios q = C.crossRatios (q.trans e) :=
  C.crossRatios_eq_of_pointToward_eq e id (pointToward_reindex C e) q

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

variable {C htail hm}

/-- **Contracting a tail keeps the flag points toward other components.** For distinct components
`u` and `w` other than the tail, the flag point on `u` toward `w` does not change. -/
theorem flagPointToward_contractTail {u w : (C.contractTail htail hm).V} (huw : u ≠ w) :
    (C.contractTail htail hm).flagPointToward u w = C.flagPointToward u.val w.val := by
  obtain ⟨e, hu, he⟩ := exists_crosses_of_ne (C := C.contractTail htail hm) huw
  have hflag := sigmaMap_flagPoint_deleteComponent (d := C.data) (v := v) e
  rw [flagPointToward_eq_flagPoint hu he, flagPointToward_eq_flagPoint (e := (e.1.val, e.2))
    ((congrArg Sigma.fst hflag).symm.trans (congrArg Subtype.val hu))
    ((crosses_serreGraph_deleteComponent_iff_of_tail htail).1 he)]
  exact congrArg Sigma.snd hflag

/-- Off the tail and the component `w` that it is attached to, the flag point toward the tail is
the flag point toward `w`. -/
private theorem flagPointToward_tail (htail : ∀ p, (flagPoint C.data p).1 = v ↔ p = p₀)
    {u : C.V} (hu : u ≠ v) (huw : u ≠ (flagPoint C.data (p₀.1, !p₀.2)).1) :
    C.flagPointToward u v = C.flagPointToward u (flagPoint C.data (p₀.1, !p₀.2)).1 := by
  -- The component `w` lies between `u` and the tail, since the path from `u` to `w` avoids the
  -- tail.
  have hbet : (serreGraph C.data).IsBetween u (flagPoint C.data (p₀.1, !p₀.2)).1 v := by
    refine ((C.isTree.isAcyclic.crosses_or_crosses (crosses_flagPoint_of_tail htail)
      (C.isTree.nonempty_path v u)).resolve_right fun h ↦ ?_).isBetween_tgt.symm
    exact (isConvex_compl_singleton_of_tail htail).mem_of_isBetween hu
      (fst_flagPoint_ne_of_tail htail) h.isBetween_src ((htail p₀).2 rfl)
  obtain ⟨e, hue, he⟩ := exists_crosses_of_ne (C := C) huw
  rw [flagPointToward_eq_flagPoint hue he,
    flagPointToward_eq_flagPoint hue (hbet.crosses_of_crosses_left he)]

/-- **Contracting a tail keeps the projections.** The projection of the mark of `l` onto a
component `u` of `C.contractTail htail hm` is its projection onto `u` in `C`. -/
@[simp]
theorem pointToward_contractTail (u : (C.contractTail htail hm).V) (l : L) :
    (C.contractTail htail hm).pointToward u l = C.pointToward u.val l := by
  by_cases hl : (C.marking.point l).1 = v
  · -- The mark lies on the tail, and moves to the attaching point.
    have hpt : (C.contractTail htail hm).marking.point l = attachPoint C.data htail :=
      marking_point_contractTail_of_fst_eq C htail hm hl
    have huv : (C.marking.point l).1 ≠ u.val := hl ▸ u.property.symm
    by_cases huw : u.val = (flagPoint C.data (p₀.1, !p₀.2)).1
    · have hu : ((C.contractTail htail hm).marking.point l).1 = u := by
        rw [hpt, fst_attachPoint]
        exact Subtype.ext huw.symm
      -- The reverse of `p₀` is the branch out of `u` toward the tail.
      have he : (serreGraph C.data).Crosses u.val (C.marking.point l).1 (p₀.1, !p₀.2) := by
        rw [hl, huw]
        exact SerreGraph.crosses_rev.2 (crosses_flagPoint_of_tail htail)
      rw [pointToward_of_fst_eq hu, hpt, pointToward_eq_flagPoint huw.symm he]
      exact congrArg Sigma.snd (sigmaMap_attachPoint htail)
    · have hu : ((C.contractTail htail hm).marking.point l).1 ≠ u := by
        rw [hpt, fst_attachPoint]
        exact fun h ↦ huw (congrArg Subtype.val h).symm
      rw [pointToward_of_fst_ne hu, pointToward_of_fst_ne huv,
        flagPointToward_contractTail (Ne.symm hu), hpt, fst_attachPoint, hl]
      exact (flagPointToward_tail htail u.property huw).symm
  · -- The mark stays where it is.
    have hpt : (C.contractTail htail hm).marking.point l =
        ⟨⟨(C.marking.point l).1, hl⟩, (C.marking.point l).2⟩ :=
      marking_point_contractTail_of_fst_ne C htail hm hl
    by_cases hu : (C.marking.point l).1 = u.val
    · rw [pointToward_of_fst_eq hu, pointToward_of_fst_eq (by rw [hpt]; exact Subtype.ext hu), hpt]
    · have hu' : ((C.contractTail htail hm).marking.point l).1 ≠ u := by
        rw [hpt]
        exact fun h ↦ hu (congrArg Subtype.val h)
      rw [pointToward_of_fst_ne hu, pointToward_of_fst_ne hu',
        flagPointToward_contractTail (Ne.symm hu'), hpt]

/-- **Contracting a tail keeps the cross ratios.** -/
@[simp]
theorem crossRatios_contractTail (q : Fin 4 ↪ L) :
    (C.contractTail htail hm).crossRatios q = C.crossRatios q :=
  (C.crossRatios_eq_of_pointToward_eq (.refl L) Subtype.val pointToward_contractTail q).trans
    (congrArg C.crossRatios (Function.Embedding.trans_refl q))

end ContractTail

/-- **An unstable tree of spheres has a component to contract.** If a tree of spheres with at least
three labels is not stable, it has a component `v` that is either a tail carrying at most one mark,
`p₀` being the only flag point on `v`, or a bridge carrying no mark, `p 0` and `p 1` being the
only flag points on `v`, of two different nodes. These are the hypotheses of Tau Ceti's
`TauCeti.NodalGluing.Marking.contractTail` and `TauCeti.NodalGluing.Marking.contractBridge`. -/
theorem exists_tail_or_bridge_of_not_isStable [Fintype L] (hL : 3 ≤ Fintype.card L)
    (hC : ¬ C.IsStable) :
    ∃ v : C.V,
      (∃ p₀ : C.Flag × Bool, (∀ p, (flagPoint C.data p).1 = v ↔ p = p₀) ∧
        {l | (C.marking.point l).1 = v}.Subsingleton) ∨
      ∃ p : Fin 2 → C.Flag × Bool, (∀ q, (flagPoint C.data q).1 = v ↔ q = p 0 ∨ q = p 1) ∧
        (p 0).1 ≠ (p 1).1 ∧ ∀ l, (C.marking.point l).1 ≠ v := by
  rw [isStable_def, DualGraph.isStable_iff_forall_not_isRationalTail_and_not_isRationalBridge
    (by omega)] at hC
  obtain ⟨v, hv⟩ := not_forall.mp hC
  refine ⟨v, (not_and_or.mp hv).imp (fun ht ↦ ?_) fun hb ↦ ?_⟩
  · obtain ⟨ht, hm⟩ := not_not.mp ht
    obtain ⟨-, p₀, htail⟩ := (isRationalTail_dualGraph_iff _ _).mp ht
    exact ⟨p₀, htail, (numMarkings_dualGraph_le_one_iff _ _).mp hm⟩
  · obtain ⟨hb, hm⟩ := not_not.mp hb
    obtain ⟨-, p, hbridge, hp⟩ := (isRationalBridge_dualGraph_iff _ _).mp hb
    exact ⟨p, hbridge, hp, fun l ↦ (marking_dualGraph _ C.marking l).symm.trans_ne (hm l)⟩

end TreeCurve

end SymplecticGeometry.StableCurve

end
