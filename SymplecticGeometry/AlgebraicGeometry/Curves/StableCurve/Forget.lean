/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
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

A tree of spheres with at least three labels that is not stable always has a component to
contract (`TreeCurve.exists_tail_or_bridge_of_not_isStable`): a tail, attached by a single node,
with at most one mark, or a bridge, attached by two different nodes, with no mark. This is Tau
Ceti's criterion
`TauCeti.DualGraph.isStable_iff_forall_not_isRationalTail_and_not_isRationalBridge` in the
stable range, applied to the dual graph of the curve, whose components all have genus zero.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.reindex`: a tree of spheres with the marks outside the
  range of an embedding of labels forgotten.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reindex_refl`,
  `SymplecticGeometry.StableCurve.TreeCurve.reindex_reindex`: forgetting no mark changes
  nothing, and forgetting marks twice is forgetting them along the composite embedding.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_reindex`: forgetting marks does not
  change the projections of the remaining marks.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_reindex`: forgetting marks does not change
  the cross ratios of the remaining labels.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_tail_or_bridge_of_not_isStable`: an unstable
  tree of spheres with at least three labels has a tail with at most one mark or a bridge with no
  mark.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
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
    (C.reindex e).crossRatios q = C.crossRatios (q.trans e) := by
  obtain ⟨v, hv⟩ := C.exists_injOn_compl_pointToward (q.trans e)
  rw [crossRatios_eq_crossRatioExtend hv,
    crossRatios_eq_crossRatioExtend (C := C.reindex e) (v := v) (k := 3) (by simpa using hv)]
  simp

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
