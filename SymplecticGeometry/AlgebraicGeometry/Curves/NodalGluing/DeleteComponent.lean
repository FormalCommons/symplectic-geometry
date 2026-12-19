/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Contraction
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Induce
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Leaf

/-!
# The Serre graph of a curve with a component deleted

Deleting a component `v` from flag-pair data `d` (Tau Ceti's
`TauCeti.NodalGluing.FlagPairData.deleteComponent`) keeps the other components and the nodes
with no branch on `v`. Its Serre graph is therefore the subgraph of `serreGraph d` induced on the
components other than `v` (`TauCeti.NodalGluing.serreGraphDeleteComponentIso`).

When `v` is a tail, it is a leaf of the Serre graph, so the other components form a convex set.
Deleting a tail from a curve whose Serre graph is a tree thus leaves a curve whose Serre graph is a
tree (`TauCeti.NodalGluing.isTree_serreGraph_deleteComponent_of_tail`), and the paths between the
remaining components cross the same branches as before
(`TauCeti.NodalGluing.crosses_serreGraph_deleteComponent_iff_of_tail`).

## Main definitions

* `TauCeti.NodalGluing.serreGraphDeleteComponentIso`: the Serre graph of the deleted data is the
  subgraph of the Serre graph induced on the other components.

## Main results

* `TauCeti.NodalGluing.crosses_flagPoint_of_tail`: the branch of a tail leads to the component
  that the tail is attached to.
* `TauCeti.NodalGluing.isTree_serreGraph_deleteComponent_of_tail`: deleting a tail of a tree of
  components leaves a tree.
* `TauCeti.NodalGluing.crosses_serreGraph_deleteComponent_iff_of_tail`: deleting a tail does not
  change which branches the paths between the other components cross.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.2, for subtrees.
-/

public section

namespace TauCeti.NodalGluing

open SerreGraph

variable {ι Flag : Type*} {X : ι → Type*} (d : FlagPairData ι Flag X) (v : ι)

/-- A branch of `serreGraph d` has both ends off `v` exactly when its node has no branch on `v`. -/
theorem mem_inducedDarts_compl_singleton_iff {p : (serreGraph d).E} :
    p ∈ (serreGraph d).inducedDarts {v}ᶜ ↔ d.fst p.1 ≠ v ∧ d.snd p.1 ≠ v := by
  rw [mem_inducedDarts_iff, fst_ne_and_snd_ne_iff_forall_flagPoint]
  -- The two ends of the branch `p` are the points of its node.
  obtain ⟨f, c⟩ := p
  refine ⟨fun ⟨h₁, h₂⟩ b ↦ ?_, fun h ↦ ⟨h c, h !c⟩⟩
  cases b <;> cases c <;> first | exact h₁ | exact h₂

/-- **The Serre graph of the curve with a component deleted.** The Serre graph of
`d.deleteComponent v` is the subgraph of `serreGraph d` induced on the components other than
`v`: the components are the same, and a branch of a node with no branch on `v` is the same
branch. -/
def serreGraphDeleteComponentIso :
    ((serreGraph d).induce {v}ᶜ).Iso (serreGraph (d.deleteComponent v)) where
  equivV := Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
  equivE :=
    { toFun p := (⟨p.val.1, (mem_inducedDarts_compl_singleton_iff d v).1 p.property⟩, p.val.2)
      invFun p := ⟨(p.1.val, p.2), (mem_inducedDarts_compl_singleton_iff d v).2 p.1.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  map_src p := Subtype.ext
    (congrArg Sigma.fst (sigmaMap_flagPoint_deleteComponent (d := d) (v := v)
      (⟨p.val.1, (mem_inducedDarts_compl_singleton_iff d v).1 p.property⟩, p.val.2)))
  map_rev _ := rfl

/-- The isomorphism `serreGraphDeleteComponentIso` keeps each component. -/
@[simp]
theorem coe_serreGraphDeleteComponentIso_equivV (i : ((serreGraph d).induce {v}ᶜ).V) :
    ((serreGraphDeleteComponentIso d v).equivV i : {i // i ≠ v}).val = i.val :=
  (rfl)

/-- The isomorphism `serreGraphDeleteComponentIso` keeps each branch. -/
@[simp]
theorem serreGraphDeleteComponentIso_equivE (p : ((serreGraph d).induce {v}ᶜ).E) :
    (serreGraphDeleteComponentIso d v).equivE p =
      (⟨p.val.1, (mem_inducedDarts_compl_singleton_iff d v).1 p.property⟩, p.val.2) :=
  (rfl)

variable {d v} {p₀ : Flag × Bool}

/-- The components other than a tail form a convex set of the Serre graph. -/
theorem isConvex_compl_singleton_of_tail (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀) :
    (serreGraph d).IsConvex {v}ᶜ :=
  isConvex_compl_singleton_of_subsingleton fun p hp q hq ↦
    ((htail p).1 hp).trans ((htail q).1 hq).symm

/-- The branch `p₀` of a tail `v` goes from `v` to the component that the tail is attached to,
the component of the other point of its node. -/
theorem crosses_flagPoint_of_tail (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀) :
    (serreGraph d).Crosses v (flagPoint d (p₀.1, !p₀.2)).1 p₀ := by
  have hp₀ : (flagPoint d p₀).1 = v := (htail p₀).2 rfl
  have h := SerreGraph.crosses_src_tgt (Γ := serreGraph d) (e := p₀)
    (by rw [serreGraph_src, serreGraph_tgt, hp₀]; exact (fst_flagPoint_ne_of_tail htail).symm)
  rwa [serreGraph_src, serreGraph_tgt, hp₀] at h

/-- **Deleting a tail of a tree leaves a tree.** If the Serre graph of `d` is a tree and `v` is a
tail, the Serre graph of `d.deleteComponent v` is a tree. -/
theorem isTree_serreGraph_deleteComponent_of_tail (hT : (serreGraph d).IsTree)
    (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀) :
    (serreGraph (d.deleteComponent v)).IsTree :=
  (serreGraphDeleteComponentIso d v).isTree_iff.1
    (hT.induce (isConvex_compl_singleton_of_tail htail) ⟨_, fst_flagPoint_ne_of_tail htail⟩)

/-- **Deleting a tail keeps the crossings.** For a tail `v` and components `a`, `b` other than `v`,
a branch of the curve with `v` deleted is crossed from `a` to `b` exactly when the same branch of
`d` is. -/
theorem crosses_serreGraph_deleteComponent_iff_of_tail
    (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀) {a b : {i // i ≠ v}}
    {p : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v} × Bool} :
    (serreGraph (d.deleteComponent v)).Crosses a b p ↔
      (serreGraph d).Crosses a.val b.val (p.1.val, p.2) :=
  ((serreGraphDeleteComponentIso d v).symm.crosses_equivV_iff (a := a) (b := b) (e := p)).symm.trans
    (isConvex_compl_singleton_of_tail htail).crosses_induce_iff

end TauCeti.NodalGluing

end
