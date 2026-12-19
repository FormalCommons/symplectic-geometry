/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Contraction
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Collapse
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Collapse
import SymplecticGeometry.Data.Sigma.Basic

/-!
# The Serre graph of a curve with a bridge contracted

Let `v` be a bridge of flag-pair data `d`: a component carrying exactly two branches, `p 0` and
`p 1`, of two different nodes. Contracting it (Tau Ceti's
`TauCeti.NodalGluing.FlagPairData.contractBridge`) deletes `v` and its two nodes and glues the two
attaching points into a new node `none`. The flag points of the new node are the two attaching
points (`TauCeti.NodalGluing.flagPoint_contractBridge_none`), and each old node keeps its flag
points (`TauCeti.NodalGluing.sigmaMap_flagPoint_contractBridge_some`).

On Serre graphs, contracting the bridge is the collapse of the edge of the node `(p 0).1`:
collapsing that edge merges `v` with the component on the other side of the node,
and the two branches of the node `(p 1).1` become the two branches of the new node.

So the Serre graph of the contracted data is isomorphic to the collapse of `serreGraph d` along
the two branches of the node `(p 0).1` (`TauCeti.NodalGluing.serreGraphContractBridgeIso`), and
since the collapse of a tree is a tree (Tau Ceti's `TauCeti.SerreGraph.IsTree.collapse`),
contracting a bridge of a curve whose Serre graph is a tree leaves a curve whose Serre graph is a
tree (`TauCeti.NodalGluing.isTree_serreGraph_contractBridge`).

In a forest, collapsing edges does not change which of the other darts are crossed between two
vertices (`TauCeti.SerreGraph.IsAcyclic.crosses_collapse_iff`). So when the Serre graph of `d` is a
forest, the paths between the remaining components of the contracted curve cross the branches of
the old nodes that the paths of `d` cross
(`TauCeti.NodalGluing.crosses_serreGraph_contractBridge_some_iff`), and they cross the branch of
the new node at the attaching point `k` exactly when the path of `d` crosses the branch from the
component of that attaching point into the bridge
(`TauCeti.NodalGluing.crosses_serreGraph_contractBridge_none_iff`): a path through the bridge
enters it along one of its nodes and leaves it along the other. This is the counterpart for a
bridge of `TauCeti.NodalGluing.crosses_serreGraph_deleteComponent_iff_of_tail`.

## Main definitions

* `TauCeti.NodalGluing.serreGraphContractBridgeIso`: the collapse of the Serre graph along the
  first node of the bridge is the Serre graph of the contracted data.

## Main results

* `TauCeti.NodalGluing.false_of_tail_of_bridge`: no component is both a tail and a bridge.
* `TauCeti.NodalGluing.exists_bridgeAttachPoint_eq`: the attaching points of a bridge do not
  depend on the order in which its two nodes are listed.
* `TauCeti.NodalGluing.flagPoint_contractBridge_none`,
  `TauCeti.NodalGluing.sigmaMap_flagPoint_contractBridge_some`: the flag points of the new node
  and of the old nodes of the contracted data.
* `TauCeti.NodalGluing.isTree_serreGraph_contractBridge`: contracting a bridge of a tree of
  components leaves a tree.
* `TauCeti.NodalGluing.crosses_serreGraph_contractBridge_iff`: in a forest, a branch of the
  contracted curve is crossed between two remaining components exactly when the branch of `d`
  that the isomorphism sends to it is.
* `TauCeti.NodalGluing.crosses_serreGraph_contractBridge_some_iff`,
  `TauCeti.NodalGluing.crosses_serreGraph_contractBridge_none_iff`: the same for the branches of the
  old nodes and of the new node, in terms of the branches of `d`.

## References

* J.-P. Serre, *Trees*, Chapter I, §2, for graphs, trees and their edges.
* V. Guirardel and G. Levitt, *JSJ decompositions of groups*, Astérisque 395 (2017), §1.4.1, for
  collapse maps.
-/

public section

namespace TauCeti.NodalGluing

open SerreGraph

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {v : ι}
  {p : Fin 2 → Flag × Bool}

variable (d) in
/-- The two branches of a node form a reversal-closed set of darts of the Serre graph. -/
theorem rev_mem_setOf_fst_eq (f : Flag) :
    ∀ e ∈ {e : (serreGraph d).E | e.1 = f},
      (serreGraph d).rev e ∈ {e : (serreGraph d).E | e.1 = f} :=
  fun _ he ↦ he

/-- **No component is both a tail and a bridge**: a tail carries a single flag point, and a bridge
two flag points of different nodes. -/
theorem false_of_tail_of_bridge {p₀ : Flag × Bool} (htail : ∀ q, (flagPoint d q).1 = v ↔ q = p₀)
    (hbridge : ∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1) :
    False :=
  hp <| congrArg Prod.fst <| ((htail _).mp ((hbridge _).mpr (.inl rfl))).trans
    ((htail _).mp ((hbridge _).mpr (.inr rfl))).symm

variable (hbridge : ∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1)

/-! ### Attaching points of a bridge -/

/-- **The attaching points of a bridge do not depend on the order of its nodes.** If `p` and `p'`
list the flag points of the same bridge, each attaching point for `p` is an attaching point for
`p'`. -/
theorem exists_bridgeAttachPoint_eq {p' : Fin 2 → Flag × Bool}
    (hbridge' : ∀ q, (flagPoint d q).1 = v ↔ q = p' 0 ∨ q = p' 1) (hp' : (p' 0).1 ≠ (p' 1).1)
    (k : Fin 2) : ∃ k', bridgeAttachPoint d hbridge hp k = bridgeAttachPoint d hbridge' hp' k' := by
  have hk : (flagPoint d (p k)).1 = v := (hbridge _).mpr (by fin_cases k <;> simp)
  have hinj : Function.Injective
      (Sigma.map (Subtype.val : {i // i ≠ v} → ι) fun i ↦ (id : X i → X i)) :=
    Sigma.map_val_injective
  rcases (hbridge' _).mp hk with h | h
  · exact ⟨0, hinj (by rw [sigmaMap_bridgeAttachPoint, sigmaMap_bridgeAttachPoint, h])⟩
  · exact ⟨1, hinj (by rw [sigmaMap_bridgeAttachPoint, sigmaMap_bridgeAttachPoint, h])⟩

/-! ### Flag points of the contracted data -/

/-- The new node `none` of the curve with a bridge contracted has the two attaching points of the
bridge as its flag points. -/
@[simp]
theorem flagPoint_contractBridge_none (b : Bool) :
    flagPoint (d.contractBridge hbridge hp) (none, b) =
      bridgeAttachPoint d hbridge hp (bif b then 1 else 0) := by
  cases b <;> simp [fstPoint_selfClutch_none, sndPoint_selfClutch_none]

/-- The old nodes of the curve with a bridge contracted keep their flag points: on the
normalization of `d`, the flag point of a branch `(some f, c)` is the flag point of `(f, c)`. -/
theorem sigmaMap_flagPoint_contractBridge_some
    (f : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v}) (c : Bool) :
    Sigma.map Subtype.val (fun _ ↦ id) (flagPoint (d.contractBridge hbridge hp) (some f, c)) =
      flagPoint d (f.val, c) := by
  rw [flagPoint_selfClutch_some, sigmaMap_flagPoint_deleteComponent]

/-! ### The Serre graph of the contracted data -/

open scoped Classical in
/-- The component of the contracted curve that a component of `d` lies in: itself, or, for the
bridge, the component that the node `(p 0).1` attaches it to. -/
private noncomputable def contractBridgeVertex (i : ι) : {i // i ≠ v} :=
  if h : i = v then (bridgeAttachPoint d hbridge hp 0).1 else ⟨i, h⟩

private theorem contractBridgeVertex_of_ne {i : ι} (h : i ≠ v) :
    contractBridgeVertex hbridge hp i = ⟨i, h⟩ :=
  (dite_eq_right h)

private theorem contractBridgeVertex_self :
    contractBridgeVertex hbridge hp v = (bridgeAttachPoint d hbridge hp 0).1 :=
  dite_eq_left rfl

/-- The two components joined by the node `(p 0).1` lie in the same component of the contracted
curve. -/
private theorem contractBridgeVertex_flagPoint_zero (b : Bool) :
    contractBridgeVertex hbridge hp (flagPoint d ((p 0).1, b)).1 =
      (bridgeAttachPoint d hbridge hp 0).1 := by
  by_cases hb : b = (p 0).2
  · rw [hb, Prod.mk.eta, (hbridge _).2 (.inl rfl), contractBridgeVertex_self]
  · rw [Bool.eq_not.2 hb, contractBridgeVertex_of_ne hbridge hp
      (fst_flagPoint_ne_of_bridge hbridge hp 0)]
    exact Subtype.ext (coe_fst_bridgeAttachPoint hbridge hp 0).symm

/-- A component of `d` and the component of the contracted curve that it lies in have the same
class in the collapse along the node `(p 0).1`. -/
private theorem collapseVertex_contractBridgeVertex (i : ι) :
    (serreGraph d).collapseVertex _ (rev_mem_setOf_fst_eq d (p 0).1)
        (contractBridgeVertex hbridge hp i).val =
      (serreGraph d).collapseVertex _ (rev_mem_setOf_fst_eq d (p 0).1) i := by
  by_cases hi : i = v
  · subst hi
    convert (collapseVertex_src_eq_tgt (rev_mem_setOf_fst_eq d (p 0).1)
      (e := p 0) rfl).symm using 2
    · rw [serreGraph_tgt, contractBridgeVertex_self, coe_fst_bridgeAttachPoint]
    · rw [serreGraph_src, (hbridge _).2 (.inl rfl)]
  · rw [contractBridgeVertex_of_ne hbridge hp hi]

open scoped Classical in
/-- The branch of the contracted curve that a branch of a node other than `(p 0).1` becomes:
itself, or, for the node `(p 1).1`, a branch of the new node. -/
private noncomputable def contractBridgeDart (e : Flag × Bool) (he : e.1 ≠ (p 0).1) :
    Option {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v} × Bool :=
  if h : e.1 = (p 1).1 then (none, e.2 ^^ (p 1).2)
  else (some ⟨e.1, (fst_ne_and_snd_ne_iff_of_bridge hbridge _).2 ⟨he, h⟩⟩, e.2)

private theorem contractBridgeDart_of_eq {e : Flag × Bool} (he : e.1 ≠ (p 0).1)
    (h : e.1 = (p 1).1) : contractBridgeDart hbridge e he = (none, e.2 ^^ (p 1).2) :=
  dite_eq_left h

private theorem contractBridgeDart_of_ne {e : Flag × Bool} (he : e.1 ≠ (p 0).1)
    (h : e.1 ≠ (p 1).1) : contractBridgeDart hbridge e he =
      (some ⟨e.1, (fst_ne_and_snd_ne_iff_of_bridge hbridge _).2 ⟨he, h⟩⟩, e.2) :=
  dite_eq_right h

variable (p) in
/-- The branch of a node other than `(p 0).1` that a branch of the contracted curve comes from. -/
private def contractBridgeDartInv : Option {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v} × Bool →
    Flag × Bool
  | (none, b) => ((p 1).1, b ^^ (p 1).2)
  | (some f, b) => (f.val, b)

include hbridge hp in
private theorem fst_contractBridgeDartInv_ne
    (x : Option {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v} × Bool) :
    (contractBridgeDartInv p x).1 ≠ (p 0).1 := by
  obtain ⟨_ | f, b⟩ := x
  · exact fun h ↦ hp h.symm
  · exact ((fst_ne_and_snd_ne_iff_of_bridge hbridge _).1 f.property).1

private theorem contractBridgeDartInv_contractBridgeDart (e : Flag × Bool) (he : e.1 ≠ (p 0).1) :
    contractBridgeDartInv p (contractBridgeDart hbridge e he) = e := by
  by_cases h : e.1 = (p 1).1
  · rw [contractBridgeDart_of_eq hbridge he h, contractBridgeDartInv, ← h]
    simp
  · rw [contractBridgeDart_of_ne hbridge he h, contractBridgeDartInv]

private theorem contractBridgeDart_contractBridgeDartInv
    (x : Option {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v} × Bool) :
    contractBridgeDart hbridge (contractBridgeDartInv p x)
      (fst_contractBridgeDartInv_ne hbridge hp x) = x := by
  obtain ⟨_ | f, b⟩ := x
  · exact (contractBridgeDart_of_eq hbridge (e := ((p 1).1, b ^^ (p 1).2)) _ rfl).trans
      (by simp)
  · exact contractBridgeDart_of_ne hbridge (e := (f.val, b)) _
      ((fst_ne_and_snd_ne_iff_of_bridge hbridge _).1 f.property).2

/-- The two branches of a node become the two branches of a node. -/
private theorem contractBridgeDart_not (e : Flag × Bool) (he : e.1 ≠ (p 0).1) :
    contractBridgeDart hbridge (e.1, !e.2) he =
      ((contractBridgeDart hbridge e he).1, !(contractBridgeDart hbridge e he).2) := by
  by_cases h : e.1 = (p 1).1
  · rw [contractBridgeDart_of_eq hbridge (e := (e.1, !e.2)) he h,
      contractBridgeDart_of_eq hbridge he h]
    simp
  · rw [contractBridgeDart_of_ne hbridge (e := (e.1, !e.2)) he h,
      contractBridgeDart_of_ne hbridge he h]

/-- A branch of `d` and the branch of the contracted curve that it becomes start on the same
component of the contracted curve. -/
private theorem src_contractBridgeDart (e : Flag × Bool) (he : e.1 ≠ (p 0).1) :
    (serreGraph (d.contractBridge hbridge hp)).src (contractBridgeDart hbridge e he) =
      contractBridgeVertex hbridge hp ((serreGraph d).src e) := by
  rw [serreGraph_src]
  obtain ⟨f, b⟩ := e
  by_cases h : f = (p 1).1
  · subst h
    rw [contractBridgeDart_of_eq hbridge he rfl, serreGraph_src]
    by_cases hb : b = (p 1).2
    · subst hb
      rw [Prod.mk.eta, (hbridge _).2 (.inr rfl), contractBridgeVertex_self, Bool.xor_self,
        flagPoint_false, fstPoint_selfClutch_none, point_bridgeAttachMarking_inr]
    · rw [Bool.eq_not.2 hb, Bool.not_xor_self, flagPoint_true, sndPoint_selfClutch_none,
        point_bridgeAttachMarking_inr, contractBridgeVertex_of_ne hbridge hp
          (fst_flagPoint_ne_of_bridge hbridge hp 1)]
      exact Subtype.ext (coe_fst_bridgeAttachPoint hbridge hp 1)
  · rw [contractBridgeDart_of_ne hbridge he h, serreGraph_src]
    have hf := (fst_ne_and_snd_ne_iff_of_bridge hbridge f).2 ⟨he, h⟩
    have hv := congrArg Sigma.fst (sigmaMap_flagPoint_contractBridge_some hbridge hp ⟨f, hf⟩ b)
    refine Subtype.ext ?_
    rw [contractBridgeVertex_of_ne hbridge hp]
    · exact hv
    · rw [← hv]
      exact (flagPoint (d.contractBridge hbridge hp) (some ⟨f, hf⟩, b)).1.property

variable (d) in
/-- **The Serre graph of the curve with a bridge contracted.** Collapsing the edge of the node
`(p 0).1` of the bridge `v` in `serreGraph d` gives the Serre graph of `d.contractBridge`: the
class of a component `i ≠ v` is `i`, the class of `v` is the component that the node `(p 0).1`
attaches it to, a branch of a node other than the two nodes of the bridge is the same branch, and
the branch `p 1` and its reverse are the branches `(none, false)` and `(none, true)` of the new
node. -/
noncomputable def serreGraphContractBridgeIso :
    ((serreGraph d).collapse _ (rev_mem_setOf_fst_eq d (p 0).1)).Iso
      (serreGraph (d.contractBridge hbridge hp)) where
  equivV :=
    { toFun := collapseLift _ (contractBridgeVertex hbridge hp) fun e he ↦ by
        obtain ⟨f, b⟩ := e
        obtain rfl : f = (p 0).1 := he
        exact (contractBridgeVertex_flagPoint_zero hbridge hp b).trans
          (contractBridgeVertex_flagPoint_zero hbridge hp !b).symm
      invFun i := (serreGraph d).collapseVertex _ _ i.val
      left_inv x := by
        obtain ⟨i, rfl⟩ := (serreGraph d).collapseVertex_surjective _ _ x
        exact (congrArg (fun j : {j // j ≠ v} ↦ (serreGraph d).collapseVertex _ _ j.val)
          (collapseLift_collapseVertex _ _ _ i)).trans
          (collapseVertex_contractBridgeVertex hbridge hp i)
      right_inv i := by
        dsimp only
        exact (collapseLift_collapseVertex _ _ _ _).trans
          (contractBridgeVertex_of_ne hbridge hp i.property) }
  equivE :=
    { toFun e := contractBridgeDart hbridge e.val e.property
      invFun x := ⟨contractBridgeDartInv p x, fst_contractBridgeDartInv_ne hbridge hp x⟩
      left_inv e := Subtype.ext (contractBridgeDartInv_contractBridgeDart hbridge e.val e.property)
      right_inv := contractBridgeDart_contractBridgeDartInv hbridge hp }
  map_src e := by
    simp only [Equiv.coe_fn_mk, collapse_src]
    exact (src_contractBridgeDart hbridge hp e.val e.property).trans
      (collapseLift_collapseVertex (rev_mem_setOf_fst_eq d (p 0).1)
        (contractBridgeVertex hbridge hp) _ _).symm
  map_rev e := contractBridgeDart_not hbridge e.val e.property

/-- The isomorphism `serreGraphContractBridgeIso` keeps each component other than the bridge. -/
@[simp]
theorem serreGraphContractBridgeIso_equivV_collapseVertex_of_ne {i : ι} (hi : i ≠ v) :
    (serreGraphContractBridgeIso d hbridge hp).equivV ((serreGraph d).collapseVertex _ _ i) =
      ⟨i, hi⟩ :=
  (collapseLift_collapseVertex (rev_mem_setOf_fst_eq d (p 0).1) (contractBridgeVertex hbridge hp) _
    i).trans (contractBridgeVertex_of_ne hbridge hp hi)

/-- The isomorphism `serreGraphContractBridgeIso` sends the bridge to the component of its first
attaching point. -/
@[simp]
theorem serreGraphContractBridgeIso_equivV_collapseVertex_self :
    (serreGraphContractBridgeIso d hbridge hp).equivV ((serreGraph d).collapseVertex _ _ v) =
      (bridgeAttachPoint d hbridge hp 0).1 :=
  (collapseLift_collapseVertex (rev_mem_setOf_fst_eq d (p 0).1) (contractBridgeVertex hbridge hp) _
    v).trans (contractBridgeVertex_self hbridge hp)

/-- The inverse of `serreGraphContractBridgeIso` sends a component to its class. -/
@[simp]
theorem serreGraphContractBridgeIso_equivV_symm_apply (i : {i // i ≠ v}) :
    (serreGraphContractBridgeIso d hbridge hp).equivV.symm i =
      (serreGraph d).collapseVertex _ _ i.val := by
  rfl

/-- The isomorphism `serreGraphContractBridgeIso` keeps each branch of a node other than the two
nodes of the bridge. -/
@[simp]
theorem serreGraphContractBridgeIso_equivE_of_ne
    (e : ((serreGraph d).collapse _ (rev_mem_setOf_fst_eq d (p 0).1)).E)
    (h : e.val.1 ≠ (p 1).1) :
    (serreGraphContractBridgeIso d hbridge hp).equivE e =
      (some ⟨e.val.1, (fst_ne_and_snd_ne_iff_of_bridge hbridge _).2 ⟨e.property, h⟩⟩, e.val.2) :=
  (dite_eq_right h)

/-- The isomorphism `serreGraphContractBridgeIso` sends a branch `((p 1).1, b)` of the second node
of the bridge to the branch `b ^^ (p 1).2` of the new node: `p 1` to `(none, false)` and its
reverse to `(none, true)`. -/
@[simp]
theorem serreGraphContractBridgeIso_equivE_of_eq
    (e : ((serreGraph d).collapse _ (rev_mem_setOf_fst_eq d (p 0).1)).E)
    (h : e.val.1 = (p 1).1) :
    (serreGraphContractBridgeIso d hbridge hp).equivE e = (none, e.val.2 ^^ (p 1).2) :=
  (dite_eq_left h)

/-- The inverse of `serreGraphContractBridgeIso` sends a branch of an old node to itself. -/
@[simp]
theorem coe_serreGraphContractBridgeIso_equivE_symm_some
    (f : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v}) (b : Bool) :
    ((serreGraphContractBridgeIso d hbridge hp).equivE.symm (some f, b)).val = (f.val, b) :=
  (rfl)

/-- The inverse of `serreGraphContractBridgeIso` sends the branch `b` of the new node to the
branch `b ^^ (p 1).2` of the second node of the bridge. -/
@[simp]
theorem coe_serreGraphContractBridgeIso_equivE_symm_none (b : Bool) :
    ((serreGraphContractBridgeIso d hbridge hp).equivE.symm (none, b)).val =
      ((p 1).1, b ^^ (p 1).2) :=
  (rfl)

variable {hbridge hp} in
/-- **Contracting a bridge of a tree leaves a tree.** If the Serre graph of `d` is a tree and `v`
is a bridge, the Serre graph of `d.contractBridge hbridge hp` is a tree. -/
theorem isTree_serreGraph_contractBridge (hT : (serreGraph d).IsTree) :
    (serreGraph (d.contractBridge hbridge hp)).IsTree :=
  (serreGraphContractBridgeIso d hbridge hp).isTree_iff.1 (hT.collapse _ _)

variable {hbridge hp}

/-- **Contracting a bridge of a forest keeps the crossings.** If the Serre graph of `d` is a forest,
a branch `x` of the curve with the bridge `v` contracted is crossed from `a` to `b` exactly when the
branch of `d` that `serreGraphContractBridgeIso` sends to `x` is crossed from `a` to `b`. -/
theorem crosses_serreGraph_contractBridge_iff (hT : (serreGraph d).IsAcyclic)
    {a b : {i // i ≠ v}} {x : (serreGraph (d.contractBridge hbridge hp)).E} :
    (serreGraph (d.contractBridge hbridge hp)).Crosses a b x ↔
      (serreGraph d).Crosses a.val b.val
        ((serreGraphContractBridgeIso d hbridge hp).equivE.symm x).val := by
  have h := (serreGraphContractBridgeIso d hbridge hp).crosses_equivV_iff
    (a := (serreGraph d).collapseVertex _ (rev_mem_setOf_fst_eq d (p 0).1) a.val)
    (b := (serreGraph d).collapseVertex _ (rev_mem_setOf_fst_eq d (p 0).1) b.val)
    (e := (serreGraphContractBridgeIso d hbridge hp).equivE.symm x)
  rw [serreGraphContractBridgeIso_equivV_collapseVertex_of_ne hbridge hp a.property,
    serreGraphContractBridgeIso_equivV_collapseVertex_of_ne hbridge hp b.property,
    Equiv.apply_symm_apply] at h
  exact h.trans hT.crosses_collapse_iff

/-- **Contracting a bridge of a forest keeps the crossings of the old branches.** If the Serre
graph of `d` is a forest, a branch `(some f, c)` of a node of the contracted curve that was a node
of `d` is crossed from `a` to `b` exactly when the branch `(f, c)` of `d` is. -/
theorem crosses_serreGraph_contractBridge_some_iff (hT : (serreGraph d).IsAcyclic)
    {a b : {i // i ≠ v}} {f : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v}} {c : Bool} :
    (serreGraph (d.contractBridge hbridge hp)).Crosses a b (some f, c) ↔
      (serreGraph d).Crosses a.val b.val (f.val, c) := by
  refine (crosses_serreGraph_contractBridge_iff hT).trans ?_
  rw [coe_serreGraphContractBridgeIso_equivE_symm_some]

/-- **Contracting a bridge of a forest keeps the crossings through the bridge.** If the Serre
graph of `d` is a forest, the branch of the new node whose flag point is the attaching point `k` is
crossed from `a` to `b` exactly when the branch `((p k).1, !(p k).2)` of `d`, from the component
of the attaching point `k` into the bridge, is. -/
theorem crosses_serreGraph_contractBridge_none_iff (hT : (serreGraph d).IsAcyclic)
    {a b : {i // i ≠ v}} {c : Bool} (k : Fin 2)
    (hc : flagPoint (d.contractBridge hbridge hp) (none, c) = bridgeAttachPoint d hbridge hp k) :
    (serreGraph (d.contractBridge hbridge hp)).Crosses a b (none, c) ↔
      (serreGraph d).Crosses a.val b.val ((p k).1, !(p k).2) := by
  refine (crosses_serreGraph_contractBridge_iff hT).trans ?_
  rw [coe_serreGraphContractBridgeIso_equivE_symm_none]
  cases c
  · rw [flagPoint_false, fstPoint_selfClutch_none, point_bridgeAttachMarking_inr] at hc
    obtain rfl := bridgeAttachPoint_injective hbridge hp hc
    -- A path through the bridge enters it along one node and leaves it along the other.
    rw [Bool.false_xor, Prod.mk.eta, ← serreGraph_rev]
    exact crosses_iff_crosses_rev_of_forall_src_eq
      (fun q ↦ (serreGraph_src q).symm ▸ hbridge q) a.property b.property
  · rw [flagPoint_true, sndPoint_selfClutch_none, point_bridgeAttachMarking_inr] at hc
    obtain rfl := bridgeAttachPoint_injective hbridge hp hc
    rw [Bool.true_xor]

end TauCeti.NodalGluing

end
