/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Collapse
public import TauCeti.Combinatorics.Graph.Serre.Iso
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Collapse

/-!
# Contracting a set of nodes of flag-pair data

Let `d` be flag-pair data and `S : Set Flag` a set of its nodes. Contracting the nodes of `S`
merges the components that they join, and keeps the other nodes. This file sets up this
combinatorics for any `d`.

The half-edges over the nodes of `S` form a reversal-closed set of darts of the Serre graph of `d`
(`TauCeti.NodalGluing.rev_mem_setOf_fst_mem`), and the components of the contracted data are the
vertices of Tau Ceti's collapse of the Serre graph along them,
`TauCeti.NodalGluing.FlagPairData.ContractClass d S`: classes of components joined by chains of
nodes of `S`. A component `i` lies in the class `d.contractClass S i`, and each class has a
chosen base component, `d.contractBase S c`.

The nodes outside `S` join classes: `d.contractNodes S` is the flag-pair data on the classes whose
nodes are the nodes outside `S`, and whose flag points are those of `d`, seen as points over the
classes of their components. Its Serre graph is the collapse
(`TauCeti.NodalGluing.serreGraphContractNodesIso`), so it is a tree when the Serre graph of `d` is
one, by Tau Ceti's `TauCeti.SerreGraph.IsTree.collapse`
(`TauCeti.NodalGluing.isTree_serreGraph_contractNodes`), and a forest when that of `d` is one, by
`TauCeti.SerreGraph.IsAcyclic.collapse` (`TauCeti.NodalGluing.isAcyclic_serreGraph_contractNodes`).
This follows the way
`TauCeti.NodalGluing.serreGraphContractBridgeIso` treats the contraction of one bridge.

When the Serre graph of `d` is a tree, two components lie in the same class exactly when every
node that the path between them crosses is in `S`
(`TauCeti.NodalGluing.FlagPairData.contractClass_eq_iff`).
When it is a forest, between the classes of two components, the path in the graph of classes
crosses a branch of a remaining node exactly when the path in `d` does
(`TauCeti.NodalGluing.crosses_serreGraph_contractNodes_iff`): this is
`TauCeti.SerreGraph.IsAcyclic.crosses_collapse_iff`, carried along the isomorphism. When it is a
forest, the class of a component lies between the classes of two others exactly when some component
of that class lies between them (`TauCeti.NodalGluing.isBetween_serreGraph_contractNodes_iff`), by
`TauCeti.SerreGraph.IsAcyclic.isBetween_collapse_iff`, and the distance between two classes counts
the crossed branches of remaining nodes (`TauCeti.NodalGluing.dist_serreGraph_contractNodes`), by
`TauCeti.SerreGraph.IsAcyclic.dist_collapse`. In a forest each class is a convex set of
components (`TauCeti.NodalGluing.FlagPairData.isConvex_setOf_contractClass_eq`), since the fibres
of the collapse map of a forest are convex
(`TauCeti.SerreGraph.IsAcyclic.isConvex_collapseVertex_preimage_singleton`). Contracting no
node leaves each component in a class of its own
(`TauCeti.NodalGluing.FlagPairData.contractClassEquivOfEmpty`).

## Main definitions

* `TauCeti.NodalGluing.FlagPairData.ContractClass`: the components of `d` with the nodes of `S`
  contracted.
* `TauCeti.NodalGluing.FlagPairData.contractClass`, `TauCeti.NodalGluing.FlagPairData.contractBase`:
  the class of a component, and the base component of a class.
* `TauCeti.NodalGluing.FlagPairData.contractNodes`: the nodes outside `S`, as flag-pair data on the
  classes.
* `TauCeti.NodalGluing.serreGraphContractNodesIso`: the Serre graph of `d.contractNodes S` is the
  collapse.

## Main results

* `TauCeti.NodalGluing.isTree_serreGraph_contractNodes`: contracting nodes of a tree leaves a tree.
* `TauCeti.NodalGluing.isAcyclic_serreGraph_contractNodes`: contracting nodes of a forest leaves a
  forest.
* `TauCeti.NodalGluing.FlagPairData.contractClass_eq_iff`: in a tree, two components lie in the
  same class exactly when every node crossed between them is in `S`.
* `TauCeti.NodalGluing.crosses_serreGraph_contractNodes_iff`: in a forest, the crossings of the
  remaining nodes.
* `TauCeti.NodalGluing.isBetween_serreGraph_contractNodes_iff`: in a forest, betweenness of classes.
* `TauCeti.NodalGluing.dist_serreGraph_contractNodes`: in a forest, distances between classes.
* `TauCeti.NodalGluing.FlagPairData.isConvex_setOf_contractClass_eq`: in a forest, each class is
  a convex set of components.

## References

* J.-P. Serre, *Trees*, Chapter I, §2, for graphs and trees.
* V. Guirardel and G. Levitt, *JSJ decompositions of groups*, Astérisque 395 (2017), §1.4.1, for
  collapse maps.
-/

public section

namespace TauCeti.NodalGluing

open SerreGraph

variable {ι Flag : Type*} {X : ι → Type*}

namespace FlagPairData

variable (d : FlagPairData ι Flag X) (S : Set Flag)

/-! ### The classes of components -/

/-- **The components of `d` with the nodes of `S` contracted**: the vertices of the collapse of its
Serre graph along the half-edges over the nodes of `S`, that is, the classes of components joined
by chains of nodes of `S`. -/
abbrev ContractClass :=
  ((serreGraph d).collapse _ (rev_mem_setOf_fst_mem d S)).V

/-- The class of a component of `d`. -/
def contractClass (i : ι) : d.ContractClass S :=
  (serreGraph d).collapseVertex _ (rev_mem_setOf_fst_mem d S) i

theorem contractClass_def (i : ι) :
    d.contractClass S i = (serreGraph d).collapseVertex _ (rev_mem_setOf_fst_mem d S) i :=
  (rfl)

theorem contractClass_surjective : Function.Surjective (d.contractClass S) :=
  (serreGraph d).collapseVertex_surjective _ _

instance [Finite ι] : Finite (d.ContractClass S) :=
  Finite.of_surjective _ (d.contractClass_surjective S)

instance [Nonempty ι] : Nonempty (d.ContractClass S) :=
  .map (d.contractClass S) inferInstance

/-- The base component of a class: a component of `d` that lies in it. -/
noncomputable def contractBase (c : d.ContractClass S) : ι :=
  Function.surjInv (d.contractClass_surjective S) c

/-- The base component of a class lies in it. -/
@[simp]
theorem contractClass_contractBase (c : d.ContractClass S) :
    d.contractClass S (d.contractBase S c) = c :=
  Function.surjInv_eq _ c

variable {d S}

/-- The two ends of a branch of the Serre graph over a node of `S` lie in the same class. -/
theorem contractClass_src_eq_tgt {e : (serreGraph d).E} (he : e.1 ∈ S) :
    d.contractClass S ((serreGraph d).src e) = d.contractClass S ((serreGraph d).tgt e) :=
  collapseVertex_src_eq_tgt _ he

/-- The two ends of a node of `S` lie in the same class. -/
theorem contractClass_fst_eq_snd {f : Flag} (hf : f ∈ S) :
    d.contractClass S (d.fst f) = d.contractClass S (d.snd f) := by
  rw [← serreGraph_src_false, ← serreGraph_tgt_false]
  exact contractClass_src_eq_tgt (e := (f, false)) hf

/-! ### The remaining nodes -/

variable (d S)

/-- **The remaining nodes of `d` with the nodes of `S` contracted.** The flag-pair data on the
classes whose nodes are the nodes of `d` outside `S`, a remaining node joining the classes of its
two ends. The points over a class `c` are the points of the components of `d` that lie in `c`, and
the flag points of a remaining node are its flag points in `d`. -/
def contractNodes : FlagPairData (d.ContractClass S) {f // f ∉ S}
    (fun c ↦ {x : Σ i, X i // d.contractClass S x.1 = c}) where
  fst f := d.contractClass S (d.fst f)
  snd f := d.contractClass S (d.snd f)
  fstPt f := ⟨⟨d.fst f, d.fstPt f⟩, rfl⟩
  sndPt f := ⟨⟨d.snd f, d.sndPt f⟩, rfl⟩
  flagPointOf_injective' := by
    rintro ⟨f, b⟩ ⟨f', b'⟩ h
    have h' : flagPoint d (f.val, b) = flagPoint d (f'.val, b') := by
      cases b <;> cases b' <;> simp only [flagPointOf_false, flagPointOf_true] at h <;>
        simpa [flagPoint_false, flagPoint_true, fstPoint_def, sndPoint_def] using
          congrArg (fun y ↦ y.2.val) h
    obtain ⟨hf, rfl⟩ := Prod.ext_iff.1 (flagPoint_injective d h')
    exact Prod.ext (Subtype.ext hf) rfl

@[simp]
theorem fst_contractNodes (f : {f // f ∉ S}) :
    (d.contractNodes S).fst f = d.contractClass S (d.fst f) :=
  (rfl)

@[simp]
theorem snd_contractNodes (f : {f // f ∉ S}) :
    (d.contractNodes S).snd f = d.contractClass S (d.snd f) :=
  (rfl)

@[simp]
theorem coe_fstPt_contractNodes (f : {f // f ∉ S}) :
    ((d.contractNodes S).fstPt f).val = ⟨d.fst f, d.fstPt f⟩ :=
  (rfl)

@[simp]
theorem coe_sndPt_contractNodes (f : {f // f ∉ S}) :
    ((d.contractNodes S).sndPt f).val = ⟨d.snd f, d.sndPt f⟩ :=
  (rfl)

end FlagPairData

variable (d : FlagPairData ι Flag X) (S : Set Flag)

/-- A flag point of a remaining node lies over the class of the component of its flag point
in `d`. -/
@[simp]
theorem fst_flagPoint_contractNodes (f : {f // f ∉ S}) (b : Bool) :
    (flagPoint (d.contractNodes S) (f, b)).1 = d.contractClass S (flagPoint d (f.val, b)).1 := by
  cases b <;> simp only [flagPoint_false, flagPoint_true, fstPoint_def, sndPoint_def,
    FlagPairData.fst_contractNodes, FlagPairData.snd_contractNodes]

/-- A flag point of a remaining node is its flag point in `d`. -/
@[simp]
theorem coe_snd_flagPoint_contractNodes (f : {f // f ∉ S}) (b : Bool) :
    (flagPoint (d.contractNodes S) (f, b)).2.val = flagPoint d (f.val, b) := by
  cases b
  · rw [flagPoint_false, flagPoint_false, fstPoint_def, fstPoint_def,
      FlagPairData.coe_fstPt_contractNodes]
  · rw [flagPoint_true, flagPoint_true, sndPoint_def, sndPoint_def,
      FlagPairData.coe_sndPt_contractNodes]

/-- The source of a branch of a remaining node is the class of its source in `d`. -/
theorem serreGraph_contractNodes_src (f : {f // f ∉ S}) (b : Bool) :
    (serreGraph (d.contractNodes S)).src (f, b) =
      d.contractClass S ((serreGraph d).src (f.val, b)) := by
  rw [serreGraph_src, serreGraph_src, fst_flagPoint_contractNodes]

/-- **The Serre graph of the remaining nodes is the collapse.** The Serre graph of
`d.contractNodes S` is the collapse of the Serre graph of `d` along the half-edges over the nodes
of `S`: the classes are the same, and a branch `(f, b)` of a node `f ∉ S` is the branch
`(⟨f, _⟩, b)`. -/
def serreGraphContractNodesIso :
    ((serreGraph d).collapse _ (rev_mem_setOf_fst_mem d S)).Iso
      (serreGraph (d.contractNodes S)) where
  equivV := Equiv.refl _
  equivE :=
    { toFun e := (⟨e.val.1, e.property⟩, e.val.2)
      invFun e := ⟨(e.1.val, e.2), e.1.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  map_src e := ((serreGraph_contractNodes_src d S _ _).trans (d.contractClass_def S _)).trans
    (collapse_src _ _ _ e).symm
  map_rev _ := rfl

@[simp]
theorem serreGraphContractNodesIso_equivV (c : d.ContractClass S) :
    (serreGraphContractNodesIso d S).equivV c = c :=
  (rfl)

@[simp]
theorem serreGraphContractNodesIso_equivE
    (e : ((serreGraph d).collapse _ (rev_mem_setOf_fst_mem d S)).E) :
    (serreGraphContractNodesIso d S).equivE e = (⟨e.val.1, e.property⟩, e.val.2) :=
  (rfl)

@[simp]
theorem coe_serreGraphContractNodesIso_equivE_symm (f : {f // f ∉ S}) (b : Bool) :
    ((serreGraphContractNodesIso d S).equivE.symm (f, b)).val = (f.val, b) :=
  (rfl)

variable {d S}

/-- **Contracting nodes of a tree leaves a tree.** If the Serre graph of `d` is a tree, so is the
Serre graph of the classes and the remaining nodes. -/
theorem isTree_serreGraph_contractNodes (hT : (serreGraph d).IsTree) :
    (serreGraph (d.contractNodes S)).IsTree :=
  (serreGraphContractNodesIso d S).isTree_iff.1 (hT.collapse _ _)

/-- **Contracting nodes of a forest leaves a forest.** If the Serre graph of `d` is acyclic, so is
the Serre graph of the classes and the remaining nodes. -/
theorem isAcyclic_serreGraph_contractNodes (hT : (serreGraph d).IsAcyclic) :
    (serreGraph (d.contractNodes S)).IsAcyclic :=
  (serreGraphContractNodesIso d S).isAcyclic_iff.1 (hT.collapse _ _)

/-- **The crossings of the remaining nodes.** If the Serre graph of `d` is a forest, the path in
the graph of classes from the class of `i` to the class of `j` crosses the branch `(f, b)` of a
remaining node exactly when the path in `d` from `i` to `j` crosses it. -/
theorem crosses_serreGraph_contractNodes_iff (hT : (serreGraph d).IsAcyclic) {i j : ι}
    {f : {f // f ∉ S}} {b : Bool} :
    (serreGraph (d.contractNodes S)).Crosses (d.contractClass S i) (d.contractClass S j)
        (f, b) ↔ (serreGraph d).Crosses i j (f.val, b) :=
  ((serreGraphContractNodesIso d S).crosses_equivV_iff (a := d.contractClass S i)
    (b := d.contractClass S j) (e := ⟨(f.val, b), f.property⟩)).trans hT.crosses_collapse_iff

/-- **Betweenness of classes.** If the Serre graph of `d` is a forest, the class of `k` lies between
the classes of `i` and `j` in the graph of classes exactly when some component in the class of `k`
lies between `i` and `j` in `d`. -/
theorem isBetween_serreGraph_contractNodes_iff (hT : (serreGraph d).IsAcyclic) {i j k : ι} :
    (serreGraph (d.contractNodes S)).IsBetween (d.contractClass S i) (d.contractClass S k)
        (d.contractClass S j) ↔
      ∃ k', d.contractClass S k' = d.contractClass S k ∧ (serreGraph d).IsBetween i k' j :=
  ((serreGraphContractNodesIso d S).isBetween_equivV_iff (a := d.contractClass S i)
    (x := d.contractClass S k) (b := d.contractClass S j)).trans
      hT.isBetween_collapse_iff

/-- **Distances between classes.** If the Serre graph of `d` is a forest, the distance in the
graph of classes between the classes of `i` and `j` is the number of branches crossed from `i` to
`j` in `d` whose node is not in `S`. -/
theorem dist_serreGraph_contractNodes (hT : (serreGraph d).IsAcyclic) (i j : ι) :
    (serreGraph (d.contractNodes S)).dist (d.contractClass S i) (d.contractClass S j) =
      {e : Flag × Bool | (serreGraph d).Crosses i j e ∧ e.1 ∉ S}.ncard :=
  ((serreGraphContractNodesIso d S).dist_equivV (d.contractClass S i) (d.contractClass S j)).trans
    (hT.dist_collapse i j)

namespace FlagPairData

/-- **The components of a class.** If the Serre graph of `d` is a tree, two components lie in the
same class exactly when every node crossed by the path between them is in `S`. -/
theorem contractClass_eq_iff (hT : (serreGraph d).IsTree) {i j : ι} :
    d.contractClass S i = d.contractClass S j ↔
      ∀ e : (serreGraph d).E, (serreGraph d).Crosses i j e → e.1 ∈ S :=
  hT.collapseVertex_eq_iff_forall_crosses

/-- **A class is convex.** If the Serre graph of `d` is a forest, the components in one class
form a convex set of it: a component between two components of the class lies in the class. -/
theorem isConvex_setOf_contractClass_eq (hT : (serreGraph d).IsAcyclic) (c : d.ContractClass S) :
    (serreGraph d).IsConvex {i | d.contractClass S i = c} :=
  hT.isConvex_collapseVertex_preimage_singleton _ (rev_mem_setOf_fst_mem d S) c

/-! ### Contracting no node -/

/-- Contracting the nodes of `S` in a forest merges no components exactly when `S` is empty. -/
theorem contractClass_injective_iff (hT : (serreGraph d).IsAcyclic) :
    Function.Injective (d.contractClass S) ↔ S = ∅ := by
  refine (hT.collapseVertex_injective_iff _ _).trans ?_
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq]
  exact ⟨fun h f ↦ h (f, false), fun h e ↦ h e.1⟩

variable (d)

/-- Contracting no node merges no components. -/
theorem contractClass_empty_injective : Function.Injective (d.contractClass ∅) :=
  (serreGraph d).collapseVertex_empty_injective _

/-- Contracting no node leaves each component in a class of its own: when `S` is empty, taking a
component to its class is a bijection. -/
noncomputable def contractClassEquivOfEmpty (hS : S = ∅) : ι ≃ d.ContractClass S :=
  .ofBijective _ ⟨hS ▸ d.contractClass_empty_injective, d.contractClass_surjective S⟩

@[simp]
theorem contractClassEquivOfEmpty_apply (hS : S = ∅) (i : ι) :
    d.contractClassEquivOfEmpty hS i = d.contractClass S i :=
  (rfl)

@[simp]
theorem contractClassEquivOfEmpty_symm_contractClass (hS : S = ∅) (i : ι) :
    (d.contractClassEquivOfEmpty hS).symm (d.contractClass S i) = i :=
  (d.contractClassEquivOfEmpty hS).symm_apply_eq.2 (d.contractClassEquivOfEmpty_apply hS i).symm

/-- Contracting no node, the base component of the class of a component is that component. -/
@[simp]
theorem contractBase_contractClass_empty (i : ι) :
    d.contractBase ∅ (d.contractClass ∅ i) = i :=
  d.contractClass_empty_injective (d.contractClass_contractBase ∅ _)

end FlagPairData

end TauCeti.NodalGluing

end
