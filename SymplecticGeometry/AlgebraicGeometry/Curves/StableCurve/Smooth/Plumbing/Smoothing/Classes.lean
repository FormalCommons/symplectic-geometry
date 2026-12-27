/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree

/-!
# The components and nodes of a partly smoothed tree of spheres

Smoothing a tree of spheres `C : TreeCurve L` at a set `S : Set C.Flag` of its nodes merges the
components that the nodes of `S` join, and keeps the other nodes. This is the contraction of the
nodes of `S` of its flag-pair data: the components of the smoothed curve are the classes
`TauCeti.NodalGluing.FlagPairData.ContractClass C.data S`, and its remaining nodes are the
flag-pair data `C.data.contractNodes S` on them, whose Serre graph is a tree
(`TauCeti.NodalGluing.isTree_serreGraph_contractNodes` applied to `C.isTree`).

This file adds what a tree of spheres built on the classes needs beyond that general
construction: finitely many classes with decidable equality, and the facts that hold because the
Serre graph of `C` is a tree without being passed as a hypothesis. Smoothing no node leaves each
component in a class of its own, whose base component is that component
(`SymplecticGeometry.StableCurve.TreeCurve.contractBase_contractClass_empty`), and smoothing every
node leaves a single class.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix D][McDuffSalamon2012]
-/

public section

namespace SymplecticGeometry.StableCurve

open TauCeti TauCeti.NodalGluing

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L) (S : Set C.Flag)

noncomputable instance : Fintype (C.data.ContractClass S) :=
  Fintype.ofFinite _

noncomputable instance : DecidableEq (C.data.ContractClass S) :=
  Classical.decEq _

/-- Smoothing no node of a tree of spheres, the base component of the class of a component is
that component. -/
@[simp]
theorem contractBase_contractClass_empty (v : C.V) :
    C.data.contractBase ∅ (C.data.contractClass ∅ v) = v :=
  NodalGluing.contractBase_contractClass_empty C.isTree.isAcyclic v

/-- Smoothing every node of a tree of spheres leaves a single class. -/
instance : Subsingleton (C.data.ContractClass Set.univ) :=
  subsingleton_contractClass_univ ((serreGraph C.data).connected_iff.1 C.isTree.connected).2

end TreeCurve

end SymplecticGeometry.StableCurve

end
