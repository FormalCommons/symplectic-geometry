/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Basic

/-!
# The components and nodes of a partly smoothed tree of spheres

Smoothing a tree of spheres `C : TreeCurve L` at a set `S : Set C.Flag` of its nodes merges the
components that the nodes of `S` join, and keeps the other nodes. This is the contraction of the
nodes of `S` of its flag-pair data: the components of the smoothed curve are the classes
`TauCeti.NodalGluing.FlagPairData.ContractClass C.data S`, and its remaining nodes are the
flag-pair data `C.data.contractNodes S` on them, whose Serre graph is a tree
(`TauCeti.NodalGluing.isTree_serreGraph_contractNodes` applied to `C.isTree`).

This file adds what a tree of spheres built on the classes needs beyond that general
construction: finitely many classes with decidable equality, and, since the Serre graph of `C` is
connected, a single class when every node is smoothed.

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

/-- Smoothing every node of a tree of spheres leaves a single class. -/
instance : Subsingleton (C.data.ContractClass Set.univ) :=
  ((serreGraph C.data).connected_iff.1 C.isTree.connected).2.subsingleton_collapse_univ _

end TreeCurve

end SymplecticGeometry.StableCurve

end
