/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
import SymplecticGeometry.Combinatorics.Graph.Serre.Collapse

/-!
# Isomorphisms of nodal curves and the classes of contracted nodes

Let `e : TauCeti.NodalGluing.Iso I n d d'` be an isomorphism of nodal curves with connected
components, and let `S` and `S'` be sets of nodes of `d` and `d'` that the node map `e.edgeEquiv`
matches. Then `e` carries the classes of components of `d` joined by nodes of `S` bijectively onto
those of `d'` joined by nodes of `S'`, the class of a component `i` going to the class of
`e.vertexEquiv i` (`TauCeti.NodalGluing.Iso.contractClassEquiv`). The classes are the vertices of
collapses of the Serre graphs, and the bijection is the map on vertices of the isomorphism of
collapses `TauCeti.SerreGraph.Iso.collapse` induced by `e.toSerreGraphIso`.

When the contracted nodes are the nodes that are smoothed, the classes are the components of the
smoothed curve, as in McDuff–Salamon [McDuffSalamon2012, Appendix D]. The bijection here is the
combinatorial part of carrying such a smoothing along an isomorphism of nodal curves.

## Main definitions

* `TauCeti.NodalGluing.Iso.contractClassEquiv`: the bijection of classes of components induced by
  an isomorphism of nodal curves that matches the contracted nodes.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open scoped ContDiff

namespace TauCeti.NodalGluing

open SerreGraph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, ConnectedSpace (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)] [∀ i, ConnectedSpace (X' i)]
  {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'} {S : Set Flag} {S' : Set Flag'}

namespace Iso

/-- An isomorphism whose node map matches the nodes of `S` with those of `S'` maps the branches
over `S` exactly onto the branches over `S'`. -/
private theorem toSerreGraphIso_equivE_mem_iff (e : Iso I n d d')
    (h : ∀ f, e.edgeEquiv f ∈ S' ↔ f ∈ S) (p : (serreGraph d).E) :
    e.toSerreGraphIso.equivE p ∈ {q : (serreGraph d').E | q.1 ∈ S'} ↔
      p ∈ {q : (serreGraph d).E | q.1 ∈ S} := by
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, toSerreGraphIso_equivE]
  exact (congrArg (· ∈ S') (e.fst_branchEquiv p)).to_iff.trans (h p.1)

/-- **The classes of contracted nodes carried along an isomorphism.** An isomorphism `e` of nodal
curves whose node map sends the nodes of `S` exactly onto the nodes of `S'` induces a bijection
from the classes of components of `d` joined by nodes of `S` to the classes of components of `d'`
joined by nodes of `S'`. -/
def contractClassEquiv (e : Iso I n d d') (h : ∀ f, e.edgeEquiv f ∈ S' ↔ f ∈ S) :
    d.ContractClass S ≃ d'.ContractClass S' :=
  (e.toSerreGraphIso.collapse (rev_mem_setOf_fst_mem d S) (rev_mem_setOf_fst_mem d' S')
    (e.toSerreGraphIso_equivE_mem_iff h)).equivV

/-- The bijection of classes sends the class of a component `i` to the class of
`e.vertexEquiv i`. -/
@[simp]
theorem contractClassEquiv_contractClass (e : Iso I n d d')
    (h : ∀ f, e.edgeEquiv f ∈ S' ↔ f ∈ S) (i : ι) :
    e.contractClassEquiv h (d.contractClass S i) = d'.contractClass S' (e.vertexEquiv i) := by
  rw [contractClassEquiv, FlagPairData.contractClass_def, FlagPairData.contractClass_def,
    SerreGraph.Iso.collapse_equivV_collapseVertex, toSerreGraphIso_equivV]

/-- The inverse of the bijection of classes sends the class of a component `j` of `d'` to the
class of `e.vertexEquiv.symm j`. -/
@[simp]
theorem contractClassEquiv_symm_contractClass (e : Iso I n d d')
    (h : ∀ f, e.edgeEquiv f ∈ S' ↔ f ∈ S) (j : ι') :
    (e.contractClassEquiv h).symm (d'.contractClass S' j) =
      d.contractClass S (e.vertexEquiv.symm j) := by
  rw [Equiv.symm_apply_eq, contractClassEquiv_contractClass, Equiv.apply_symm_apply]

/-- The inverse of the bijection of classes induced by `e` is the one induced by `e.symm`. -/
theorem contractClassEquiv_symm (e : Iso I n d d') (h : ∀ f, e.edgeEquiv f ∈ S' ↔ f ∈ S) :
    (e.contractClassEquiv h).symm =
      e.symm.contractClassEquiv fun f ↦ by
        rw [edgeEquiv_symm, ← h, Equiv.apply_symm_apply] := by
  ext c
  obtain ⟨j, rfl⟩ := d'.contractClass_surjective S' c
  rw [contractClassEquiv_symm_contractClass, contractClassEquiv_contractClass, vertexEquiv_symm]

end Iso

end TauCeti.NodalGluing

end
