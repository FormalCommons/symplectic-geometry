/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Basic
import SymplecticGeometry.Combinatorics.Graph.Serre.Collapse

/-!
# Isomorphisms of Serre graphs and the classes of contracted nodes

Let `φ : (serreGraph d).Iso (serreGraph d')` be an isomorphism of the Serre graphs of two nodal
curves, and let `S` and `S'` be sets of nodes of `d` and `d'` such that `φ` sends the branches
over `S` exactly onto the branches over `S'`. Then `φ` carries the classes of components of `d`
joined by nodes of `S` bijectively onto those of `d'` joined by nodes of `S'`, the class of a
component `i` going to the class of `φ.equivV i` (`TauCeti.SerreGraph.Iso.contractClassEquiv`).
The classes are the vertices of collapses of the Serre graphs, and the bijection is the map on
vertices of the isomorphism of collapses `TauCeti.SerreGraph.Iso.collapse` induced by `φ`.

When the contracted nodes are the nodes that are smoothed, the classes are the components of the
smoothed curve, as in McDuff–Salamon [McDuffSalamon2012, Appendix D]. The bijection here is the
combinatorial part of carrying such a smoothing along an isomorphism.

## Main definitions

* `TauCeti.SerreGraph.Iso.contractClassEquiv`: the bijection of classes of components induced by
  an isomorphism of Serre graphs that matches the branches over the contracted nodes.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {ι' Flag' : Type*} {X' : ι' → Type*}
  {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'} {S : Set Flag} {S' : Set Flag'}

namespace TauCeti.SerreGraph.Iso

/-- **The classes of contracted nodes carried along an isomorphism of Serre graphs.** An
isomorphism `φ` of the Serre graphs of `d` and `d'` that sends the branches over nodes of `S`
exactly onto the branches over nodes of `S'` induces a bijection from the classes of components
of `d` joined by nodes of `S` to the classes of components of `d'` joined by nodes of `S'`. -/
def contractClassEquiv (φ : (serreGraph d).Iso (serreGraph d'))
    (h : ∀ p, (φ.equivE p).1 ∈ S' ↔ p.1 ∈ S) : d.ContractClass S ≃ d'.ContractClass S' :=
  (φ.collapse (rev_mem_setOf_fst_mem d S) (rev_mem_setOf_fst_mem d' S') h).equivV

/-- The bijection of classes sends the class of a component `i` to the class of `φ.equivV i`. -/
@[simp]
theorem contractClassEquiv_contractClass (φ : (serreGraph d).Iso (serreGraph d'))
    (h : ∀ p, (φ.equivE p).1 ∈ S' ↔ p.1 ∈ S) (i : ι) :
    φ.contractClassEquiv h (d.contractClass S i) = d'.contractClass S' (φ.equivV i) := by
  rw [contractClassEquiv, FlagPairData.contractClass_def, FlagPairData.contractClass_def,
    collapse_equivV_collapseVertex]

/-- The inverse of the bijection of classes sends the class of a component `j` of `d'` to the
class of `φ.equivV.symm j`. -/
@[simp]
theorem contractClassEquiv_symm_contractClass (φ : (serreGraph d).Iso (serreGraph d'))
    (h : ∀ p, (φ.equivE p).1 ∈ S' ↔ p.1 ∈ S) (j : ι') :
    (φ.contractClassEquiv h).symm (d'.contractClass S' j) =
      d.contractClass S (φ.equivV.symm j) := by
  rw [contractClassEquiv, FlagPairData.contractClass_def, FlagPairData.contractClass_def,
    collapse_equivV_symm_collapseVertex]

/-- The inverse of the bijection of classes induced by `φ` is the one induced by `φ.symm`. -/
theorem contractClassEquiv_symm (φ : (serreGraph d).Iso (serreGraph d'))
    (h : ∀ p, (φ.equivE p).1 ∈ S' ↔ p.1 ∈ S) :
    (φ.contractClassEquiv h).symm =
      φ.symm.contractClassEquiv fun p ↦ by rw [← h, symm_equivE, Equiv.apply_symm_apply] := by
  rw [contractClassEquiv, contractClassEquiv, ← symm_equivV, collapse_symm]

/-- For equal sets of nodes `S = T` of `d`, the identity isomorphism of the Serre graph of `d`
sends the branches over nodes of `S` exactly onto the branches over nodes of `T`: this is the
hypothesis of `TauCeti.SerreGraph.Iso.contractClassEquiv` for the identity. -/
theorem fst_refl_equivE_mem_iff {T : Set Flag} (hS : S = T) (p : (serreGraph d).E) :
    ((Iso.refl (serreGraph d)).equivE p).1 ∈ T ↔ p.1 ∈ S := by
  rw [refl_equivE, Equiv.refl_apply, hS]

/-- The identity isomorphism induces the identity bijection of classes. -/
@[simp]
theorem contractClassEquiv_refl
    (h : ∀ p, ((Iso.refl (serreGraph d)).equivE p).1 ∈ S ↔ p.1 ∈ S) :
    (Iso.refl (serreGraph d)).contractClassEquiv h = Equiv.refl _ := by
  rw [contractClassEquiv, collapse_refl, refl_equivV]

/-- The bijection of classes induced by a composite isomorphism is the composite of the induced
bijections. -/
theorem contractClassEquiv_trans {ι'' Flag'' : Type*} {X'' : ι'' → Type*}
    {d'' : FlagPairData ι'' Flag'' X''} {S'' : Set Flag''}
    (φ : (serreGraph d).Iso (serreGraph d')) (ψ : (serreGraph d').Iso (serreGraph d''))
    (h : ∀ p, (φ.equivE p).1 ∈ S' ↔ p.1 ∈ S) (h' : ∀ p, (ψ.equivE p).1 ∈ S'' ↔ p.1 ∈ S')
    (h'' : ∀ p, ((φ.trans ψ).equivE p).1 ∈ S'' ↔ p.1 ∈ S) :
    (φ.trans ψ).contractClassEquiv h'' =
      (φ.contractClassEquiv h).trans (ψ.contractClassEquiv h') := by
  rw [contractClassEquiv, contractClassEquiv, contractClassEquiv,
    collapse_trans (rev_mem_setOf_fst_mem d S) (rev_mem_setOf_fst_mem d' S')
      (rev_mem_setOf_fst_mem d'' S'') φ ψ h h', trans_equivV]

end TauCeti.SerreGraph.Iso

end
