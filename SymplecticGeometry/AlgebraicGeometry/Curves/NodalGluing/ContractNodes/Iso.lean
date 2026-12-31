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
# Isomorphisms of Serre graphs and the classes of contracted nodes

Let `φ : (serreGraph d).Iso (serreGraph d')` be an isomorphism of the Serre graphs of two nodal
curves, and let `S` and `S'` be sets of nodes of `d` and `d'` such that `φ` sends the branches
over `S` exactly onto the branches over `S'`. Then `φ` carries the classes of components of `d`
joined by nodes of `S` bijectively onto those of `d'` joined by nodes of `S'`, the class of a
component `i` going to the class of `φ.equivV i` (`TauCeti.SerreGraph.Iso.contractClassEquiv`).
The classes are the vertices of collapses of the Serre graphs, and the bijection is the map on
vertices of the isomorphism of collapses `TauCeti.SerreGraph.Iso.collapse` induced by `φ`.

An isomorphism `e` of nodal curves with connected components enters through its isomorphism of
Serre graphs `e.toSerreGraphIso`: if its node map matches `S` with `S'`, then so does its branch
map (`TauCeti.NodalGluing.Iso.fst_toSerreGraphIso_equivE_mem_iff`).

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

open scoped ContDiff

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
  ext c
  obtain ⟨j, rfl⟩ := d'.contractClass_surjective S' c
  rw [contractClassEquiv_symm_contractClass, contractClassEquiv_contractClass, symm_equivV]

/-- The identity isomorphism induces the identity bijection of classes. -/
@[simp]
theorem contractClassEquiv_refl
    (h : ∀ p, ((Iso.refl (serreGraph d)).equivE p).1 ∈ S ↔ p.1 ∈ S) :
    (Iso.refl (serreGraph d)).contractClassEquiv h = Equiv.refl _ := by
  ext c
  obtain ⟨i, rfl⟩ := d.contractClass_surjective S c
  rw [contractClassEquiv_contractClass, refl_equivV, Equiv.refl_apply, Equiv.refl_apply]

/-- The bijection of classes induced by a composite isomorphism is the composite of the induced
bijections. -/
theorem contractClassEquiv_trans {ι'' Flag'' : Type*} {X'' : ι'' → Type*}
    {d'' : FlagPairData ι'' Flag'' X''} {S'' : Set Flag''}
    (φ : (serreGraph d).Iso (serreGraph d')) (ψ : (serreGraph d').Iso (serreGraph d''))
    (h : ∀ p, (φ.equivE p).1 ∈ S' ↔ p.1 ∈ S) (h' : ∀ p, (ψ.equivE p).1 ∈ S'' ↔ p.1 ∈ S')
    (h'' : ∀ p, ((φ.trans ψ).equivE p).1 ∈ S'' ↔ p.1 ∈ S) :
    (φ.trans ψ).contractClassEquiv h'' =
      (φ.contractClassEquiv h).trans (ψ.contractClassEquiv h') := by
  ext c
  obtain ⟨i, rfl⟩ := d.contractClass_surjective S c
  rw [contractClassEquiv_contractClass, Equiv.trans_apply, contractClassEquiv_contractClass,
    contractClassEquiv_contractClass, trans_equivV, Equiv.trans_apply]

end TauCeti.SerreGraph.Iso

namespace TauCeti.NodalGluing.Iso

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)] [∀ i, ConnectedSpace (X i)]
  [∀ i, TopologicalSpace (X' i)] [∀ i, ChartedSpace H (X' i)] [∀ i, ConnectedSpace (X' i)]

/-- An isomorphism of nodal curves whose node map matches the nodes of `S` with those of `S'`
maps the branches over `S` exactly onto the branches over `S'`, so that its isomorphism of Serre
graphs induces a bijection of classes (`TauCeti.SerreGraph.Iso.contractClassEquiv`). -/
theorem fst_toSerreGraphIso_equivE_mem_iff (e : Iso I n d d')
    (h : ∀ f, e.edgeEquiv f ∈ S' ↔ f ∈ S) (p : (serreGraph d).E) :
    (e.toSerreGraphIso.equivE p).1 ∈ S' ↔ p.1 ∈ S := by
  rw [toSerreGraphIso_equivE, fst_branchEquiv]
  exact h p.1

end TauCeti.NodalGluing.Iso

end
