/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Degree
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Sums of degrees of vertices of Serre graphs

The darts of a Serre graph that issue from a finite set `S` of vertices number the sum of the
degrees of the vertices of `S`, Tau Ceti's `TauCeti.SerreGraph.degree`, as extended natural
numbers (`TauCeti.SerreGraph.encard_setOf_src_mem`): the darts issuing from `S` are the disjoint
union of the darts issuing from each of its vertices. For `S` the whole of a finite vertex set
this is the handshake count of all darts (`TauCeti.SerreGraph.card_E_eq_sum_degree`). When there
are finitely many darts, the degree is the natural number `Nat.card {e // Γ.src e = a}`
(`TauCeti.SerreGraph.degree_eq_natCard`), and the count holds in `ℕ`
(`TauCeti.SerreGraph.natCard_src_mem`).

## Main results

* `TauCeti.SerreGraph.encard_setOf_src_mem`: the darts issuing from a finite set of vertices
  number the sum of their degrees.
* `TauCeti.SerreGraph.card_E_eq_sum_degree`: in a graph with finitely many vertices, the darts
  number the sum of the degrees of all vertices.
* `TauCeti.SerreGraph.natCard_src_mem`: the same count as `encard_setOf_src_mem` in `ℕ`, for a
  graph with finitely many darts.

## References

* [R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer
  (2017)][Diestel2017], §1.2, for the sum of the degrees of the vertices of a simple graph.
-/

public section

namespace TauCeti.SerreGraph

variable {Γ : SerreGraph}

/-- The darts issuing from a finite set `S` of vertices number the sum of the degrees of the
vertices of `S`. -/
theorem encard_setOf_src_mem (S : Finset Γ.V) :
    {e | Γ.src e ∈ S}.encard = ∑ v ∈ S, Γ.degree v := by
  have h : {e | Γ.src e ∈ S} = ⋃ v ∈ (S : Set Γ.V), {e | Γ.src e = v} := by
    ext
    simp
  rw [h, S.finite_toSet.encard_biUnion
    fun a _ b _ hab ↦ Set.disjoint_left.2 fun _ (ha : _ = a) (hb : _ = b) ↦
      hab (ha.symm.trans hb),
    finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun v _ ↦ (degree_def Γ v).symm

/-- **Handshake count.** In a Serre graph with finitely many vertices, the darts number the sum of
the degrees of all vertices. -/
theorem card_E_eq_sum_degree [Fintype Γ.V] : ENat.card Γ.E = ∑ v, Γ.degree v := by
  simpa using encard_setOf_src_mem (Finset.univ : Finset Γ.V)

/-- In a Serre graph with finitely many darts, the degree of a vertex is the natural number of
darts issuing from it. -/
theorem degree_eq_natCard [Finite Γ.E] (a : Γ.V) :
    Γ.degree a = Nat.card {e // Γ.src e = a} := by
  rw [degree_def, ← ENat.card_coe_set_eq, ENat.card_eq_coe_natCard, Set.coe_ofPred]

/-- In a Serre graph with finitely many darts, the darts issuing from a finite set `S` of vertices
number the sum over `S` of the numbers of darts issuing from each vertex, which are the degrees
by `degree_eq_natCard`. -/
theorem natCard_src_mem [Finite Γ.E] (S : Finset Γ.V) :
    Nat.card {e // Γ.src e ∈ S} = ∑ v ∈ S, Nat.card {e // Γ.src e = v} := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [Nat.cast_sum, ← Finset.sum_congr rfl fun v _ ↦ degree_eq_natCard v,
    ← encard_setOf_src_mem, ← ENat.card_coe_set_eq, ENat.card_eq_coe_natCard,
    Set.coe_ofPred]

end TauCeti.SerreGraph
