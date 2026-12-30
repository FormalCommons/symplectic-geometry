/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Basic
import Mathlib.Data.Set.Card
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Restrict
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ComponentCount

/-!
# Special points that survive a contraction of nodes

Let `m` be a marking of flag-pair data `d` whose Serre graph is a tree, and `S` a set of nodes.
When every component carries at least three special points, every class of components joined by
nodes of `S` keeps at least three special points that are marks or flag points of nodes outside
`S` (`TauCeti.NodalGluing.Marking.two_lt_encard_contractClass`). No property of the components
themselves enters: this is a count on the tree.

The count has two steps. The components of a finite set `T` carry at least `3 * #T` special
points when each carries at least three
(`TauCeti.NodalGluing.Marking.three_mul_card_le_encard_setOf_specialPoint_fst_mem`), since the
special points of a component are counted by the indices of special points lying on it
(`TauCeti.NodalGluing.Marking.encard_specialPoints`). When no node of `S` has exactly one end in
`T`, the flag points of the nodes of `S` on `T` number at most twice the nodes with both ends in
`T` (`TauCeti.NodalGluing.FlagPairData.encard_setOf_flagPoint_fst_mem_le`).

A class is a convex set of `k` components
(`TauCeti.NodalGluing.FlagPairData.isConvex_setOf_contractClass_eq`), so the components and the
nodes between them form a subtree (`TauCeti.NodalGluing.isTree_serreGraph_restrict`), with
`k - 1` nodes (`TauCeti.NodalGluing.natCard_add_one_of_isTree`). The `k` components carry at
least `3k` special points, of which the flag points of nodes of `S` take at most `2(k - 1)`,
which leaves at least `k + 2`.

## Main results

* `TauCeti.NodalGluing.Marking.two_lt_encard_contractClass`: on a tree whose components carry at
  least three special points each, each class keeps at least three special points that are not
  flag points of nodes of `S`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix D][McDuffSalamon2012]
-/

public section

open Set

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {L : Type*}

namespace Marking

/-- The special points of the component `i` are as many as the indices, branches and labels,
whose special point lies on `i`. -/
theorem encard_specialPoints (m : Marking d L) (i : ι) :
    (m.specialPoints i).encard = {p | (m.specialPoint p).1 = i}.encard := by
  rw [← sigma_mk_injective.encard_image, ← m.specialPoint_injective.encard_image]
  congr 1
  ext z
  simp only [mem_image, specialPoints_eq_preimage_range, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨p, hp⟩, rfl⟩
    exact ⟨p, by rw [hp], hp⟩
  · rintro ⟨p, h, rfl⟩
    rcases hsp : m.specialPoint p with ⟨j, x⟩
    rw [hsp] at h
    subst h
    exact ⟨x, ⟨p, hsp⟩, rfl⟩

open Finset in
/-- **Each component carries three special points, so a set of `k` carries `3k`.** If each
component of a finite set `T` carries at least three special points, then the indices, branches
and labels, whose special point lies on a component of `T` number at least `3 * #T`. -/
theorem three_mul_card_le_encard_setOf_specialPoint_fst_mem (m : Marking d L) (T : Finset ι)
    (h : ∀ i ∈ T, 2 < (m.specialPoints i).encard) :
    3 * (#T : ℕ∞) ≤ {p | (m.specialPoint p).1 ∈ T}.encard := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    have hset : {p | (m.specialPoint p).1 ∈ insert i T} =
        {p | (m.specialPoint p).1 = i} ∪ {p | (m.specialPoint p).1 ∈ T} := by
      ext
      simp
    have hdisj : Disjoint {p | (m.specialPoint p).1 = i} {p | (m.specialPoint p).1 ∈ T} :=
      Set.disjoint_left.2 fun p hp hpT ↦ hi (hp ▸ hpT)
    have h3 : 3 ≤ {p | (m.specialPoint p).1 = i}.encard := by
      rw [← encard_specialPoints]
      exact Order.add_one_le_of_lt (h i (mem_insert_self i T))
    rw [hset, encard_union_eq hdisj, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, add_comm]
    exact add_le_add h3 (ih fun j hj ↦ h j (mem_insert_of_mem hj))

end Marking

namespace FlagPairData

/-- **The flag points of nodes inside a set of components.** Let `T` be a set of components such
that no node of `S` has exactly one end in `T`. Then the flag points of the nodes of `S` that lie
on components of `T` number at most twice the nodes with both ends in `T`. -/
theorem encard_setOf_flagPoint_fst_mem_le (d : FlagPairData ι Flag X) {S : Set Flag}
    {T : Set ι} (hS : ∀ f ∈ S, d.fst f ∈ T ↔ d.snd f ∈ T) :
    {e : Flag × Bool | e.1 ∈ S ∧ (flagPoint d e).1 ∈ T}.encard ≤
      2 * {f | d.fst f ∈ T ∧ d.snd f ∈ T}.encard := by
  have hsub : {e : Flag × Bool | e.1 ∈ S ∧ (flagPoint d e).1 ∈ T} ⊆
      {f | d.fst f ∈ T ∧ d.snd f ∈ T} ×ˢ univ := by
    rintro ⟨f, b⟩ ⟨hf, hT⟩
    cases b
    · rw [fst_flagPoint_false] at hT
      exact ⟨⟨hT, (hS f hf).1 hT⟩, trivial⟩
    · rw [fst_flagPoint_true] at hT
      exact ⟨⟨(hS f hf).2 hT, hT⟩, trivial⟩
  refine (encard_le_encard hsub).trans ?_
  rw [encard_prod, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
    Nat.cast_ofNat, mul_comm]

end FlagPairData

namespace Marking

variable {S : Set Flag}

/-- **Each class keeps three special points.** Let `m` be a marking of flag-pair data `d` whose
Serre graph is a tree, with finitely many components and labels, and `S` a set of nodes. If
every component of a class `c` of components joined by nodes of `S` carries at least three special
points, then the marks and the flag points of nodes outside `S` on the components of `c` number
at least three. -/
theorem two_lt_encard_contractClass [Finite ι] [Finite L] (m : Marking d L)
    (hT : (serreGraph d).IsTree) {c : d.ContractClass S}
    (hstab : ∀ i, d.contractClass S i = c → 2 < (m.specialPoints i).encard) :
    2 < {p : Flag × Bool ⊕ L | d.contractClass S (m.specialPoint p).1 = c ∧
      ∀ e, p = .inl e → e.1 ∉ S}.encard := by
  classical
  have : Finite (Flag × Bool) := hT.isAcyclic.finite_E
  have : Finite Flag := .of_injective (fun f ↦ (f, false)) fun _ _ h ↦ congrArg Prod.fst h
  set T : Set ι := {u | d.contractClass S u = c}
  have : Fintype T := Fintype.ofFinite T
  -- The nodes with both ends in `T` form a tree on `T`, so they number one fewer than `T`.
  have hnodes : Nat.card {f // d.fst f ∈ T ∧ d.snd f ∈ T} + 1 = Nat.card T :=
    natCard_add_one_of_isTree (isTree_serreGraph_restrict hT
      (FlagPairData.isConvex_setOf_contractClass_eq hT.isAcyclic c)
      ⟨_, d.contractClass_contractBase S c⟩)
  have hA := m.three_mul_card_le_encard_setOf_specialPoint_fst_mem T.toFinset
    fun i hi ↦ hstab i (by simpa [T] using hi)
  have hB := d.encard_setOf_flagPoint_fst_mem_le (S := S) (T := T) fun f hf ↦ by
    simp [T, FlagPairData.contractClass_fst_eq_snd hf]
  -- The special points on `T` are the surviving ones and the flag points of nodes of `S`.
  have hsplit : {p | (m.specialPoint p).1 ∈ T.toFinset} ⊆
      {p : Flag × Bool ⊕ L | d.contractClass S (m.specialPoint p).1 = c ∧
        ∀ e, p = .inl e → e.1 ∉ S} ∪
      Sum.inl '' {e : Flag × Bool | e.1 ∈ S ∧ (flagPoint d e).1 ∈ T} := by
    intro p hp
    simp only [Set.mem_toFinset, mem_ofPred_eq] at hp
    by_cases h : ∀ e, p = .inl e → e.1 ∉ S
    · exact Or.inl ⟨hp, h⟩
    · push Not at h
      obtain ⟨e, rfl, he⟩ := h
      exact Or.inr ⟨e, ⟨he, by rwa [specialPoint_inl] at hp⟩, rfl⟩
  have hle := (encard_le_encard hsplit).trans (encard_union_le _ _)
  rw [Sum.inl_injective.encard_image] at hle
  set G := {p : Flag × Bool ⊕ L | d.contractClass S (m.specialPoint p).1 = c ∧
    ∀ e, p = .inl e → e.1 ∉ S}
  obtain ⟨g, hg⟩ : ∃ g : ℕ, G.encard = g := ⟨_, (toFinite G).cast_ncard_eq.symm⟩
  have hN : {f | d.fst f ∈ T ∧ d.snd f ∈ T}.encard =
      Nat.card {f // d.fst f ∈ T ∧ d.snd f ∈ T} := by
    rw [← (toFinite _).cast_ncard_eq, ← Nat.card_coe_set_eq]
    simp only [coe_ofPred]
  rw [Nat.card_eq_card_toFinset] at hnodes
  rw [hg]
  rw [hg] at hle
  rw [hN] at hB
  have h := hA.trans (hle.trans (add_le_add_right hB _))
  norm_cast at h
  exact_mod_cast (by omega : 2 < g)

end Marking

end TauCeti.NodalGluing

end
