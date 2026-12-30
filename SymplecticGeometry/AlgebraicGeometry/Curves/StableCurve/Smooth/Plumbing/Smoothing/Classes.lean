/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Restrict
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ComponentCount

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

On a stable tree, every class keeps at least three special points that survive the smoothing,
the marks and the flag points of the nodes outside `S` on its components
(`TreeCurve.IsStable.two_lt_encard_contractClass`). A class is a convex set of `k` components
(`TauCeti.NodalGluing.FlagPairData.isConvex_setOf_contractClass_eq`), so the components and the
nodes between them form a subtree with `k - 1` nodes
(`TauCeti.NodalGluing.isTree_serreGraph_restrict`, `TauCeti.NodalGluing.natCard_add_one_of_isTree`).
The `k` components carry at least `3k` special points, of which the nodes of `S` take at most
`2(k - 1)`, which leaves at least `k + 2`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.two_lt_encard_contractClass`: on a stable
  tree, each class carries at least three special points that are not flag points of nodes of
  `S`.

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

variable {C S}

open Finset in
/-- **Each class of a stable tree keeps three special points.** On a stable tree of spheres, for
every set `S` of nodes, the special points of `C` on the components of a class of `S` that are
marks or flag points of nodes outside `S` number at least three. -/
theorem IsStable.two_lt_encard_contractClass [Fintype L] (hC : C.IsStable)
    (c : C.data.ContractClass S) :
    2 < {p : C.Flag × Bool ⊕ L | C.data.contractClass S (C.marking.specialPoint p).1 = c ∧
      ∀ e, p = .inl e → e.1 ∉ S}.encard := by
  classical
  set T : Set C.V := {u | C.data.contractClass S u = c}
  -- The nodes with both ends in `T` form a tree on `T`, so they number one fewer than `T`.
  have hnodes : Nat.card {f // C.data.fst f ∈ T ∧ C.data.snd f ∈ T} + 1 = Nat.card T :=
    natCard_add_one_of_isTree (isTree_serreGraph_restrict C.isTree
      (FlagPairData.isConvex_setOf_contractClass_eq C.isTree.isAcyclic c)
      ⟨_, C.data.contractClass_contractBase S c⟩)
  set A : Finset (C.Flag × Bool ⊕ L) :=
    {p | C.data.contractClass S (C.marking.specialPoint p).1 = c}
  -- Every component of `T` carries at least three special points.
  have hA : T.toFinset.card • 3 ≤ #A := by
    rw [card_eq_sum_card_fiberwise (f := fun p ↦ (C.marking.specialPoint p).1) (t := T.toFinset)
      (fun p hp ↦ by simpa [A, T] using hp)]
    refine card_nsmul_le_sum _ _ 3 fun u hu ↦ ?_
    rw [Set.mem_toFinset] at hu
    have hsub : C.marking.specialPoints u ⊆ (fun p ↦ (C.marking.specialPoint p).2) ''
        ↑({p ∈ A | (C.marking.specialPoint p).1 = u}) := by
      intro z hz
      rw [Marking.specialPoints_eq_preimage_range] at hz
      obtain ⟨p, hp⟩ := hz
      refine ⟨p, ?_, congrArg (fun x : Σ _ : C.V, OnePoint ℂ ↦ x.2) hp⟩
      simp only [A, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, hp, and_true]
      exact hu
    have h3 := ((C.isStable_iff_forall_two_lt_encard.1 hC u).trans_le
      ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _)))
    rw [Set.encard_coe_eq_coe_finsetCard] at h3
    exact_mod_cast Order.add_one_le_of_lt h3
  -- The flag points of the nodes of `S` on `T` number at most twice the nodes with both ends
  -- in `T`.
  have hB : #{p ∈ A | ¬∀ e, p = .inl e → e.1 ∉ S} ≤
      2 * Nat.card {f // C.data.fst f ∈ T ∧ C.data.snd f ∈ T} := by
    have hsub : {p ∈ A | ¬∀ e, p = .inl e → e.1 ∉ S} ⊆
        (({f | C.data.fst f ∈ T ∧ C.data.snd f ∈ T} : Finset C.Flag) ×ˢ univ).map
          Function.Embedding.inl := by
      intro p hp
      simp only [A, mem_filter, mem_univ, true_and, not_forall, not_not] at hp
      obtain ⟨hc, ⟨f, b⟩, rfl, hf⟩ := hp
      have hfst : C.data.contractClass S (C.data.fst f) = c := by
        cases b
        · rwa [Marking.specialPoint_inl, fst_flagPoint_false] at hc
        · rwa [Marking.specialPoint_inl, fst_flagPoint_true,
            ← FlagPairData.contractClass_fst_eq_snd hf] at hc
      simpa [T] using ⟨hfst, (FlagPairData.contractClass_fst_eq_snd hf).symm.trans hfst⟩
    refine (card_le_card hsub).trans ?_
    rw [card_map, card_product, card_univ, Fintype.card_bool, Nat.card_eq_fintype_card,
      Fintype.card_subtype, mul_comm]
  have hsplit := card_filter_add_card_filter_not (s := A) (fun p ↦ ∀ e, p = .inl e → e.1 ∉ S)
  have hT : Nat.card T = T.toFinset.card := Nat.card_eq_card_toFinset T
  have hset : {p : C.Flag × Bool ⊕ L | C.data.contractClass S (C.marking.specialPoint p).1 = c ∧
      ∀ e, p = .inl e → e.1 ∉ S} = ↑({p ∈ A | ∀ e, p = .inl e → e.1 ∉ S}) := by
    ext p
    simp [A]
  rw [smul_eq_mul] at hA
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  norm_cast
  omega

end TreeCurve

end SymplecticGeometry.StableCurve

end
