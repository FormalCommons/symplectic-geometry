/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Basic

/-!
# The union of two disjoint closed sets as a sum

Mathlib's `Equiv.Set.union` identifies the union `s ∪ t` of two disjoint sets with the sum
`s ⊕ t`. When `s` and `t` are closed, each is clopen in `s ∪ t`, and the bijection is a
homeomorphism for the subspace topologies. The proof, an inverse built with `Sum.elim` from two
closed embeddings and so continuous and closed, follows that of Tau Ceti's
`TauCeti.scalarRegularBandBoundaryHomeomorph`, which identifies the boundary of a band between two
regular levels with the sum of the levels.

## Main definitions

* `Homeomorph.Set.union`: for disjoint closed sets `s` and `t`, the homeomorphism
  `↥(s ∪ t) ≃ₜ s ⊕ t` whose underlying bijection is `Equiv.Set.union`.
* `Homeomorph.Set.preimagePair`: for a continuous map `f : X → Y` to a `T1Space` and two distinct
  points `a` and `b` of `Y`, the homeomorphism of the preimage `f ⁻¹' {a, b}` with the sum of the
  two fibres `f ⁻¹' {a}` and `f ⁻¹' {b}`, which are closed since points of `Y` are.
-/

public section

open Set Topology

namespace Homeomorph.Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section Union

variable {s t : Set X} [DecidablePred (· ∈ s)]

/-- **The union of two disjoint closed sets is homeomorphic to their sum**: the bijection
`Equiv.Set.union` of `↥(s ∪ t)` with `s ⊕ t` is a homeomorphism, since its inverse is continuous
and closed, the inclusions of `s` and `t` in `s ∪ t` being closed embeddings. -/
def union (hs : IsClosed s) (ht : IsClosed t) (H : Disjoint s t) : ↥(s ∪ t) ≃ₜ s ⊕ t :=
  have h : ⇑(Equiv.Set.union H).symm =
      Sum.elim (inclusion subset_union_left) (inclusion subset_union_right) := by
    funext x
    rcases x with x | x <;> rfl
  ((Equiv.Set.union H).symm.toHomeomorphOfContinuousClosed
    (h ▸ (continuous_inclusion _).sumElim (continuous_inclusion _))
    (h ▸ (IsClosedEmbedding.inclusion _ (hs.preimage continuous_subtypeVal)).isClosedMap.sumElim
      (IsClosedEmbedding.inclusion _ (ht.preimage continuous_subtypeVal)).isClosedMap)).symm

variable (hs : IsClosed s) (ht : IsClosed t) (H : Disjoint s t)

@[simp]
theorem union_toEquiv : (union hs ht H).toEquiv = Equiv.Set.union H :=
  (rfl)

/-- A point of `s` goes to the first summand. -/
theorem union_apply_left {x : ↥(s ∪ t)} (hx : (x : X) ∈ s) : union hs ht H x = .inl ⟨x, hx⟩ :=
  Equiv.Set.union_apply_left H hx

/-- A point of `t` goes to the second summand. -/
theorem union_apply_right {x : ↥(s ∪ t)} (hx : (x : X) ∈ t) : union hs ht H x = .inr ⟨x, hx⟩ :=
  Equiv.Set.union_apply_right H hx

@[simp]
theorem coe_union_symm_inl (x : s) : ((union hs ht H).symm (.inl x) : X) = x :=
  (rfl)

@[simp]
theorem coe_union_symm_inr (x : t) : ((union hs ht H).symm (.inr x) : X) = x :=
  (rfl)

end Union

section PreimagePair

variable [T1Space Y] {f : X → Y} (hf : Continuous f) {a b : Y} (hab : a ≠ b)

open Classical in
/-- **The preimage of two distinct points is the sum of the two fibres**, for a continuous map to
a `T1Space`: the fibres `f ⁻¹' {a}` and `f ⁻¹' {b}` are disjoint and closed, and their union is
`f ⁻¹' {a, b}` (`Homeomorph.Set.union`). -/
noncomputable def preimagePair : ↥(f ⁻¹' {a, b}) ≃ₜ ↥(f ⁻¹' {a}) ⊕ ↥(f ⁻¹' {b}) :=
  (Homeomorph.setCongr (by rw [insert_eq, preimage_union])).trans
    (union (isClosed_singleton.preimage hf) (isClosed_singleton.preimage hf)
      ((disjoint_singleton.2 hab).preimage f))

open Classical in
/-- A point over `a` goes to the first summand. -/
theorem preimagePair_apply_of_eq_left {x : ↥(f ⁻¹' {a, b})} (hx : f x = a) :
    preimagePair hf hab x = .inl ⟨x, hx⟩ := by
  rw [preimagePair, Homeomorph.trans_apply]
  exact union_apply_left (isClosed_singleton.preimage hf) (isClosed_singleton.preimage hf)
    ((disjoint_singleton.2 hab).preimage f) (x := ⟨x, Or.inl hx⟩) hx

open Classical in
/-- A point over `b` goes to the second summand. -/
theorem preimagePair_apply_of_eq_right {x : ↥(f ⁻¹' {a, b})} (hx : f x = b) :
    preimagePair hf hab x = .inr ⟨x, hx⟩ := by
  rw [preimagePair, Homeomorph.trans_apply]
  exact union_apply_right (isClosed_singleton.preimage hf) (isClosed_singleton.preimage hf)
    ((disjoint_singleton.2 hab).preimage f) (x := ⟨x, Or.inr hx⟩) hx

@[simp]
theorem coe_preimagePair_symm_inl (x : ↥(f ⁻¹' {a})) :
    ((preimagePair hf hab).symm (.inl x) : X) = x :=
  (rfl)

@[simp]
theorem coe_preimagePair_symm_inr (x : ↥(f ⁻¹' {b})) :
    ((preimagePair hf hab).symm (.inr x) : X) = x :=
  (rfl)

end PreimagePair

end Homeomorph.Set

end
