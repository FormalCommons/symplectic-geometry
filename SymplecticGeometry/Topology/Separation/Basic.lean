/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Separation.Basic

/-!
# Values of continuous maps into T₁ spaces

In a T₁ space points are closed, so the set where a continuous map takes a given value is closed.
A continuous map that takes one value off a set therefore takes it on the closure of the
complement, and in particular on the frontier of the set. Finite sets are closed too, so a point
of an open set has a smaller open neighbourhood that meets a given finite set at most in that
point.

## Main results

* `Continuous.apply_eq_of_mem_frontier`: a continuous map into a T₁ space that is constant off a
  set `K` takes the same value on the frontier of `K`.
* `Set.Finite.exists_isOpen_subset_forall_mem_eq`: in a T₁ space, a point `x` of an open set `N`
  has an open neighbourhood inside `N` that meets a finite set `S` at most in `x`.
-/

public section

/-- A continuous map into a T₁ space that takes the value `a` off a set `K` takes it on the
frontier of `K` too. -/
theorem Continuous.apply_eq_of_mem_frontier {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T1Space β] {f : α → β} (hf : Continuous f) {K : Set α} {a : β}
    (h : ∀ x ∉ K, f x = a) {x : α} (hx : x ∈ frontier K) : f x = a :=
  closure_minimal (s := Kᶜ) (t := f ⁻¹' {a}) h (isClosed_singleton.preimage hf)
    (frontier_subset_closure (by rwa [frontier_compl] : x ∈ frontier Kᶜ))

open Set in
/-- In a T₁ space, a point `x` of an open set `N` has an open neighbourhood `U ⊆ N` whose only
possible point in a finite set `S` is `x`: take `U = N ∖ (S ∖ {x})`. -/
theorem Set.Finite.exists_isOpen_subset_forall_mem_eq {X : Type*} [TopologicalSpace X]
    [T1Space X] {S N : Set X} (hS : S.Finite) (hN : IsOpen N) {x : X} (hx : x ∈ N) :
    ∃ U, IsOpen U ∧ U ⊆ N ∧ x ∈ U ∧ ∀ w ∈ U, w ∈ S → w = x :=
  ⟨N ∩ (S \ {x})ᶜ, hN.inter (hS.sdiff (t := {x})).isClosed.isOpen_compl, inter_subset_left,
    ⟨hx, fun h ↦ h.2 rfl⟩, fun _ hw hwS ↦ by_contra fun h ↦ hw.2 ⟨hwS, h⟩⟩

end
