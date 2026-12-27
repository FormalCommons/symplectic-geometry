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
complement, and in particular on the frontier of the set.

## Main results

* `Continuous.apply_eq_of_mem_frontier`: a continuous map into a T₁ space that is constant off a
  set `K` takes the same value on the frontier of `K`.
-/

public section

/-- A continuous map into a T₁ space that takes the value `a` off a set `K` takes it on the
frontier of `K` too. -/
theorem Continuous.apply_eq_of_mem_frontier {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T1Space β] {f : α → β} (hf : Continuous f) {K : Set α} {a : β}
    (h : ∀ x ∉ K, f x = a) {x : α} (hx : x ∈ frontier K) : f x = a :=
  closure_minimal (s := Kᶜ) (t := f ⁻¹' {a}) h (isClosed_singleton.preimage hf)
    (frontier_subset_closure (by rwa [frontier_compl] : x ∈ frontier Kᶜ))

end
