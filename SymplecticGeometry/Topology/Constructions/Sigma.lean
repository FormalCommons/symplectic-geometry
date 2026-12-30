/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Constructions

/-!
# Neighbourhoods in a disjoint union of copies of a space

A neighbourhood of `⟨v, a⟩` in the disjoint union `Σ _ : ι, X` of copies of a space `X` is the
image of a neighbourhood of `a` in the copy `v` (Mathlib's `Sigma.nhds_mk`). So a property that
holds near `a` in `X` holds, near `⟨v, a⟩`, for the second component of each point, and each
such point lies on the copy `v`.

## Main results

* `Filter.Eventually.sigma_nhds_mk`: if `p` holds near `a`, then each point `z` near `⟨v, a⟩`
  has `z.1 = v` and `p z.2`.
-/

public section

open Topology

/-- If `p` holds near `a` in `X`, then every point `z` near `⟨v, a⟩` in the disjoint union
`Σ _ : ι, X` lies on the copy `v`, and `p` holds at its second component. -/
theorem Filter.Eventually.sigma_nhds_mk {ι X : Type*} [TopologicalSpace X] {a : X}
    {p : X → Prop} (h : ∀ᶠ b in 𝓝 a, p b) (v : ι) :
    ∀ᶠ z in 𝓝 (⟨v, a⟩ : Σ _ : ι, X), z.1 = v ∧ p z.2 := by
  rw [Sigma.nhds_mk, Filter.eventually_map]
  exact h.mono fun _ hb ↦ ⟨rfl, hb⟩

end
