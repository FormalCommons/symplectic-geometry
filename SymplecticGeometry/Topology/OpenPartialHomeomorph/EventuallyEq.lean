/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Germs read through an open partial homeomorphism

If a map `g` agrees near a point `x` of the source of `e` with `h ∘ e`, then its reading
`g ∘ e.symm` agrees with `h` near `e x`
(`OpenPartialHomeomorph.comp_symm_eventuallyEq_of_eventuallyEq_comp`). This is a converse of Tau
Ceti's `OpenPartialHomeomorph.eventuallyEq_comp_symm_comp`.
-/

public section

open Filter
open scoped Topology

namespace OpenPartialHomeomorph

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `g` agrees with `h ∘ e` near a point `x` of the source of `e`, then `g ∘ e.symm` agrees
with `h` near `e x`. -/
theorem comp_symm_eventuallyEq_of_eventuallyEq_comp (e : OpenPartialHomeomorph X Y) {g : X → α}
    {h : Y → α} {x : X} (hx : x ∈ e.source) (hg : g =ᶠ[𝓝 x] h ∘ e) :
    g ∘ e.symm =ᶠ[𝓝 (e x)] h :=
  (hg.comp_tendsto (e.tendsto_symm hx)).trans
    ((e.eventually_right_inverse' hx).mono fun _ hy ↦ by simp [hy])

end OpenPartialHomeomorph

end
