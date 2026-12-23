/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Topology.Constructions.Pi

/-!
# Families of points that stay apart

In a Hausdorff space, distinct points have disjoint neighbourhoods, so a family of points that is
injective on a finite set of indices stays injective there under small perturbations.
This is Tau Ceti's `TauCeti.isOpen_setOf_injective`, pulled back along the restriction to the
set of indices.

## Main results

* `Set.InjOn.eventually_injOn`: a family `x : ι → X` that is injective on a finite set `s` has a
  neighbourhood in `ι → X` of families that are injective on `s`.
-/

public section

open Filter Set Topology

/-- **Injectivity on a finite set is an open condition.** In a Hausdorff space `X`, a family
`x : ι → X` that is injective on a finite set `s` of indices has a neighbourhood in `ι → X` of
families that are all injective on `s`. -/
theorem Set.InjOn.eventually_injOn {ι X : Type*} [TopologicalSpace X] [T2Space X] {s : Set ι}
    (hs : s.Finite) {x : ι → X} (hx : InjOn x s) : ∀ᶠ y in 𝓝 x, InjOn y s := by
  have := hs.to_subtype
  exact (((Pi.continuous_domRestrict s).tendsto x).eventually
    (TauCeti.isOpen_setOf_injective.mem_nhds hx.injective)).mono fun _ h ↦ injOn_iff_injective.2 h

end
