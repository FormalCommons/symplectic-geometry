/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Families of points that stay apart

In a Hausdorff space, distinct points have disjoint neighbourhoods, so a family of points that is
injective on a finite set of indices stays injective there under small perturbations.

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
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ∀ j ∈ s, y i = y j → i = j := by
    refine (eventually_all_finite hs).2 fun i hi ↦ (eventually_all_finite hs).2 fun j hj ↦ ?_
    by_cases hij : i = j
    · exact .of_forall fun _ _ ↦ hij
    · filter_upwards [(isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds
        (hx.ne hi hj hij)] with y hy hyij using absurd hyij hy
  filter_upwards [h] with y hy i hi j hj hij using hy i hi j hj hij

end
