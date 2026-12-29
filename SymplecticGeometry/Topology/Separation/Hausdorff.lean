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

In a Hausdorff space, distinct points have disjoint neighbourhoods. So two functions that tend
to distinct limits along a filter eventually take distinct values, and a family of points that is
injective on a finite set of indices stays injective there under small perturbations.
The latter is Tau Ceti's `TauCeti.isOpen_setOf_injective`, pulled back along the restriction to
the set of indices.

## Main results

* `Filter.Tendsto.eventually_ne_of_ne`: if `f` tends to `x` and `g` tends to `x'` along `l`, with
  `x ≠ x'`, then eventually along `l`, `f a ≠ g a`. Mathlib's `Filter.Tendsto.eventually_ne` is
  the case where `g` is constant.
* `Set.InjOn.eventually_injOn`: a family `x : ι → X` that is injective on a finite set `s` has a
  neighbourhood in `ι → X` of families that are injective on `s`.
-/

public section

open Filter Set Topology

/-- **Functions with distinct limits eventually differ.** In a Hausdorff space `X`, if `f` tends to
`x` and `g` tends to `x'` along a filter `l`, and `x ≠ x'`, then `f a ≠ g a` eventually along
`l`. -/
theorem Filter.Tendsto.eventually_ne_of_ne {α X : Type*} [TopologicalSpace X] [T2Space X]
    {l : Filter α} {f g : α → X} {x x' : X} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 x'))
    (h : x ≠ x') : ∀ᶠ a in l, f a ≠ g a :=
  (hf.prodMk_nhds hg).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)

/-- **Injectivity on a finite set is an open condition.** In a Hausdorff space `X`, a family
`x : ι → X` that is injective on a finite set `s` of indices has a neighbourhood in `ι → X` of
families that are all injective on `s`. -/
theorem Set.InjOn.eventually_injOn {ι X : Type*} [TopologicalSpace X] [T2Space X] {s : Set ι}
    (hs : s.Finite) {x : ι → X} (hx : InjOn x s) : ∀ᶠ y in 𝓝 x, InjOn y s := by
  have := hs.to_subtype
  exact (((Pi.continuous_domRestrict s).tendsto x).eventually
    (TauCeti.isOpen_setOf_injective.mem_nhds hx.injective)).mono fun _ h ↦ injOn_iff_injective.2 h

end
