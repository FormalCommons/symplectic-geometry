/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousOn
public import SymplecticGeometry.Data.Subtype
import Mathlib.Data.Set.Subset

/-!
# Maps into a subtype with a default value, lifts into a neighbourhood, and traces of open sets

`Subtype.mkD a d`, from `SymplecticGeometry.Data.Subtype`, is the point `⟨a, h⟩` of the subtype
`{x // p x}` when `h : p a`, and the default point `d` otherwise. It turns a map `f : X → Y` whose
values lie in the subtype near a point `x` into the map `fun y ↦ Subtype.mkD (f y) d` into the
subtype, which is continuous at `x` when `f` is (`ContinuousAt.subtype_mkD`). Within a set `s`,
it is continuous at `x` when `f` is and the values of `f` lie in the subtype at `x` and near `x`
in `s` (`ContinuousWithinAt.subtype_mkD`).

Let `f : X → Y` be continuous at `x` and `s` a neighbourhood of `f x`. Then `f` maps a
neighbourhood of `x` into `s`, so near `x` it factors through the inclusion of `s`: the map
`g : X → s` equal to `f y` where `f y ∈ s`, and to `f x` elsewhere, sends `x` to `f x` and
agrees with `f`, read in `Y`, near `x` (`ContinuousAt.exists_subtypeVal_comp_eventuallyEq`).

This is the topological step of the lifts of a `C^n` map, of a local diffeomorphism and of a map
with a derivative into an open subset of a manifold, which add the regularity of the lift at `x`.

Finally, for an open set `U` and sets `T ⊆ Z`, the trace of `U ∩ Z` on `T` is the trace of `U`,
hence open in `T` (`IsOpen.preimage_val_inter_of_subset`).

## Main results

* `ContinuousAt.subtype_mkD`: `fun y ↦ Subtype.mkD (f y) d` is continuous at `x` when `f` is
  continuous at `x` and `f y` lies in the subtype for `y` near `x`.
* `ContinuousWithinAt.subtype_mkD`: the same within a set.
* `ContinuousAt.exists_subtypeVal_comp_eventuallyEq`: a map continuous at `x` lifts, near `x`,
  to a map into a given neighbourhood of `f x`, sending `x` to `f x`.
* `IsOpen.preimage_val_inter_of_subset`: for `U` open and `T ⊆ Z`, the trace of `U ∩ Z` on `T`
  is open in `T`.
-/

public section

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Let `f : X → Y` be continuous at `x` within `s`, with `f x` in the subtype `{z // p z}` and
`f y` in it for `y` near `x` in `s`. Then `fun y ↦ Subtype.mkD (f y) d` is continuous at `x`
within `s`, for every default point `d`. -/
theorem ContinuousWithinAt.subtype_mkD {p : Y → Prop} {f : X → Y} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) (hp : ∀ᶠ y in 𝓝[s] x, p (f y)) (hx : p (f x))
    (d : Subtype p) : ContinuousWithinAt (fun y ↦ Subtype.mkD (f y) d) s x := by
  refine IsEmbedding.subtypeVal.isInducing.continuousWithinAt_iff.2
    (hf.congr_of_eventuallyEq ?_ (Subtype.coe_mkD_of_pos hx d))
  filter_upwards [hp] with y hy
  exact Subtype.coe_mkD_of_pos hy d

/-- Let `f : X → Y` be continuous at `x`, with `f y` in the subtype `{z // p z}` for `y` near
`x`. Then `fun y ↦ Subtype.mkD (f y) d` is continuous at `x`, for every default point `d`. -/
theorem ContinuousAt.subtype_mkD {p : Y → Prop} {f : X → Y} {x : X} (hf : ContinuousAt f x)
    (hp : ∀ᶠ y in 𝓝 x, p (f y)) (d : Subtype p) :
    ContinuousAt (fun y ↦ Subtype.mkD (f y) d) x :=
  (continuousWithinAt_univ _ _).1 <| ((continuousWithinAt_univ _ _).2 hf).subtype_mkD
    (by rwa [nhdsWithin_univ]) hp.self_of_nhds d

/-- Let `f : X → Y` be continuous at `x` and `s` a neighbourhood of `f x`. Then `f` lifts to `s`
near `x`: there is a map `g : X → s` with `g x = f x` whose composite with the inclusion of `s`
agrees with `f` on a neighbourhood of `x`. -/
theorem ContinuousAt.exists_subtypeVal_comp_eventuallyEq {f : X → Y} {x : X}
    (hf : ContinuousAt f x) {s : Set Y} (hs : s ∈ 𝓝 (f x)) :
    ∃ g : X → s, g x = ⟨f x, mem_of_mem_nhds hs⟩ ∧ Subtype.val ∘ g =ᶠ[𝓝 x] f := by
  -- Take `f y` where it lies in `s`, and `f x` elsewhere.
  refine ⟨fun y ↦ Subtype.mkD (f y) ⟨f x, mem_of_mem_nhds hs⟩,
    Subtype.mkD_of_pos (mem_of_mem_nhds hs) _, ?_⟩
  filter_upwards [hf.preimage_mem_nhds hs] with y hy
  exact Subtype.coe_mkD_of_pos (Set.mem_preimage.1 hy) _

/-- For a set `T ⊆ Z` and an open set `U` of a topological space, the trace of `U ∩ Z` on `T` is
open in `T`: it is the trace of `U`. -/
theorem IsOpen.preimage_val_inter_of_subset {U Z T : Set X} (hU : IsOpen U) (hT : T ⊆ Z) :
    IsOpen ((↑) ⁻¹' (U ∩ Z) : Set ↥T) := by
  rw [Set.preimage_inter, Set.preimage_val_eq_univ_of_subset hT, Set.inter_univ]
  exact hU.preimage_val

end
