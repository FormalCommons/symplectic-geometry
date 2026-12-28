/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Constructions

/-!
# Maps into a subtype with a default value, and lifts into a neighbourhood

`Subtype.mkD a d` is the point `⟨a, h⟩` of the subtype `{x // p x}` when `h : p a`, and the
default point `d` otherwise; its name and lemmas follow Mathlib's `ContinuousMap.mkD`. It turns a
map `f : X → Y` whose values lie in the subtype near a point `x` into the map
`fun y ↦ Subtype.mkD (f y) d` into the subtype, which is continuous at `x` when `f` is
(`ContinuousAt.subtype_mkD`).

Let `f : X → Y` be continuous at `x` and `s` a neighbourhood of `f x`. Then `f` maps a
neighbourhood of `x` into `s`, so near `x` it factors through the inclusion of `s`: the map
`g : X → s` equal to `f y` where `f y ∈ s`, and to `f x` elsewhere, sends `x` to `f x` and
agrees with `f`, read in `Y`, near `x` (`ContinuousAt.exists_subtypeVal_comp_eventuallyEq`).

This is the topological step of the lifts of a `C^n` map, of a local diffeomorphism and of a map
with a derivative into an open subset of a manifold, which add the regularity of the lift at `x`.

## Main definitions

* `Subtype.mkD`: the point of a subtype given by a point of the ambient type where it lies in the
  subtype, and a default point elsewhere.

## Main results

* `ContinuousAt.subtype_mkD`: `fun y ↦ Subtype.mkD (f y) d` is continuous at `x` when `f` is
  continuous at `x` and `f y` lies in the subtype for `y` near `x`.
* `ContinuousAt.exists_subtypeVal_comp_eventuallyEq`: a map continuous at `x` lifts, near `x`,
  to a map into a given neighbourhood of `f x`, sending `x` to `f x`.
-/

public section

open Filter Topology

namespace Subtype

variable {α : Type*} {p : α → Prop}

open Classical in
/-- The point `⟨a, h⟩` of the subtype `{x // p x}` when `h : p a`, and the default point `d`
otherwise. -/
noncomputable def mkD (a : α) (d : Subtype p) : Subtype p :=
  if h : p a then ⟨a, h⟩ else d

open Classical in
/-- The definition of `Subtype.mkD`. -/
theorem mkD_def (a : α) (d : Subtype p) : mkD a d = if h : p a then ⟨a, h⟩ else d :=
  (rfl)

/-- Where `p a` holds, `Subtype.mkD a d` is the point `⟨a, h⟩`. -/
theorem mkD_of_pos {a : α} (h : p a) (d : Subtype p) : mkD a d = ⟨a, h⟩ := by
  simp [mkD_def, h]

/-- Where `p a` fails, `Subtype.mkD a d` is the default point `d`. -/
theorem mkD_of_neg {a : α} (h : ¬p a) (d : Subtype p) : mkD a d = d := by
  simp [mkD_def, h]

/-- Where `p a` holds, `Subtype.mkD a d`, read in the ambient type, is `a`. -/
theorem coe_mkD_of_pos {a : α} (h : p a) (d : Subtype p) : (mkD a d : α) = a := by
  rw [mkD_of_pos h]

/-- `Subtype.mkD` sends a point of the subtype, read in the ambient type, back to itself. -/
@[simp]
theorem mkD_eq_self (x d : Subtype p) : mkD (x : α) d = x :=
  mkD_of_pos x.property d

end Subtype

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Let `f : X → Y` be continuous at `x`, with `f y` in the subtype `{z // p z}` for `y` near
`x`. Then `fun y ↦ Subtype.mkD (f y) d` is continuous at `x`, for every default point `d`. -/
theorem ContinuousAt.subtype_mkD {p : Y → Prop} {f : X → Y} {x : X} (hf : ContinuousAt f x)
    (hp : ∀ᶠ y in 𝓝 x, p (f y)) (d : Subtype p) :
    ContinuousAt (fun y ↦ Subtype.mkD (f y) d) x := by
  refine IsEmbedding.subtypeVal.isInducing.continuousAt_iff.2 (hf.congr ?_)
  filter_upwards [hp] with y hy
  exact (Subtype.coe_mkD_of_pos hy d).symm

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

end
