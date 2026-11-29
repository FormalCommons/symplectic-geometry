/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# The first point where a continuous function reaches a value

A function continuous on `[a, b]` with `f a < c < f b` takes the value `c` at a least point
`x ∈ (a, b)`, and stays below `c` on `[a, x)`: the infimum of the closed set
`{y ∈ [a, b] | c ≤ f y}`, at which `f = c` by the intermediate value theorem.

## Main results

* `ContinuousOn.exists_mem_Ioo_eq_forall_lt`: the first point where `f` reaches `c`.
-/

public section

open Set

/-- **The first point where a continuous function reaches a value.** If `a ≤ b` and `f` is
continuous on `[a, b]` with `f a < c < f b`, there is `x ∈ (a, b)` with `f x = c` and `f y < c`
for every `y ∈ [a, x)`. -/
theorem ContinuousOn.exists_mem_Ioo_eq_forall_lt {α β : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [LinearOrder β] [TopologicalSpace β]
    [OrderClosedTopology β] {f : α → β} {a b : α} {c : β} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < c) (hb : c < f b) :
    ∃ x ∈ Ioo a b, f x = c ∧ ∀ y ∈ Ico a x, f y < c := by
  set S := Icc a b ∩ f ⁻¹' Ici c
  have hSc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbS : b ∈ S := ⟨right_mem_Icc.2 hab, hb.le⟩
  have hSbdd : BddBelow S := ⟨a, fun y hy ↦ hy.1.1⟩
  have hxS : sInf S ∈ S := hSc.csInf_mem ⟨b, hbS⟩ hSbdd
  set x := sInf S
  have hlt : ∀ y ∈ Ico a x, f y < c := fun y hy ↦ lt_of_not_ge fun h ↦
    hy.2.not_ge (csInf_le hSbdd ⟨⟨hy.1, hy.2.le.trans hxS.1.2⟩, h⟩)
  have hax : a ≠ x := fun h ↦ ha.not_ge (h ▸ hxS.2)
  have hfx : f x = c := by
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hxS.1.1 (hf.mono (Icc_subset_Icc_right hxS.1.2))
      ⟨ha.le, hxS.2⟩
    have hyx : x ≤ y := csInf_le hSbdd ⟨⟨hy.1, hy.2.trans hxS.1.2⟩, hfy.ge⟩
    rwa [le_antisymm hy.2 hyx] at hfy
  exact ⟨x, ⟨lt_of_le_of_ne hxS.1.1 hax, lt_of_le_of_ne hxS.1.2 fun h ↦ hb.ne (h ▸ hfx).symm⟩,
    hfx, hlt⟩

end
