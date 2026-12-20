/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Indexed suprema of three variables in a conditionally complete lattice

If the values of a function `f` of three variables are bounded above, each value `f i j k` is at
most the nested supremum `⨆ i j k, f i j k` (`le_ciSup₃_of_bddAbove`). Mathlib states this for one
variable (`le_ciSup`) and two (`le_ciSup₂`).
-/

public section

open Set

variable {α ι κ μ : Type*} [ConditionallyCompleteLattice α]

/-- If the values of `f : ι → κ → μ → α` are bounded above, then each value `f i j k` is at most
the nested supremum `⨆ i j k, f i j k`. -/
theorem le_ciSup₃_of_bddAbove {f : ι → κ → μ → α}
    (hf : BddAbove (range fun p : ι × κ × μ ↦ f p.1 p.2.1 p.2.2)) (i : ι) (j : κ) (k : μ) :
    f i j k ≤ ⨆ (i) (j) (k), f i j k := by
  obtain ⟨C, hC⟩ := hf
  have : Nonempty κ := ⟨j⟩
  have : Nonempty μ := ⟨k⟩
  have h₁ (i : ι) (j : κ) : ⨆ k, f i j k ≤ C := ciSup_le fun k ↦ hC ⟨(i, j, k), rfl⟩
  have h₂ (i : ι) : ⨆ (j) (k), f i j k ≤ C := ciSup_le (h₁ i)
  calc f i j k ≤ ⨆ k, f i j k := le_ciSup ⟨C, by rintro _ ⟨k, rfl⟩; exact hC ⟨(i, j, k), rfl⟩⟩ k
    _ ≤ ⨆ (j) (k), f i j k := le_ciSup ⟨C, by rintro _ ⟨j, rfl⟩; exact h₁ i j⟩ j
    _ ≤ ⨆ (i) (j) (k), f i j k := le_ciSup ⟨C, by rintro _ ⟨i, rfl⟩; exact h₂ i⟩ i

end
