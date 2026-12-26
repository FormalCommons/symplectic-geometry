/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.UpperLower.Closure
import Mathlib.Data.Fintype.Card
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Preorder.Finite

/-!
# Erasing an element from an upper or lower set

Mathlib's `UpperSet.erase s a` is the largest upper subset of `s` that does not contain `a`, and
`LowerSet.erase s a` is its dual. This file adds their membership lemmas
(`UpperSet.mem_erase`, `LowerSet.mem_erase`) and an induction principle for the lower sets of a
finite partial order (`LowerSet.induction_on_Iic_sup`): a property that holds for `⊥`, and that
passes from `D` to `LowerSet.Iic s ⊔ D` whenever `s ∉ D` and every `t < s` lies in `D`, holds for
every lower set.

The induction runs over the well-founded order of lower sets. A nonempty lower set `D` has a
maximal element `s`, and `D = LowerSet.Iic s ⊔ D.erase s` by Mathlib's `LowerSet.Iic_sup_erase`;
the same decomposition of a lower set at a maximal element is used in the proof of Mathlib's
`LowerSet.supIrred_iff_of_finite`.
-/

public section

namespace UpperSet

variable {α : Type*} [Preorder α] {s : UpperSet α} {a b : α}

/-- An element lies in `s.erase a` if and only if it lies in `s` and is not below `a`. -/
@[to_dual (attr := simp)
  /-- An element lies in `s.erase a` if and only if it lies in `s` and is not above `a`. -/]
theorem mem_erase : b ∈ s.erase a ↔ b ∈ s ∧ ¬b ≤ a := by
  rw [← SetLike.mem_coe, coe_erase]
  simp

end UpperSet

namespace LowerSet

variable {α : Type*} [PartialOrder α] [Finite α]

/-- **Induction over the lower sets of a finite partial order.** A property of lower sets that
holds for `⊥`, and that holds for `LowerSet.Iic s ⊔ D` whenever it holds for `D`, `s ∉ D`, and
every `t < s` lies in `D`, holds for every lower set. -/
@[elab_as_elim]
theorem induction_on_Iic_sup {motive : LowerSet α → Prop} (D : LowerSet α) (bot : motive ⊥)
    (step : ∀ (D : LowerSet α) (s : α), s ∉ D → (∀ t < s, t ∈ D) → motive D →
      motive (Iic s ⊔ D)) :
    motive D := by
  induction D using WellFoundedLT.induction with
  | _ D ih =>
  rcases eq_or_ne D ⊥ with rfl | hD
  · exact bot
  obtain ⟨s, hsD, hmax⟩ := (D : Set α).toFinite.exists_maximal (coe_nonempty.mpr hD)
  rw [← Iic_sup_erase hsD fun b hb hsb => (hmax hb hsb).antisymm hsb]
  exact step _ s (by simp) (fun t hts => mem_erase.mpr ⟨D.lower hts.le hsD, hts.not_ge⟩)
    (ih _ (erase_lt.mpr hsD))

end LowerSet

end
