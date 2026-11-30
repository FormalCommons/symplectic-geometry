/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Set.Function

/-!
# Lower bounds of monotone functions

A monotone function on a linear order that is constant, equal to `c`, on a ray `(-∞, a]` is at
least `c` everywhere (`Monotone.le_of_eqOn_Iic`): below `a` it equals `c`, and above `a` it is at
least its value `c` at `a`. For a function vanishing on `(-∞, 0]` this is its nonnegativity.

The dual forms bound the function above by `c`: an antitone function equal to `c` on `(-∞, a]`
(`Antitone.le_of_eqOn_Iic`), and a monotone function equal to `c` on `[a, ∞)`
(`Monotone.le_of_eqOn_Ici`).
-/

public section

open Set

/-- A monotone function on a linear order that is equal to `c` on `(-∞, a]` is at least `c`
everywhere. -/
theorem Monotone.le_of_eqOn_Iic {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β} {a : α}
    {c : β} (hf : Monotone f) (hfa : EqOn f (fun _ ↦ c) (Iic a)) (x : α) : c ≤ f x := by
  rcases le_total x a with hx | hx
  · exact (hfa hx).ge
  · exact (hfa (le_refl a)).symm.le.trans (hf hx)

/-- An antitone function on a linear order that is equal to `c` on `(-∞, a]` is at most `c`
everywhere. -/
theorem Antitone.le_of_eqOn_Iic {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β} {a : α}
    {c : β} (hf : Antitone f) (hfa : EqOn f (fun _ ↦ c) (Iic a)) (x : α) : f x ≤ c := by
  rcases le_total x a with hx | hx
  · exact (hfa hx).le
  · exact (hf hx).trans (hfa (le_refl a)).le

/-- A monotone function on a linear order that is equal to `c` on `[a, ∞)` is at most `c`
everywhere. -/
theorem Monotone.le_of_eqOn_Ici {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β} {a : α}
    {c : β} (hf : Monotone f) (hfa : EqOn f (fun _ ↦ c) (Ici a)) (x : α) : f x ≤ c := by
  rcases le_total a x with hx | hx
  · exact (hfa hx).le
  · exact (hf hx).trans (hfa (le_refl a)).le

end
