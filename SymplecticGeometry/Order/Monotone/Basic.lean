/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Set.Function

/-!
# Bounds of monotone and antitone functions constant on a ray

A monotone function on a linear order that is constant, equal to `c`, on a ray `(-∞, a]` is at
least `c` everywhere (`Monotone.le_of_eqOn_Iic`): below `a` it equals `c`, and above `a` it is at
least its value `c` at `a`. For a function vanishing on `(-∞, 0]` this is its nonnegativity.

The dual forms bound the function above by `c`: an antitone function equal to `c` on `(-∞, a]`
(`Antitone.ge_of_eqOn_Iic`), and a monotone function equal to `c` on `[a, ∞)`
(`Monotone.ge_of_eqOn_Ici`). Both follow from the first through `OrderDual`. An antitone
function equal to `b` on `(-∞, a]` and to `c` on `[a', ∞)` thus takes its values in `[c, b]`
(`Antitone.mem_Icc_of_eqOn_Iic_of_eqOn_Ici`), as a cut-off does in `[0, 1]`. Any function equal
to `b` on `(-∞, a]` and to some `c ≠ b` on `[a', ∞)` has `a ≤ a'`
(`le_of_eqOn_Iic_of_eqOn_Ici`).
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
theorem Antitone.ge_of_eqOn_Iic {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β} {a : α}
    {c : β} (hf : Antitone f) (hfa : EqOn f (fun _ ↦ c) (Iic a)) (x : α) : f x ≤ c :=
  hf.dual_right.le_of_eqOn_Iic hfa x

/-- A monotone function on a linear order that is equal to `c` on `[a, ∞)` is at most `c`
everywhere. -/
theorem Monotone.ge_of_eqOn_Ici {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β} {a : α}
    {c : β} (hf : Monotone f) (hfa : EqOn f (fun _ ↦ c) (Ici a)) (x : α) : f x ≤ c :=
  hf.dual.le_of_eqOn_Iic (a := OrderDual.toDual a) hfa x

/-- An antitone function on a linear order that is equal to `b` on `(-∞, a]` and to `c` on
`[a', ∞)` takes its values in `[c, b]`. -/
theorem Antitone.mem_Icc_of_eqOn_Iic_of_eqOn_Ici {α β : Type*} [LinearOrder α] [Preorder β]
    {f : α → β} {a a' : α} {b c : β} (hf : Antitone f) (hfa : EqOn f (fun _ ↦ b) (Iic a))
    (hfa' : EqOn f (fun _ ↦ c) (Ici a')) (x : α) : f x ∈ Icc c b :=
  ⟨hf.dual_right.ge_of_eqOn_Ici (c := OrderDual.toDual c) hfa' x, hf.ge_of_eqOn_Iic hfa x⟩

/-- A function on a linear order that is equal to `b` on `(-∞, a]` and to `c ≠ b` on `[a', ∞)`
has `a ≤ a'`. -/
theorem le_of_eqOn_Iic_of_eqOn_Ici {α β : Type*} [LinearOrder α] {f : α → β} {a a' : α}
    {b c : β} (hbc : b ≠ c) (hfa : EqOn f (fun _ ↦ b) (Iic a))
    (hfa' : EqOn f (fun _ ↦ c) (Ici a')) : a ≤ a' :=
  not_lt.1 fun h ↦ hbc ((hfa (le_refl a)).symm.trans (hfa' h.le))

end
