/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Free circle actions and `AddCircle.toCircle`

Let `Circle` act freely on a type `E`, in the sense of `IsCancelSMul Circle E`. For a nonzero
period `T`, Mathlib's `AddCircle.toCircle` is injective (`AddCircle.injective_toCircle`), so the
map `a ↦ a.toCircle • x` from `AddCircle T` to `E` is injective for every point `x`
(`AddCircle.toCircle_smul_left_injective`, `AddCircle.toCircle_smul_left_inj`): an element of
`AddCircle T` is determined by where it moves a single point.
-/

public section

namespace AddCircle

variable {T : ℝ} {E : Type*} [SMul Circle E] [IsCancelSMul Circle E]

/-- For a free action of `Circle` on `E` and a nonzero period `T`, the map
`a ↦ a.toCircle • x` from `AddCircle T` to `E` is injective, for every `x : E`. -/
theorem toCircle_smul_left_injective (hT : T ≠ 0) (x : E) :
    Function.Injective fun a : AddCircle T ↦ a.toCircle • x :=
  fun _ _ h ↦ injective_toCircle hT (IsCancelSMul.right_cancel _ _ x h)

/-- For a free action of `Circle` on `E` and a nonzero period `T`, two elements of `AddCircle T`
move a point `x : E` to the same place exactly when they are equal. -/
@[simp]
theorem toCircle_smul_left_inj (hT : T ≠ 0) {a b : AddCircle T} {x : E} :
    a.toCircle • x = b.toCircle • x ↔ a = b :=
  (toCircle_smul_left_injective hT x).eq_iff

end AddCircle

end
