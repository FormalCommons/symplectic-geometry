/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The inner product on a universe lift

For an inner product space `E` over `𝕜`, the lift `ULift E` to a higher universe is an inner
product space, with `⟪x, y⟫ = ⟪x.down, y.down⟫`. Its norm is Mathlib's norm
`ULift.normedAddCommGroup`, and its scalar action `ULift.normedSpace`, so the instance adds no
second norm.

A use is a vector bundle whose base lies in a higher universe than its model fibre, such as a
bundle associated with a principal bundle over a base in an arbitrary universe.
-/

public section

open scoped InnerProductSpace

namespace ULift

universe u

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

instance : Inner 𝕜 (ULift.{u} E) :=
  ⟨fun x y ↦ ⟪x.down, y.down⟫_𝕜⟩

theorem inner_def (x y : ULift.{u} E) : ⟪x, y⟫_𝕜 = ⟪x.down, y.down⟫_𝕜 :=
  (rfl)

@[simp]
theorem inner_up (x y : E) : ⟪(up x : ULift.{u} E), up y⟫_𝕜 = ⟪x, y⟫_𝕜 :=
  (rfl)

instance : InnerProductSpace 𝕜 (ULift.{u} E) where
  norm_sq_eq_re_inner x := by simp [inner_def]
  conj_inner_symm x y := by simp [inner_def]
  add_left x y z := by simp [inner_def, inner_add_left]
  smul_left x y r := by simp [inner_def, inner_smul_left]

end ULift

end
