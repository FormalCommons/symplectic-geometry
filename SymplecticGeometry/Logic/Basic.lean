/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.Logic.Basic

/-!
# Basic logic

Lemmas about heterogeneous equality that complement those of `Mathlib.Basic.Logic.Basic`.

## Main statements

* `congr_arg₂_heq`: a family of functions `f a : β a → γ a` sends heterogeneously equal arguments
  over equal indices to heterogeneously equal values, a two-argument companion of
  `congr_arg_heq`.
-/

public section

/-- A family of functions `f a : β a → γ a` sends heterogeneously equal arguments over equal
indices to heterogeneously equal values. -/
theorem congr_arg₂_heq {α : Sort*} {β γ : α → Sort*} (f : ∀ a, β a → γ a) {a₁ a₂ : α}
    (ha : a₁ = a₂) {x : β a₁} {y : β a₂} (hxy : x ≍ y) : f a₁ x ≍ f a₂ y := by
  subst ha; rw [eq_of_heq hxy]

end
