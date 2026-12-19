/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Lexicographic products

Supplementary facts about the type synonym `Lex` and lexicographic products:

* `Lex` of a finite type is finite (the instance `Lex.finite`).
* `Prod.Lex.le_of_toLex_le`: on two pairs that are comparable coordinatewise, the lexicographic
  order agrees with the coordinatewise one.
-/

public section

/-- The type synonym `Lex α` of a finite type is finite. -/
instance Lex.finite {α : Type*} [Finite α] : Finite (Lex α) :=
  ‹Finite α›

namespace Prod.Lex

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- Of two pairs that are comparable coordinatewise, the lexicographically smaller one is
smaller coordinatewise. -/
theorem le_of_toLex_le {p q : α × β} (h₁ : p ≤ q ∨ q ≤ p) (h₂ : toLex p ≤ toLex q) :
    p ≤ q :=
  h₁.elim id fun h => (toLex.injective (le_antisymm h₂ (toLex_mono h))).le

end Prod.Lex

end
