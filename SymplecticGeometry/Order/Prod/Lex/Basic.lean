/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Hom.Lex
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Lexicographic products

Supplementary facts about the type synonym `Lex` and lexicographic products:

* `Lex` of a finite type is finite (the instance `Lex.finite`).
* `Prod.Lex.le_of_toLex_le`: on two pairs that are comparable coordinatewise, the lexicographic
  order agrees with the coordinatewise one.
* `Prod.Lex.prodLexAssoc_symm_apply'`: the inverse of the associator `Prod.Lex.prodLexAssoc`,
  evaluated in a form that `simp` applies.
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

/-- The inverse of the order isomorphism `Prod.Lex.prodLexAssoc`, evaluated. Mathlib's
`Prod.Lex.prodLexAssoc_symm_apply` is stated for `RelIso.symm`, so `simp` does not apply it to
the `OrderIso.symm` form. -/
@[simp]
theorem prodLexAssoc_symm_apply' (α β γ : Type*) [Preorder α] [Preorder β] [Preorder γ]
    (x : α ×ₗ β ×ₗ γ) :
    (prodLexAssoc α β γ).symm x =
      toLex (toLex ((ofLex x).1, (ofLex (ofLex x).2).1), (ofLex (ofLex x).2).2) :=
  rfl

end Prod.Lex

end
