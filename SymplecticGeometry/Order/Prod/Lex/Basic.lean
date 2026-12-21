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
* `Prod.Lex.swapEquiv α β`: the exchange of the coordinates, an equivalence `α ×ₗ β ≃ β ×ₗ α`
  of types; it is in general not monotone (for example on `ℕ ×ₗ ℕ`), so not an order
  isomorphism.
* `Function.Embedding.strictMono_congr_toLex_prodMap`: the coordinatewise map of two strictly
  monotone embeddings, read on the lexicographic products as `(φ.prodMap ψ).congr toLex toLex`, is
  strictly monotone.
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

namespace Prod.Lex

variable (α β : Type*)

/-- The exchange of the coordinates of a lexicographic product, `toLex (a, b) ↦ toLex (b, a)`,
as an equivalence `α ×ₗ β ≃ β ×ₗ α`. It is in general not monotone for the
lexicographic orders (for example on `ℕ ×ₗ ℕ`), so it is an `Equiv` and not an `OrderIso`. -/
def swapEquiv : α ×ₗ β ≃ β ×ₗ α :=
  ofLex.trans ((Equiv.prodComm α β).trans toLex)

theorem swapEquiv_def : swapEquiv α β = ofLex.trans ((Equiv.prodComm α β).trans toLex) :=
  (rfl)

variable {α β}

@[simp]
theorem swapEquiv_apply (p : α ×ₗ β) : swapEquiv α β p = toLex (ofLex p).swap :=
  (rfl)

@[simp]
theorem swapEquiv_symm : (swapEquiv α β).symm = swapEquiv β α :=
  (rfl)

end Prod.Lex

/-- The coordinatewise map `(a, b) ↦ (φ a, ψ b)` of embeddings `φ` and `ψ`, read on the
lexicographic products as `(φ.prodMap ψ).congr toLex toLex`, is strictly monotone when `φ` and
`ψ` are. -/
theorem Function.Embedding.strictMono_congr_toLex_prodMap {α β γ δ : Type*} [Preorder α]
    [Preorder β] [Preorder γ] [Preorder δ] {φ : α ↪ γ} {ψ : β ↪ δ} (hφ : StrictMono φ)
    (hψ : StrictMono ψ) : StrictMono ((φ.prodMap ψ).congr toLex toLex) := by
  intro x y h
  rw [Prod.Lex.lt_iff] at h
  simp only [Function.Embedding.congr_apply, toLex_symm_eq, Function.comp_apply,
    Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd, Prod.Lex.toLex_lt_toLex]
  exact h.imp (fun h ↦ hφ h) fun h ↦ ⟨congrArg φ h.1, hψ h.2⟩

end
