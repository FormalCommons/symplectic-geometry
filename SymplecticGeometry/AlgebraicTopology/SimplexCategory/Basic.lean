/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Face and degeneracy maps of the simplex category

The underlying order-preserving map of the face map `SimplexCategory.δ i : ⦋n⦌ ⟶ ⦋n + 1⦌` is
`Fin.succAbove i`, which skips the vertex `i`. Mathlib states this as `SimplexCategory.coe_δ`
for the coercion of a morphism of the concrete category `SimplexCategory`; this file states it
for the coercion of `Hom.toOrderHom`, the form that appears after unfolding the action of a
morphism on the coordinates of a simplex, and where `coe_δ` does not rewrite.

A tuple `a : Fin (n + 1) → α` is a vertex labelling of `⦋n⦌`, and composing with the monotone map
of a morphism of `SimplexCategory` pulls the labelling back. The second part of this file says how
the tuple `Fin.cons j a`, which puts `j` in front of `a`, behaves under the cofaces
`SimplexCategory.δ` and codegeneracies `SimplexCategory.σ`: the zeroth coface forgets `j`, and a
coface or codegeneracy of index `i.succ` keeps `j` in front and acts on `a` as the one of index
`i`. These are the relations that an extra (co)degeneracy which inserts a vertex in front of every
tuple has to satisfy.

## Main results

* `SimplexCategory.coe_toOrderHom_δ`: `⇑(δ i).toOrderHom = i.succAbove`.
* `Fin.cons_comp_succ_predAbove`: `Fin.cons j a ∘ i.succ.predAbove = Fin.cons j (a ∘ i.predAbove)`.
* `Fin.cons_comp_toOrderHom_δ_zero`: `Fin.cons j a ∘ δ 0 = a`.
* `Fin.cons_comp_toOrderHom_δ_one`: on `⦋0⦌`, `Fin.cons j a ∘ δ 1` is constant at `j`.
* `Fin.cons_comp_toOrderHom_δ_succ`: `Fin.cons j a ∘ δ i.succ = Fin.cons j (a ∘ δ i)`.
* `Fin.cons_comp_toOrderHom_σ_succ`: `Fin.cons j a ∘ σ i.succ = Fin.cons j (a ∘ σ i)`.

The statements about cofaces are Mathlib's `Fin.cons_comp_succ` and `Fin.cons_comp_succ_succAbove`
read through `coe_toOrderHom_δ`. The one about codegeneracies is `Fin.cons_comp_succ_predAbove`,
the analogue of the latter for `Fin.predAbove`, read through `SimplexCategory.σ`, whose monotone
map is `Fin.predAbove`.
-/

public section

namespace SimplexCategory

/-- The underlying function of the order-preserving map of the face map `δ i : ⦋n⦌ ⟶ ⦋n + 1⦌`
is `Fin.succAbove i`. -/
@[simp]
theorem coe_toOrderHom_δ {n : ℕ} (i : Fin (n + 2)) : ⇑(δ i).toOrderHom = i.succAbove := (rfl)

end SimplexCategory

namespace Fin

variable {α : Type*}

/-- Composing `Fin.cons j a` with `i.succ.predAbove` keeps `j` in front and composes `a` with
`i.predAbove`. -/
@[simp]
theorem cons_comp_succ_predAbove {n : ℕ} (j : α) (a : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (Fin.cons j a : Fin (n + 2) → α) ∘ i.succ.predAbove = Fin.cons j (a ∘ i.predAbove) := by
  funext k
  refine Fin.cases ?_ (fun k ↦ ?_) k <;> simp [Fin.succ_predAbove_succ]

/-- Pulling `Fin.cons j a` back along the zeroth coface forgets its first entry `j`. -/
theorem cons_comp_toOrderHom_δ_zero {n : ℕ} (j : α) (a : Fin (n + 1) → α) :
    (Fin.cons j a : Fin (n + 2) → α) ∘ (SimplexCategory.δ (n := n) 0).toOrderHom = a := by
  rw [SimplexCategory.coe_toOrderHom_δ, Fin.succAbove_zero]
  exact Fin.cons_comp_succ j a

/-- Pulling a tuple `Fin.cons j a` of length two back along the coface `δ 1 : ⦋0⦌ ⟶ ⦋1⦌` keeps only
its first entry `j`. -/
theorem cons_comp_toOrderHom_δ_one (j : α) (a : Fin 1 → α) :
    (Fin.cons j a : Fin 2 → α) ∘ (SimplexCategory.δ (n := 0) 1).toOrderHom = fun _ ↦ j := by
  funext k
  fin_cases k
  simp

/-- Pulling `Fin.cons j a` back along the coface `δ i.succ` keeps `j` in front and pulls `a` back
along `δ i`. -/
theorem cons_comp_toOrderHom_δ_succ {n : ℕ} (j : α) (a : Fin (n + 2) → α) (i : Fin (n + 2)) :
    (Fin.cons j a : Fin (n + 3) → α) ∘ (SimplexCategory.δ i.succ).toOrderHom =
      Fin.cons j (a ∘ (SimplexCategory.δ i).toOrderHom) := by
  rw [SimplexCategory.coe_toOrderHom_δ, SimplexCategory.coe_toOrderHom_δ]
  exact Fin.cons_comp_succ_succAbove j a i

/-- Pulling `Fin.cons j a` back along the codegeneracy `σ i.succ` keeps `j` in front and pulls `a`
back along `σ i`. -/
@[simp]
theorem cons_comp_toOrderHom_σ_succ {n : ℕ} (j : α) (a : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (Fin.cons j a : Fin (n + 2) → α) ∘ (SimplexCategory.σ i.succ).toOrderHom =
      Fin.cons j (a ∘ (SimplexCategory.σ i).toOrderHom) :=
  Fin.cons_comp_succ_predAbove j a i

end Fin

end
