/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Tuples `Fin.cons j a` along faces and degeneracies

A tuple `a : Fin (n + 1) → α` is a vertex labelling of `⦋n⦌`, and composing with the monotone map
of a morphism of `SimplexCategory` pulls the labelling back. This file says how the tuple
`Fin.cons j a`, which puts `j` in front of `a`, behaves under the cofaces `SimplexCategory.δ` and
codegeneracies `SimplexCategory.σ`: the zeroth coface forgets `j`, and a coface or codegeneracy of
index `i.succ` keeps `j` in front and acts on `a` as the one of index `i`. These are the relations
that an extra (co)degeneracy which inserts a vertex in front of every tuple has to satisfy.

## Main results

* `Fin.cons_comp_toOrderHom_δ_zero`: `Fin.cons j a ∘ δ 0 = a`.
* `Fin.cons_comp_toOrderHom_δ_one`: on `⦋0⦌`, `Fin.cons j a ∘ δ 1` is constant at `j`.
* `Fin.cons_comp_toOrderHom_δ_succ`: `Fin.cons j a ∘ δ i.succ = Fin.cons j (a ∘ δ i)`.
* `Fin.cons_comp_toOrderHom_σ_succ`: `Fin.cons j a ∘ σ i.succ = Fin.cons j (a ∘ σ i)`.

The statements about cofaces are Mathlib's `Fin.cons_comp_succ` and `Fin.cons_comp_succ_succAbove`
written through `SimplexCategory.δ`, whose monotone map is `Fin.succAbove`.
-/

public section

open scoped Simplicial

namespace Fin

variable {α : Type*}

/-- Pulling `Fin.cons j a` back along the zeroth coface forgets its first entry `j`. -/
lemma cons_comp_toOrderHom_δ_zero {n : ℕ} (j : α) (a : Fin (n + 1) → α) :
    (Fin.cons j a : Fin (n + 2) → α) ∘ (SimplexCategory.δ (n := n) 0).toOrderHom = a :=
  Fin.cons_comp_succ j a

/-- Pulling a tuple `Fin.cons j a` of length two back along the coface `δ 1 : ⦋0⦌ ⟶ ⦋1⦌` keeps only
its first entry `j`. -/
lemma cons_comp_toOrderHom_δ_one (j : α) (a : Fin 1 → α) :
    (Fin.cons j a : Fin 2 → α) ∘ (SimplexCategory.δ (n := 0) 1).toOrderHom = fun _ ↦ j := by
  funext k
  fin_cases k
  rfl

/-- Pulling `Fin.cons j a` back along the coface `δ i.succ` keeps `j` in front and pulls `a` back
along `δ i`. -/
lemma cons_comp_toOrderHom_δ_succ {n : ℕ} (j : α) (a : Fin (n + 2) → α) (i : Fin (n + 2)) :
    (Fin.cons j a : Fin (n + 3) → α) ∘ (SimplexCategory.δ i.succ).toOrderHom =
      Fin.cons j (a ∘ (SimplexCategory.δ i).toOrderHom) :=
  Fin.cons_comp_succ_succAbove j a i

/-- Pulling `Fin.cons j a` back along the codegeneracy `σ i.succ` keeps `j` in front and pulls `a`
back along `σ i`. -/
lemma cons_comp_toOrderHom_σ_succ {n : ℕ} (j : α) (a : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (Fin.cons j a : Fin (n + 2) → α) ∘ (SimplexCategory.σ i.succ).toOrderHom =
      Fin.cons j (a ∘ (SimplexCategory.σ i).toOrderHom) := by
  funext k
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · simp [SimplexCategory.σ]
  · simp [SimplexCategory.σ, Fin.succ_predAbove_succ]

end Fin

end
