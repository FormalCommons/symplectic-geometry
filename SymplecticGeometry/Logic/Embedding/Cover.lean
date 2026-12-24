/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Filter.Cofinite

/-!
# Pairs of embeddings into `Fin k` whose ranges cover it

Two embeddings `e : Fin r ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges together cover `Fin k`
force `k ≤ r + s`, so there are only finitely many such triples `(k, e, e')`. Hence if, for every
index `ν`, some covering triple satisfies a property `P ν`, then one covering triple satisfies
`P ν` for infinitely many `ν`, that is for every term of a subsequence
(`Function.Embedding.exists_strictMono_of_forall_exists_cover`).

This is the step shared by the two ways of merging two sequences of marked classes along a
subsequence, for marked Floer trajectories and for marked thickened trajectories, where `k` is
the number of merged extra marks and `e`, `e'` say which of them each sequence keeps.

## Main results

* `Function.Embedding.exists_strictMono_of_forall_exists_cover`: one covering triple `(k, e, e')`
  serves a whole subsequence.
-/

public section

open Filter

namespace Function.Embedding

/-- **One pattern of covering embeddings along a subsequence.** Let `P ν k e e'` be a property of
an index `ν`, a number `k` and embeddings `e : Fin r ↪ Fin k`, `e' : Fin s ↪ Fin k`. If for every
`ν` it holds for some `k`, `e` and `e'` whose ranges cover `Fin k`, then there are a strictly
monotone `φ : ℕ → ℕ`, a number `k ≤ r + s` and embeddings `e`, `e'` whose ranges cover `Fin k`,
such that `P (φ ν) k e e'` holds for every `ν`. -/
theorem exists_strictMono_of_forall_exists_cover {r s : ℕ}
    {P : ℕ → (k : ℕ) → (Fin r ↪ Fin k) → (Fin s ↪ Fin k) → Prop}
    (hP : ∀ ν, ∃ (k : ℕ) (e : Fin r ↪ Fin k) (e' : Fin s ↪ Fin k),
      P ν k e e' ∧ ∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (e : Fin r ↪ Fin k) (e' : Fin s ↪ Fin k),
      StrictMono φ ∧ k ≤ r + s ∧ (∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t) ∧
        ∀ ν, P (φ ν) k e e' := by
  -- The triples: a number `k ≤ r + s` and two embeddings into `Fin k`, a finite type.
  let T := Σ k : Fin (r + s + 1), (Fin r ↪ Fin k) × (Fin s ↪ Fin k)
  have hT : ∀ ν, ∃ t : T, P ν t.1 t.2.1 t.2.2 ∧ ∀ u, (∃ i, t.2.1 i = u) ∨ ∃ j, t.2.2 j = u := by
    intro ν
    obtain ⟨k, e, e', hP, he⟩ := hP ν
    have hk : k ≤ r + s := by
      have hsurj : Function.Surjective (Sum.elim e e') := fun u ↦ by
        rcases he u with ⟨i, hi⟩ | ⟨j, hj⟩
        exacts [⟨.inl i, hi⟩, ⟨.inr j, hj⟩]
      simpa using Fintype.card_le_of_surjective _ hsurj
    exact ⟨⟨⟨k, by omega⟩, e, e'⟩, hP, he⟩
  choose F hF hFcov using hT
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber F
  obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop (P := fun ν ↦ F ν = t)
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht))
  exact ⟨φ, t.1, t.2.1, t.2.2, hφ, Nat.lt_succ_iff.1 t.1.isLt, hφt 0 ▸ hFcov (φ 0),
    fun ν ↦ hφt ν ▸ hF (φ ν)⟩

end Function.Embedding

end
