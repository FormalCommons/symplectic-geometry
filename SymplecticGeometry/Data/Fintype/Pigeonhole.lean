/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Monotone.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.Cofinite

/-!
# Constant subsequences of sequences in a finite type

A sequence in a finite type is constant along a subsequence
(`Finite.exists_strictMono_forall_eq`): Mathlib's `Finite.exists_infinite_fiber` gives a value
that the sequence takes infinitely often, and `extraction_of_frequently_atTop` the subsequence of
the indices where it takes it.

As an application, a finite type `α` with a map `p : α → Option α`, such as the parent map of a
forest (`TauCeti.IsAncestor`), is determined up to isomorphism by a number `k = Nat.card α` and a
map `Fin k → Option (Fin k)`. When `k` is bounded, there are finitely many of these, so in a
sequence of such types one of them occurs along a subsequence.

## Main results

* `Finite.exists_strictMono_forall_eq`: a sequence in a finite type is constant along a
  subsequence.
* `Finite.exists_strictMono_forall_map_eq_optionMap`: along a subsequence, a sequence of finite
  types of bounded cardinality with maps to their `Option` are all isomorphic to one
  `Fin k` with a map `Fin k → Option (Fin k)`.
-/

public section

open Filter

namespace Finite

/-- **Constant subsequence.** A sequence `F : ℕ → T` in a finite type is constant along a
subsequence: there are a value `t` and a strictly monotone `φ : ℕ → ℕ` with `F (φ ν) = t` for
every `ν`. -/
theorem exists_strictMono_forall_eq {T : Type*} [Finite T] (F : ℕ → T) :
    ∃ (t : T) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ ν, F (φ ν) = t := by
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber F
  obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop (P := fun ν ↦ F ν = t)
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht))
  exact ⟨t, φ, hφ, hφt⟩

/-- **One isomorphism type along a subsequence.** Let `α ν` be finite types, with at most `N`
elements each, and `p ν : α ν → Option (α ν)` maps. Then there are a strictly monotone
`φ : ℕ → ℕ`, a number `k ≤ N`, a map `q : Fin k → Option (Fin k)` and, for every `ν`, an
equivalence `e ν : Fin k ≃ α (φ ν)` that carries `q` to `p (φ ν)`. -/
theorem exists_strictMono_forall_map_eq_optionMap {α : ℕ → Type*} [∀ ν, Finite (α ν)] {N : ℕ}
    (hN : ∀ ν, Nat.card (α ν) ≤ N) (p : ∀ ν, α ν → Option (α ν)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (q : Fin k → Option (Fin k)) (e : ∀ ν, Fin k ≃ α (φ ν)),
      StrictMono φ ∧ k ≤ N ∧ ∀ ν a, p (φ ν) (e ν a) = (q a).map (e ν) := by
  -- The types `Fin k` with `k ≤ N` and a map to their `Option`: a finite type.
  let T := Σ k : Fin (N + 1), Fin k → Option (Fin k)
  let F (ν : ℕ) : T := ⟨⟨Nat.card (α ν), Nat.lt_succ_of_le (hN ν)⟩,
    fun a ↦ (p ν ((Finite.equivFin (α ν)).symm a)).map (Finite.equivFin (α ν))⟩
  have hF (ν : ℕ) (t : T) (h : F ν = t) :
      ∃ e : Fin t.1 ≃ α ν, ∀ a, p ν (e a) = (t.2 a).map e := by
    subst h
    refine ⟨(Finite.equivFin (α ν)).symm, fun a ↦ ?_⟩
    simp [F, Option.map_map]
  obtain ⟨t, φ, hφ, hφt⟩ := exists_strictMono_forall_eq F
  choose e he using fun ν ↦ hF (φ ν) t (hφt ν)
  exact ⟨φ, t.1, t.2, e, hφ, Nat.lt_succ_iff.1 t.1.isLt, he⟩

end Finite

end
