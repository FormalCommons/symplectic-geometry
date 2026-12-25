/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Nat
public import Mathlib.Order.Monotone.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# One subsequence for finitely many extractions

Let `P k φ` be properties of a subsequence `φ : ℕ → ℕ`, for `k` in a finite type, each of which
passes to every further subsequence `φ ∘ ψ`, and each of which some further subsequence of any
given subsequence has. Then a single subsequence has all of them
(`Filter.extraction_forall_of_finite`): extract once for each `k`, one after another, each time
from the subsequence reached so far. This is how the limits of finitely many sequences, each
found along a subsequence of its own, are read along one subsequence.
-/

public section

namespace Filter

/-- **One subsequence for finitely many extractions.** Let `P k φ`, for `k` in a finite type,
be properties of a strictly increasing `φ : ℕ → ℕ` such that `P k φ` implies `P k (φ ∘ ψ)` for
every strictly increasing `ψ`, and such that every strictly increasing `φ` has a strictly
increasing `ψ` with `P k (φ ∘ ψ)`. Then some strictly increasing `φ` has `P k φ` for every
`k`. -/
theorem extraction_forall_of_finite {K : Type*} [Finite K] {P : K → (ℕ → ℕ) → Prop}
    (hcomp : ∀ k (φ ψ : ℕ → ℕ), StrictMono ψ → P k φ → P k (φ ∘ ψ))
    (hex : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k φ := by
  classical
  have := Fintype.ofFinite K
  suffices h : ∀ F : Finset K, ∃ φ, StrictMono φ ∧ ∀ k ∈ F, P k φ by
    obtain ⟨φ, hφ, h⟩ := h Finset.univ
    exact ⟨φ, hφ, fun k ↦ h k (Finset.mem_univ k)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert k F _ ih =>
    obtain ⟨φ, hφ, hF⟩ := ih
    obtain ⟨ψ, hψ, hk⟩ := hex k φ hφ
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun k' hk' ↦ ?_⟩
    rcases Finset.mem_insert.1 hk' with rfl | hk'
    · exact hk
    · exact hcomp k' φ ψ hψ (hF k' hk')

end Filter
