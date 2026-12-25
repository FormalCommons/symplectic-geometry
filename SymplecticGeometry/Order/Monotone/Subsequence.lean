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
# One subsequence for finitely many properties

Let `Q a ψ` be properties of subsequences `ψ : ℕ → ℕ`, one for each `a` in a finite type, that
pass to every further subsequence (`Q a ψ → Q a (ψ ∘ χ)` for `χ` strictly monotone), and such
that every subsequence has a further one with `Q a`. Then one subsequence has all of them: take
the further subsequences one after another, by induction on a `Finset`.

This is the usual way of treating finitely many sequences one at a time, each along the
subsequence found for the earlier ones, as in compactness arguments.

## Main results

* `Finite.exists_strictMono_forall_of_forall_exists_comp`: finitely many properties of
  subsequences, each stable under further subsequences and each reached from every subsequence,
  hold together along one subsequence.
-/

public section

namespace Finite

/-- **One subsequence for finitely many properties.** Let `ι` be a finite type and `Q a`, for
`a : ι`, properties of maps `ℕ → ℕ` such that `Q a ψ` implies `Q a (ψ ∘ χ)` for every strictly
monotone `χ`, and such that every strictly monotone `ψ` has a strictly monotone `χ` with
`Q a (ψ ∘ χ)`. Then some strictly monotone `ψ` satisfies `Q a ψ` for every `a`. -/
theorem exists_strictMono_forall_of_forall_exists_comp {ι : Type*} [Finite ι]
    {Q : ι → (ℕ → ℕ) → Prop}
    (hQ : ∀ a ψ (χ : ℕ → ℕ), StrictMono χ → Q a ψ → Q a (ψ ∘ χ))
    (hex : ∀ a (ψ : ℕ → ℕ), StrictMono ψ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ Q a (ψ ∘ χ)) :
    ∃ ψ, StrictMono ψ ∧ ∀ a, Q a ψ := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ ψ, StrictMono ψ ∧ ∀ a ∈ s, Q a ψ by
    obtain ⟨ψ, hψ, h⟩ := h Finset.univ
    exact ⟨ψ, hψ, fun a ↦ h a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ψ, hψ, h⟩ := ih
    obtain ⟨χ, hχ, hQa⟩ := hex a ψ hψ
    refine ⟨ψ ∘ χ, hψ.comp hχ, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hQa
    · exact hQ b ψ χ hχ (h b hb)

end Finite

end
