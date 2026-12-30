/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Monotone.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Nat
import Mathlib.Data.Fintype.EquivFin

/-!
# One subsequence for finitely many properties

Let `Q i` be properties of subsequences, indexed by a finite type, each of which survives the
passage to a further subsequence, and suppose that every subsequence has a further subsequence with
`Q i`, for each `i`. Then one subsequence has all the properties `Q i` at once
(`Finite.exists_strictMono_forall_of_forall_exists_comp`): extract a further subsequence for each
`i` in turn. This is the usual diagonal step of compactness arguments, for finitely many
conditions.

The same holds when each `Q a` can only be reached once `Q b` holds for every `b` below `a` in a
well-founded relation, such as the children of `a` in a forest
(`WellFounded.exists_strictMono_forall_of_forall_exists_comp`): extract first for the elements
below `a`, by induction, and then for `a`.
-/

public section

namespace Finite

/-- **One subsequence for finitely many properties.** Let `Q i φ`, for `i` in a finite type, be
properties of strictly increasing sequences of indices `φ : ℕ → ℕ` that hold along every further
subsequence `φ ∘ ψ` once they hold along `φ`. If every strictly increasing `Ψ` has, for each `i`,
a further subsequence `Ψ ∘ φ` along which `Q i` holds, then one strictly increasing `φ` has all the
properties `Q i`. -/
theorem exists_strictMono_forall_of_forall_exists_comp {ι : Type*} [Finite ι]
    {Q : ι → (ℕ → ℕ) → Prop} (hQ : ∀ i (φ ψ : ℕ → ℕ), StrictMono ψ → Q i φ → Q i (φ ∘ ψ))
    (h : ∀ i (Ψ : ℕ → ℕ), StrictMono Ψ → ∃ φ, StrictMono φ ∧ Q i (Ψ ∘ φ)) :
    ∃ φ, StrictMono φ ∧ ∀ i, Q i φ := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, Q i φ by
    obtain ⟨φ, hφ, hQφ⟩ := H Finset.univ
    exact ⟨φ, hφ, fun i ↦ hQφ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert j s hj ih =>
    obtain ⟨φ, hφ, hs⟩ := ih
    obtain ⟨φ', hφ', hjQ⟩ := h j φ hφ
    refine ⟨φ ∘ φ', hφ.comp hφ', fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hjQ
    · exact hQ i φ φ' hφ' (hs i hi)

end Finite

namespace WellFounded

/-- **One subsequence down a well-founded relation.** Let `r` be a well-founded relation on a
finite type, and let `Q i φ` be properties of strictly increasing sequences of indices
`φ : ℕ → ℕ` that hold along every further subsequence once they hold along `φ`. If, for every `a`
and every strictly increasing `Ψ` along which `Q b` holds for every `b` with `r b a`, there is a
further subsequence `Ψ ∘ φ` along which `Q a` holds, then one strictly increasing `φ` has all the
properties `Q i`. -/
theorem exists_strictMono_forall_of_forall_exists_comp {ι : Type*} [Finite ι] {r : ι → ι → Prop}
    (hr : WellFounded r) {Q : ι → (ℕ → ℕ) → Prop}
    (hQ : ∀ i (φ ψ : ℕ → ℕ), StrictMono ψ → Q i φ → Q i (φ ∘ ψ))
    (h : ∀ a (Ψ : ℕ → ℕ), StrictMono Ψ → (∀ b, r b a → Q b Ψ) → ∃ φ, StrictMono φ ∧ Q a (Ψ ∘ φ)) :
    ∃ φ, StrictMono φ ∧ ∀ i, Q i φ := by
  refine Finite.exists_strictMono_forall_of_forall_exists_comp hQ fun a ↦ ?_
  induction a using hr.induction with
  | _ a ih =>
  intro Ψ hΨ
  -- First a subsequence along which `Q b` holds for every `b` with `r b a`, then one for `a`.
  obtain ⟨φ, hφ, hb⟩ := Finite.exists_strictMono_forall_of_forall_exists_comp
    (ι := {b // r b a}) (Q := fun b φ ↦ Q b.val (Ψ ∘ φ)) (fun b φ ψ hψ hb ↦ hQ b.val _ ψ hψ hb)
    fun b Φ hΦ ↦ ih b.val b.property (Ψ ∘ Φ) (hΨ.comp hΦ)
  obtain ⟨φ', hφ', ha⟩ := h a (Ψ ∘ φ) (hΨ.comp hφ) fun b hba ↦ hb ⟨b, hba⟩
  exact ⟨φ ∘ φ', hφ.comp hφ', ha⟩

end WellFounded

end
