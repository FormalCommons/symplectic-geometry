/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Monotone.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Nat
import TauCeti.Order.Filter.AtTopBot

/-!
# One subsequence for properties down a well-founded relation

Let `Q i` be properties of subsequences, indexed by a finite type, each of which survives the
passage to a further subsequence. If every subsequence has a further subsequence with `Q i`, for
each `i`, then one subsequence has all the properties `Q i` at once
(`TauCeti.extraction_forall_of_finite`).

This file gives the same when each `Q a` can only be reached once `Q b` holds for every `b` below
`a` in a well-founded relation, such as the children of `a` in a forest
(`WellFounded.exists_strictMono_forall_of_forall_exists_comp`): extract first for the elements
below `a`, by induction, and then for `a`, each time by `TauCeti.extraction_forall_of_finite`.
-/

public section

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
  refine TauCeti.extraction_forall_of_finite (fun a ↦ ?_) hQ
  induction a using hr.induction with
  | _ a ih =>
  intro Ψ hΨ
  -- First a subsequence along which `Q b` holds for every `b` with `r b a`, then one for `a`.
  obtain ⟨φ, hφ, hb⟩ := TauCeti.extraction_forall_of_finite (ι := {b // r b a})
    (P := fun b φ ↦ Q b.val (Ψ ∘ φ)) (fun b Φ hΦ ↦ ih b.val b.property (Ψ ∘ Φ) (hΨ.comp hΦ))
    fun b φ ψ hψ hb ↦ hQ b.val _ ψ hψ hb
  obtain ⟨φ', hφ', ha⟩ := h a (Ψ ∘ φ) (hΨ.comp hφ) fun b hba ↦ hb ⟨b, hba⟩
  exact ⟨φ ∘ φ', hφ.comp hφ', ha⟩

end WellFounded

end
