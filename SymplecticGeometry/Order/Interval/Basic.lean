/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Interval.Basic

/-!
# Nonempty intervals and families of elements of a meet-semilattice

For a family `U : S → α` of elements of a meet-semilattice, indexed by a partial order, such that
`U s ⊓ U u ≤ U t` whenever `s ≤ t ≤ u`, the meet `U I.fst ⊓ U I.snd` over the endpoints of a
nonempty interval `I` is antitone in `I` (`NonemptyInterval.inf_le_inf_of_le`).
-/

public section

/-- For a family `U` in a meet-semilattice with `U s ⊓ U u ≤ U t` whenever `s ≤ t ≤ u`, an
inclusion of intervals `I ≤ J` gives `U J.fst ⊓ U J.snd ≤ U I.fst ⊓ U I.snd`. -/
theorem NonemptyInterval.inf_le_inf_of_le {S α : Type*} [PartialOrder S] [SemilatticeInf α]
    {U : S → α} (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ⊓ U u ≤ U t)
    {I J : NonemptyInterval S} (h : I ≤ J) : U J.fst ⊓ U J.snd ≤ U I.fst ⊓ U I.snd := by
  obtain ⟨h₁, h₂⟩ := NonemptyInterval.le_def.1 h
  exact le_inf (hU h₁ (I.fst_le_snd.trans h₂)) (hU (h₁.trans I.fst_le_snd) h₂)

end
