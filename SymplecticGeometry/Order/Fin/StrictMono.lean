/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Strictly monotone maps out of `Fin` with the same range

A strictly monotone map out of `Fin k` lists its range in increasing order, so it is determined by
its range, and so is `k`. Mathlib's `StrictMono.range_inj_of_wellFoundedLT` says this for two maps
with the same domain; `Fin.exists_eq_cast_of_strictMono_of_range_eq` allows two domains `Fin k`
and `Fin k'`, whose sizes it shows to be equal by counting the range
(`Nat.card_range_of_injective`).
-/

public section

namespace Fin

/-- Two strictly monotone maps out of `Fin k` and `Fin k'` with the same range have `k = k'`, and
agree along `Fin.cast`. -/
theorem exists_eq_cast_of_strictMono_of_range_eq {γ : Type*} [Preorder γ] {k k' : ℕ}
    {f : Fin k → γ} {g : Fin k' → γ} (hf : StrictMono f) (hg : StrictMono g)
    (h : Set.range f = Set.range g) : ∃ hk : k = k', ∀ i, f i = g (i.cast hk) := by
  have hk : k' = k := by
    simpa [h, Nat.card_range_of_injective hg.injective] using
      Nat.card_range_of_injective hf.injective
  subst hk
  exact ⟨rfl, fun i ↦ by simp [(hf.range_inj_of_wellFoundedLT hg).1 h]⟩

end Fin

end
