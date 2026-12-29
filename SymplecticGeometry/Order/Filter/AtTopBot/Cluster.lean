/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Group

/-!
# Distances of drifting heights

This file is a part of Tau Ceti's file `TauCeti/Order/Filter/AtTopBot/Cluster.lean`, as of the
commit `d72173f5eee9` of Tau Ceti, from which it was copied. The pinned version of Tau Ceti does
not have it. It contains only `TauCeti.tendsto_abs_sub_atTop_of_ne`: if heights `σ i n` drift
apart, `σ j n - σ i n → ∞` for `i < j`, then the distance of any two distinct heights tends to
infinity. It keeps Tau Ceti's name, namespace, statement, proof and docstring. The changes are to
the imports, of which it keeps only those that this declaration needs, and to this module
docstring, which replaces Tau Ceti's.
-/

public section

open Filter

namespace TauCeti

section OrderedGroup

variable {ι α G : Type*} [AddCommGroup G] [LinearOrder G] {l : Filter α}

/-- **The distances of drifting heights tend to infinity.** If `σ j n - σ i n → ∞` for all `i < j`,
then `|σ i n - σ j n| → ∞` for all `i ≠ j`. -/
theorem tendsto_abs_sub_atTop_of_ne [LinearOrder ι] {σ : ι → α → G}
    (hσ : ∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) l atTop) {i j : ι} (hij : i ≠ j) :
    Tendsto (fun n ↦ |σ i n - σ j n|) l atTop := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [abs_sub_comm (σ i _)]
    exact tendsto_abs_atTop_atTop.comp (hσ i j h)
  · exact tendsto_abs_atTop_atTop.comp (hσ j i h)

end OrderedGroup

end TauCeti
