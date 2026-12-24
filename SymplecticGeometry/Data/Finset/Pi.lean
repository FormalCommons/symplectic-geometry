/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Update

/-!
# Restricting dependent functions to a smaller finset

For finsets `s ⊆ t`, every family indexed by `s` extends to a family indexed by `t` when each
type of the family is nonempty, so the restriction `Finset.restrict₂` is onto. The extension by
`Function.updateFinset` is the step of Tau Ceti's proof of
`TauCeti.ImplicitAtlas.Core.act_mem_range_footprintMap`.

## Main results

* `Finset.surjective_restrict₂`: the restriction of families indexed by `t` to `s ⊆ t` is onto,
  when every `π i` is nonempty.
-/

public section

namespace Finset

variable {ι : Type*} {π : ι → Type*} {s t : Finset ι}

/-- For `s ⊆ t`, the restriction of families indexed by `t` to `s` is onto when every `π i` is
nonempty: a family on `s` extends to `t` by `Function.updateFinset`. -/
theorem surjective_restrict₂ [∀ i, Nonempty (π i)] (h : s ⊆ t) :
    Function.Surjective (restrict₂ (π := π) h) := by
  classical
  intro y
  refine ⟨t.restrict (Function.updateFinset (fun i ↦ Classical.arbitrary (π i)) s y), ?_⟩
  rw [← Function.comp_apply (f := restrict₂ h), restrict₂_comp_restrict,
    Function.restrict_updateFinset]

end Finset

end
