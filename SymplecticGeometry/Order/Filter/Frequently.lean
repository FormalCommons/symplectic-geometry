/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Filter.Basic

/-!
# Frequently as eventually along a finer filter

A property holds frequently along a filter `l` exactly when it holds eventually along some
nontrivial filter `l' ≤ l`; one such filter is `l ⊓ 𝓟 {x | p x}`. This is the form used to pass
to a "subsequence" along which a property holds, as in a proof by cases on whether a property
holds eventually.

## Main results

* `Filter.frequently_iff_exists_le_eventually`: `∃ᶠ x in l, p x` exactly when
  `∀ᶠ x in l', p x` for some nontrivial `l' ≤ l`.
-/

public section

namespace Filter

variable {α : Type*} {l : Filter α} {p : α → Prop}

/-- A property holds frequently along `l` if and only if it holds eventually along a nontrivial
filter finer than `l`. -/
theorem frequently_iff_exists_le_eventually :
    (∃ᶠ x in l, p x) ↔ ∃ l' ≤ l, l'.NeBot ∧ ∀ᶠ x in l', p x := by
  refine ⟨fun h ↦ ⟨l ⊓ 𝓟 {x | p x}, inf_le_left, h.neBot',
    eventually_inf_principal.2 (Eventually.of_forall fun _ ↦ id)⟩, ?_⟩
  rintro ⟨l', hl', hne, hp⟩
  exact hp.frequently.filter_mono hl'

alias ⟨Frequently.exists_le_eventually, _⟩ := frequently_iff_exists_le_eventually

end Filter
