/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Logic.Function.Basic

/-!
# Basic lemmas about functions

A lemma about `Function.extend` that complements those of `Mathlib.Logic.Function.Basic`.

## Main statements

* `Function.extend_induction`: a property of the points of `β` and their values holds for
  `Function.extend f g e'` when it holds for `g` at the points of the range of `f` and for `e'`
  everywhere.
-/

public section

namespace Function

/-- A property `Q b c` of points `b` and values `c` holds for `extend f g e'` at every point when
it holds for the value `g a` at every point `f a` and for the value `e' b` at every point `b`.
No injectivity of `f` is needed. -/
theorem extend_induction {α β γ : Sort*} {f : α → β} {g : α → γ} {e' : β → γ}
    {Q : β → γ → Prop} (hg : ∀ a, Q (f a) (g a)) (he : ∀ b, Q b (e' b)) (b : β) :
    Q b (extend f g e' b) := by
  classical
  rw [extend_def]
  split
  next h =>
    have hc := hg (Classical.choose h)
    rwa [Classical.choose_spec h] at hc
  next => exact he b

end Function

end
