/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.PEquiv

/-!
# The partial function of a relation

This file is a part of Tau Ceti's file `TauCeti/Basic/PEquiv.lean`, as of the commit
`cfcbe3fbcc2f` of Tau Ceti, from which it was copied. It contains the partial function
`PEquiv.ofRelFun r`, which sends `a` to some `b` with `r a b` if there is one, and
`PEquiv.ofRelFun_eq_some_iff`, which reads off its values when each `a` is related to at most one
`b`. Tau Ceti builds its partial equivalence `PEquiv.ofRel` from them; the library takes that
from Tau Ceti.

They are stated under their Tau Ceti names and namespace, with Tau Ceti's statements, proofs and
docstrings. The one change is that they are public, where Tau Ceti's are `private`, since
`SymplecticGeometry/Data/Set/Pairwise/Index.lean` uses them to index the members of a pairwise
disjoint family of sets. Because of it, a move of Tau Ceti past this commit keeps this
file: it can be deleted only once Tau Ceti makes these declarations public.
-/

public section

namespace PEquiv

variable {α β : Type*}

section OfRel

variable {r : α → β → Prop}

open scoped Classical in
/-- The partial function sending `a` to some `b` with `r a b`, if there is one. When each `a` is
related to at most one `b`, its value at `a` is exactly the `b` related to `a`. -/
noncomputable def ofRelFun (r : α → β → Prop) (a : α) : Option β :=
  if h : ∃ b, r a b then some h.choose else none

theorem ofRelFun_eq_some_iff (hr : ∀ a b b', r a b → r a b' → b = b') {a : α} {b : β} :
    ofRelFun r a = some b ↔ r a b := by
  unfold ofRelFun
  split_ifs with h
  · exact ⟨fun hb ↦ Option.some.inj hb ▸ h.choose_spec,
      fun hab ↦ congrArg some (hr a _ _ h.choose_spec hab)⟩
  · exact ⟨fun hb ↦ by simp at hb, fun hab ↦ (h ⟨b, hab⟩).elim⟩

end OfRel

end PEquiv
