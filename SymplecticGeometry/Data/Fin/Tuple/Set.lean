/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Operations

/-!
# Dropping the last entry of a tuple in a box

`Fin.init` drops the last entry of a tuple `x : ∀ i : Fin (n + 1), α i`. If `x` lies in the box
`Set.univ.pi s`, then `Fin.init x` lies in every box `Set.univ.pi t` with `s i.castSucc ⊆ t i`
for all `i : Fin n` (`Set.mapsTo_finInit_univ_pi`). For example, it maps the cube
`[0, a'] ^ (n + 1)` into the cube `[0, a] ^ n` when `a' ≤ a`. This is the `Set.pi` analogue of
one direction of Mathlib's `Fin.mem_piFinset_iff_last_init`.
-/

public section

namespace Set

variable {n : ℕ} {α : Fin (n + 1) → Type*}

/-- `Fin.init` maps the box `univ.pi s` of `(n + 1)`-tuples into the box `univ.pi t` of
`n`-tuples whenever each factor `s i.castSucc` lies in `t i`. -/
theorem mapsTo_finInit_univ_pi {s : ∀ i, Set (α i)} {t : ∀ i : Fin n, Set (α i.castSucc)}
    (h : ∀ i, s i.castSucc ⊆ t i) : MapsTo Fin.init (univ.pi s) (univ.pi t) :=
  fun _ hx i _ ↦ h i (hx i.castSucc (mem_univ _))

end Set

end
