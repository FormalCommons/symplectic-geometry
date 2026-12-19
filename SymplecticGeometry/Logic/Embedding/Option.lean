/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Data.Set.Operations

/-!
# Filling the gap of an embedding into `Option α`

For an embedding `q : ι ↪ Option α` and a point `i : α`, the map `fun k ↦ (q k).getD i` replaces
the value `none` by `i`. It can fail to be injective only where `q` takes both values `none` and
`some i`, and it is injective off the position at which `q` takes the value `none`.

## Main results

* `Function.Embedding.exists_eq_none_eq_some_of_not_injective_getD`: if replacing `none` by `i`
  is not injective, then `q` takes the values `none` and `some i`.
* `Function.Embedding.injOn_getD_of_eq_none`: replacing `none` by `i` is injective off the
  position of `none`.
-/

public section

namespace Function.Embedding

variable {ι α : Type*} {q : ι ↪ Option α} {i : α}

/-- If replacing `none` by `i` in the values of an embedding `q : ι ↪ Option α` is not injective,
then `q` takes the value `none` at some `a` and the value `some i` at some `b`. -/
theorem exists_eq_none_eq_some_of_not_injective_getD
    (h : ¬Injective fun k ↦ (q k).getD i) : ∃ a b, q a = none ∧ q b = some i := by
  simp only [Injective, not_forall] at h
  obtain ⟨k, l, hkl, hne⟩ := h
  have hq := q.injective.ne hne
  cases hk : q k with
  | none =>
    cases hl : q l with
    | none => exact absurd (hk.trans hl.symm) hq
    | some y => exact ⟨k, l, hk, by simp_all⟩
  | some x =>
    cases hl : q l with
    | none => exact ⟨l, k, hl, by simp_all⟩
    | some y => exact absurd (by simp_all) hq

/-- If an embedding `q : ι ↪ Option α` takes the value `none` at `a`, then replacing `none` by `i`
in its values is injective on the complement of `{a}`. -/
theorem injOn_getD_of_eq_none {a : ι} (ha : q a = none) :
    Set.InjOn (fun k ↦ (q k).getD i) {a}ᶜ := by
  intro k hk l hl hkl
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp fun h ↦ hk (q.injective (h.trans ha.symm))
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp fun h ↦ hl (q.injective (h.trans ha.symm))
  simp only [hx, hy, Option.getD_some] at hkl
  exact q.injective (hx.trans (hkl ▸ hy.symm))

end Function.Embedding

end
