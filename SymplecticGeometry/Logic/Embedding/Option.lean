/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Data.Set.Operations

/-!
# Embeddings into `Option α`

For an embedding `q : ι ↪ Option α` and a point `i : α`, the map `fun k ↦ (q k).getD i` replaces
the value `none` by `i`. It can fail to be injective only where `q` takes both values `none` and
`some i`, and it is injective off the position at which `q` takes the value `none`.
Where `q` avoids `none` on the image of an injective map `s : κ → ι`, it restricts along `s` to an
embedding `κ ↪ α`.

Along `some`, the map `e.optionMap` of an embedding `e : α ↪ β` is `e` followed by `some`, and an
embedding followed by `some` never takes the value `none`. So an embedding `t : Fin n ↪ α`
followed by `some` extends by `none` to an embedding `t.snocNone : Fin (n + 1) ↪ Option α`,
with the values `some (t i)` at the first `n` indices and `none` at the last one.

In the other direction, an embedding `q : ι ↪ β` that takes at most one value outside a predicate
`p` gives an embedding `ι ↪ Option {b // p b}`, which sends the position of that value to `none`.

## Main results

* `Function.Embedding.exists_eq_none_eq_some_of_not_injective_getD`: if replacing `none` by `i`
  is not injective, then `q` takes the values `none` and `some i`.
* `Function.Embedding.injOn_getD_of_eq_none`: replacing `none` by `i` is injective off the
  position of `none`.
* `Function.Embedding.exists_apply_eq_some_of_ne_none`: an embedding into `Option α` that avoids
  `none` along an injective map gives an embedding into `α` along it.
* `Function.Embedding.exists_eq_trans_some_of_ne_none`: an embedding into `Option α` that avoids
  `none` factors through `some`.
* `Function.Embedding.some_trans_optionMap`: `some` followed by `e.optionMap` is `e` followed by
  `some`.
* `Function.Embedding.none_notMem_range_trans_some`: an embedding followed by `some` misses
  `none`.
* `Function.Embedding.snocNone`: an embedding of `Fin n` followed by `some`, extended by `none`.
* `Function.Embedding.exists_option_subtype`: an embedding with at most one value outside `p`
  gives an embedding into `Option {b // p b}`.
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

/-- If an embedding `q : ι ↪ Option α` takes no value `none` on the image of an injective map
`s : κ → ι`, then `q ∘ s` is `some ∘ q'` for an embedding `q' : κ ↪ α`. -/
theorem exists_apply_eq_some_of_ne_none {κ : Type*} {s : κ → ι} (hs : Injective s)
    (h : ∀ j, q (s j) ≠ none) : ∃ q' : κ ↪ α, ∀ j, q (s j) = some (q' j) :=
  ⟨⟨fun j ↦ (q (s j)).get (Option.isSome_iff_ne_none.2 (h j)), fun a b hab ↦
    hs <| q.injective (by simpa only [Option.some_get] using congrArg some hab)⟩,
    fun j ↦ (Option.some_get _).symm⟩

/-- An embedding `q : ι ↪ Option α` that never takes the value `none` is `q'.trans Embedding.some`
for an embedding `q' : ι ↪ α`. -/
theorem exists_eq_trans_some_of_ne_none (h : ∀ k, q k ≠ none) :
    ∃ q' : ι ↪ α, q = q'.trans Function.Embedding.some := by
  obtain ⟨q', hq'⟩ := q.exists_apply_eq_some_of_ne_none Function.injective_id h
  exact ⟨q', Function.Embedding.ext fun j ↦ by simpa using hq' j⟩

/-- The embedding `some` followed by `e.optionMap` is `e` followed by `some`. -/
@[simp]
theorem some_trans_optionMap {β : Type*} (e : α ↪ β) :
    Function.Embedding.some.trans e.optionMap = e.trans Function.Embedding.some :=
  ext fun _ ↦ rfl

/-- The value `none` is not taken by an embedding followed by `some`. -/
theorem none_notMem_range_trans_some (e : ι ↪ α) :
    none ∉ Set.range (e.trans Function.Embedding.some) :=
  fun ⟨_, h⟩ ↦ Option.some_ne_none _ h

/-- The embedding `Fin (n + 1) ↪ Option α` that takes the value `some (t i)` at the index
`i.castSucc` and the value `none` at the last index. -/
def snocNone {n : ℕ} (t : Fin n ↪ α) : Fin (n + 1) ↪ Option α :=
  Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some

/-- The definition of `snocNone`. -/
theorem snocNone_def {n : ℕ} (t : Fin n ↪ α) :
    t.snocNone =
      Fin.Embedding.snoc (t.trans Function.Embedding.some) t.none_notMem_range_trans_some :=
  (rfl)

/-- At the index `i.castSucc`, `t.snocNone` takes the value `some (t i)`. -/
@[simp]
theorem snocNone_castSucc {n : ℕ} (t : Fin n ↪ α) (i : Fin n) :
    t.snocNone i.castSucc = some (t i) := by
  rw [snocNone_def, Fin.Embedding.snoc_castSucc, trans_apply, some_apply]

/-- At the last index, `t.snocNone` takes the value `none`. -/
@[simp]
theorem snocNone_last {n : ℕ} (t : Fin n ↪ α) : t.snocNone (Fin.last n) = none := by
  rw [snocNone_def, Fin.Embedding.snoc_last]

section Three

variable (t : Fin 3 ↪ α)

/-- The value of `t.snocNone` at `0` is `some (t 0)`. -/
@[simp]
theorem snocNone_zero : t.snocNone 0 = some (t 0) :=
  t.snocNone_castSucc 0

/-- The value of `t.snocNone` at `1` is `some (t 1)`. -/
@[simp]
theorem snocNone_one : t.snocNone 1 = some (t 1) :=
  t.snocNone_castSucc 1

/-- The value of `t.snocNone` at `2` is `some (t 2)`. -/
@[simp]
theorem snocNone_two : t.snocNone 2 = some (t 2) :=
  t.snocNone_castSucc 2

/-- The value of `t.snocNone` at `3` is `none`. -/
@[simp]
theorem snocNone_three : t.snocNone 3 = none :=
  t.snocNone_last

end Three

/-- If an embedding `q : ι ↪ β` takes at most one value outside `p`, then the map that sends `k`
to `some (q k)` where `p (q k)` holds and to `none` elsewhere is an embedding
`ι ↪ Option {b // p b}`. -/
theorem exists_option_subtype {β : Type*} (q : ι ↪ β) (p : β → Prop) [DecidablePred p]
    (h : ∀ k l, ¬p (q k) → ¬p (q l) → k = l) :
    ∃ q' : ι ↪ Option {b // p b}, ∀ k, q' k = if hk : p (q k) then some ⟨q k, hk⟩ else none :=
  ⟨⟨fun k ↦ if hk : p (q k) then some ⟨q k, hk⟩ else none, fun k l hkl ↦ by
    by_cases hk : p (q k) <;> by_cases hl : p (q l) <;>
      simp only [hk, hl, ↓reduceDIte, reduceCtorEq, Option.some.injEq, Subtype.ext_iff,
        EmbeddingLike.apply_eq_iff_eq] at hkl
    · exact hkl
    · exact h k l hk hl⟩, fun k ↦ congrFun (coeFn_mk _ _) k⟩

end Function.Embedding

end
