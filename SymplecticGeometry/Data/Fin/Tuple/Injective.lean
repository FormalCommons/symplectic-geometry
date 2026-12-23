/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Function
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Injectivity of short tuples

A triple `f : Fin 3 → α` is injective exactly when its three entries are pairwise distinct
(`Fin.injective_three_iff`), and a quadruple `f : Fin 4 → α` exactly when its four entries are
pairwise distinct (`Fin.injective_four_iff`). A quadruple is injective on the complement of the
last index exactly when its first three entries are pairwise distinct
(`Fin.injOn_compl_singleton_three_iff`). If at most one other value of a quadruple equals its
value at `k`, then either three of its values are pairwise distinct, or its three values away from
`k` are equal, or its values form two pairs (`Fin.exists_ne_or_eq_or_two_pairs`). The first and the
last of these are the forms in which
the hypothesis of Tau Ceti's `OnePoint.crossRatio_bijective` and of the extended cross ratio arise
from an injective triple. Precomposing a quadruple `f` with `Equiv.swap 0 2` exchanges its first
and third entries, giving `![f 2, f 1, f 0, f 3]` (`Fin.comp_swap_zero_two`); for an embedding
`q : Fin 4 ↪ α`, `simp` brings the coercion of `(Equiv.swap 0 2).toEmbedding.trans q` to this
form.

Extending an embedding `t : Fin 3 ↪ α` by a value `a` outside its range gives the quadruple
`![t 0, t 1, t 2, a]` (`Fin.Embedding.coe_snoc_three`), as an explicit vector rather than the
`Fin.snoc` of Mathlib's `Fin.Embedding.coe_snoc`. The restriction `Fin.Embedding.init x` of an
embedding `x : Fin (n + 1) ↪ α` to the first `n` indices takes at `i` the value of `x` at
`i.castSucc` (`Fin.Embedding.init_apply`). The last value of `x` lies outside the range of that
restriction (`Fin.Embedding.last_notMem_range_init`), and extending that restriction by it gives
`x` back (`Fin.Embedding.snoc_init_self`, the embedding form of Mathlib's `Fin.snoc_init_self`).

An injective map `f : Fin n → α` with `2 < n` takes, at some index, a value different from any two
given points (`Function.Injective.exists_apply_ne_and_ne`), since its image has `n` elements.
-/

public section

/-- An injective map from `Fin n` with `2 < n` takes, at some index, a value different from any
two given points. -/
theorem Function.Injective.exists_apply_ne_and_ne {α : Type*} {n : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) (hn : 2 < n) (a b : α) : ∃ i, f i ≠ a ∧ f i ≠ b := by
  classical
  by_contra! h
  have hsub : Finset.univ.image f ⊆ {a, b} := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    by_cases e : f i = a
    · simp [e]
    · simp [h i e]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hcard
  omega

namespace Fin

variable {α : Type*}

/-- A triple is injective exactly when its three entries are pairwise distinct. -/
theorem injective_three_iff {f : Fin 3 → α} :
    Function.Injective f ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
  refine ⟨fun h ↦ ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩, ?_⟩
  rintro ⟨h01, h02, h12⟩ m n hmn
  fin_cases m <;> fin_cases n <;> simp_all [eq_comm]

/-- A quadruple is injective exactly when its four entries are pairwise distinct. -/
theorem injective_four_iff {f : Fin 4 → α} :
    Function.Injective f ↔
      f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 2 ≠ f 3 := by
  refine ⟨fun h ↦ ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide),
    h.ne (by decide), h.ne (by decide)⟩, ?_⟩
  rintro ⟨h01, h02, h03, h12, h13, h23⟩ m n hmn
  fin_cases m <;> fin_cases n <;> simp_all [eq_comm]

/-- A quadruple is injective away from its last entry exactly when its first three entries are
pairwise distinct. -/
theorem injOn_compl_singleton_three_iff {f : Fin 4 → α} :
    Set.InjOn f {3}ᶜ ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
  refine ⟨fun h ↦ ⟨h.ne (by decide) (by decide) (by decide), h.ne (by decide) (by decide)
    (by decide), h.ne (by decide) (by decide) (by decide)⟩, ?_⟩
  rintro ⟨h01, h02, h12⟩ m hm n hn hmn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hm hn
  fin_cases m <;> fin_cases n <;> simp_all [eq_comm]

/-- A case split on four values `f i`, of which at most one other equals the value at `k`: either
the three values away from some index are pairwise distinct, or the three values away from `k`
are equal, or the values form two pairs, in that `f i = f j` exactly when `i` and `j` both lie in
a set `s` of two indices or both lie outside it. -/
theorem exists_ne_or_eq_or_two_pairs (f : Fin 4 → α) (k : Fin 4)
    (hk : ∀ i j, i ≠ k → j ≠ k → i ≠ j → f i = f k → f j ≠ f k) :
    (∃ l, ∀ i j, i ≠ l → j ≠ l → i ≠ j → f i ≠ f j) ∨ (∀ i j, i ≠ k → j ≠ k → f i = f j) ∨
      ∃ s : Finset (Fin 4), s.card = 2 ∧ ∀ i j, f i = f j ↔ (i ∈ s ↔ j ∈ s) := by
  -- The case `k = 3`, to which `Equiv.swap k 3` brings the general one.
  have key (n : Fin 4 → α) (hu : ∀ i j, i ≠ 3 → j ≠ 3 → i ≠ j → n i = n 3 → n j ≠ n 3) :
      (∃ l, ∀ i j, i ≠ l → j ≠ l → i ≠ j → n i ≠ n j) ∨ (∀ i j, i ≠ 3 → j ≠ 3 → n i = n j) ∨
        ∃ a b, a ≠ b ∧ ∀ i j, n i = n j ↔
          (i ∈ ({a, b} : Finset (Fin 4)) ↔ j ∈ ({a, b} : Finset (Fin 4))) := by
    by_cases h01 : n 0 = n 1 <;> by_cases h02 : n 0 = n 2 <;> by_cases h12 : n 1 = n 2
    · exact .inr <| .inl fun i j hi hj ↦ by clear hu; fin_cases i <;> fin_cases j <;> grind
    · exact absurd (h01.symm.trans h02) h12
    · exact absurd (h01.trans h12) h02
    · by_cases h23 : n 2 = n 3
      · exact .inr <| .inr ⟨0, 1, by decide, fun i j ↦ by
          clear hu; fin_cases i <;> fin_cases j <;> grind⟩
      by_cases h03 : n 0 = n 3
      · exact (hu 0 1 (by decide) (by decide) (by decide) h03 (h01 ▸ h03)).elim
      exact .inl ⟨1, fun i j hi hj hij ↦ by
        clear hu; fin_cases i <;> fin_cases j <;> grind⟩
    · exact absurd (h02.trans h12.symm) h01
    · by_cases h13 : n 1 = n 3
      · exact .inr <| .inr ⟨0, 2, by decide, fun i j ↦ by
          clear hu; fin_cases i <;> fin_cases j <;> grind⟩
      by_cases h03 : n 0 = n 3
      · exact (hu 0 2 (by decide) (by decide) (by decide) h03 (h02 ▸ h03)).elim
      exact .inl ⟨2, fun i j hi hj hij ↦ by
        clear hu; fin_cases i <;> fin_cases j <;> grind⟩
    · by_cases h03 : n 0 = n 3
      · exact .inr <| .inr ⟨1, 2, by decide, fun i j ↦ by
          clear hu; fin_cases i <;> fin_cases j <;> grind⟩
      by_cases h13 : n 1 = n 3
      · exact (hu 1 2 (by decide) (by decide) (by decide) h13 (h12 ▸ h13)).elim
      exact .inl ⟨1, fun i j hi hj hij ↦ by
        clear hu; fin_cases i <;> fin_cases j <;> grind⟩
    · exact .inl ⟨3, fun i j hi hj hij ↦ by
        clear hu; fin_cases i <;> fin_cases j <;> grind⟩
  set σ := Equiv.swap k 3
  have hσ (i : Fin 4) : σ i = 3 ↔ i = k := by simp [σ, Equiv.swap_apply_eq_iff]
  have hσ' (i : Fin 4) : σ i = k ↔ i = 3 := by simp [σ, Equiv.swap_apply_eq_iff]
  rcases key (f ∘ σ) fun i j hi hj hij hi' hj' ↦ hk (σ i) (σ j) (by rwa [Ne, hσ'])
      (by rwa [Ne, hσ']) (σ.injective.ne hij) (by simpa [σ] using hi')
      (by simpa [σ] using hj') with ⟨l, hl⟩ | h | ⟨a, b, hab, h⟩
  · refine .inl ⟨σ l, fun i j hi hj hij e ↦ ?_⟩
    refine hl (σ i) (σ j) ?_ ?_ (σ.injective.ne hij) (by simpa [σ] using e)
    · exact fun h ↦ hi (by rw [← h]; simp [σ])
    · exact fun h ↦ hj (by rw [← h]; simp [σ])
  · refine .inr <| .inl fun i j hi hj ↦ ?_
    simpa [σ] using h (σ i) (σ j) (by rwa [Ne, hσ]) (by rwa [Ne, hσ])
  · refine .inr <| .inr ⟨{σ a, σ b}, Finset.card_pair (σ.injective.ne hab), fun i j ↦ ?_⟩
    have := h (σ i) (σ j)
    simp only [Function.comp_apply, σ, Equiv.swap_apply_self, Finset.mem_insert,
      Finset.mem_singleton] at this ⊢
    rw [this]
    simp only [← Equiv.swap_apply_eq_iff]

/-- Precomposing a quadruple with the transposition of its first and third indices exchanges its
first and third entries. -/
@[simp]
theorem comp_swap_zero_two (f : Fin 4 → α) :
    f ∘ Equiv.swap (0 : Fin 4) 2 = ![f 2, f 1, f 0, f 3] := by
  ext k
  fin_cases k <;> simp [Equiv.swap_apply_of_ne_of_ne]

namespace Embedding

/-- Extending an embedding of `Fin 3` by a value outside its range gives the quadruple of its three
entries followed by that value. -/
theorem coe_snoc_three (t : Fin 3 ↪ α) {a : α} (ha : a ∉ Set.range t) :
    ⇑(snoc t ha) = ![t 0, t 1, t 2, a] := by
  ext k : 1
  fin_cases k
  exacts [snoc_castSucc (i := 0), snoc_castSucc (i := 1), snoc_castSucc (i := 2), snoc_last]

/-- The restriction of an embedding of `Fin (n + 1)` to the first `n` indices takes at `i` the
value of the embedding at `i.castSucc`. -/
@[simp]
theorem init_apply {n : ℕ} (x : Fin (n + 1) ↪ α) (i : Fin n) : init x i = x i.castSucc :=
  rfl

/-- The last value of an embedding of `Fin (n + 1)` is not a value of its restriction to the
first `n` indices. -/
theorem last_notMem_range_init {n : ℕ} (x : Fin (n + 1) ↪ α) :
    x (last n) ∉ Set.range (init x) := by
  rintro ⟨k, hk⟩
  exact (castSucc_lt_last k).ne (x.injective hk)

/-- Extending the restriction of an embedding of `Fin (n + 1)` to the first `n` indices by its
last value gives the embedding back. -/
theorem snoc_init_self {n : ℕ} (x : Fin (n + 1) ↪ α) :
    snoc (init x) (last_notMem_range_init x) = x :=
  DFunLike.ext' (Fin.snoc_init_self _)

end Embedding

end Fin

end
