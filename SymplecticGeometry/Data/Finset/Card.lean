/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

/-!
# Supplements to `Mathlib/Data/Finset/Card.lean`

## Main results

* `Set.InjOn.card_filter_eq_le_two`: a function that is injective off one point takes each value
  at most twice on a finset. Off that point the fibre has at most one element, by
  `Finset.card_le_one`.
* `Finset.card_filter_lt_le_card_filter_lt`, `Finset.card_filter_lt_lt_card_filter_lt`: in a
  linear order, the number `#{z ∈ u | z < x}` of elements of a finset `u` below `x` is monotone
  in `x`, and strictly so from an element of `u` to a larger point.
-/

public section

namespace Set

/-- A function that is injective off one point takes each value at most twice. -/
theorem InjOn.card_filter_eq_le_two {ι α : Type*} {f : ι → α} {i : ι} (hf : InjOn f {i}ᶜ)
    (s : Finset ι) (c : α) [DecidablePred (f · = c)] : (s.filter (f · = c)).card ≤ 2 := by
  classical
  refine (Finset.card_le_card (Finset.insert_erase_subset i _)).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_one.2 ?_)))
  intro m hm n hn
  simp only [Finset.mem_erase, Finset.mem_filter] at hm hn
  exact hf hm.1 hn.1 (hm.2.2.trans hn.2.2.symm)

end Set

namespace Finset

variable {γ : Type*} [LinearOrder γ]

/-- The number of elements of a finset `u` below `x` is monotone in `x`. -/
theorem card_filter_lt_le_card_filter_lt (u : Finset γ) {x x' : γ} (h : x ≤ x') :
    #{z ∈ u | z < x} ≤ #{z ∈ u | z < x'} :=
  card_le_card <| monotone_filter_right u fun _ _ hz => hz.trans_le h

/-- For `x ∈ u` and `x < x'`, fewer elements of `u` lie below `x` than below `x'`. -/
theorem card_filter_lt_lt_card_filter_lt {u : Finset γ} {x x' : γ} (hx : x ∈ u) (h : x < x') :
    #{z ∈ u | z < x} < #{z ∈ u | z < x'} :=
  card_lt_card <| (ssubset_iff_of_subset (monotone_filter_right u fun _ _ hz => hz.trans h)).mpr
    ⟨x, by simp [hx, h], by simp⟩

end Finset

end
