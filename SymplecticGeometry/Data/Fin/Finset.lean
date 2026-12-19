/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs
import SymplecticGeometry.Data.Finset.Preimage

/-!
# Moving sets of positions of `Fin`

Sets of positions of `Fin n` under two reindexings: the transposition of two adjacent positions,
and the insertion of a new position `k : Fin (n + 1)` along `k.succAbove`.

## Main results

* `Fin.strictMonoOn_swap_castSucc_succ`: the transposition of `k.castSucc` and `k.succ` is
  increasing on every set that does not contain both.
* `Finset.compl_insert_map_succAboveEmb`, `Finset.compl_map_succAboveEmb`: the complement of a set
  moved along `k.succAbove`, with or without `k` inserted.
* `Finset.card_filter_lt_succAbove_map_succAboveEmb`: moving along `k.succAbove` keeps the number
  of positions below a moved position.
* `Finset.insert_map_preimage_succAbove`, `Finset.map_preimage_succAbove`: every set of positions
  of `Fin (n + 1)` is its preimage along `k.succAbove`, moved back, with `k` inserted if it
  contains `k`.
* `Finset.insert_map_succAboveEmb_injective`: inserting `k` along `k.succAbove` is injective.
* `Finset.preimage_succAbove_map_succAboveEmb`: a set moved along `k.succAbove` has the set as
  its preimage along `k.succAbove`.
* `Finset.card_preimage_succAbove`: the preimage along `k.succAbove` of a set that does not
  contain `k` has as many positions.
-/

public section

open Equiv

/-- The transposition of two adjacent positions `k.castSucc` and `k.succ` is increasing on every
set that does not contain both of them. -/
theorem Fin.strictMonoOn_swap_castSucc_succ {n : ℕ} {k : Fin n} {t : Set (Fin (n + 1))}
    (ht : ¬(k.castSucc ∈ t ∧ k.succ ∈ t)) : StrictMonoOn (swap k.castSucc k.succ) t := by
  intro a ha b hb hab
  have h₁ : ¬(a = k.castSucc ∧ b = k.succ) := by rintro ⟨rfl, rfl⟩; exact ht ⟨ha, hb⟩
  have h₂ : ¬(a = k.succ ∧ b = k.castSucc) := by rintro ⟨rfl, rfl⟩; exact ht ⟨hb, ha⟩
  rw [swap_apply_def, swap_apply_def]
  simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h₁ h₂ hab ⊢
  split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ]) <;> omega

namespace Finset

variable {n : ℕ}

/-- Inserting the position `k` into `s`, along `k.succAbove`, gives one more position. -/
theorem card_insert_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    #(insert k (s.map k.succAboveEmb)) = #s + 1 := by
  rw [card_insert_of_notMem (by simp [Fin.succAbove_ne]), card_map]

/-- Inserting the position `k` into sets of positions, along `k.succAbove`, is injective. -/
theorem insert_map_succAboveEmb_injective (k : Fin (n + 1)) :
    Function.Injective fun s : Finset (Fin n) ↦ insert k (s.map k.succAboveEmb) := by
  intro s t h
  ext x
  simpa [Fin.succAbove_ne] using congrArg (k.succAbove x ∈ ·) h

/-- The complement of `s` moved along `k.succAbove`, with the position `k` inserted, is the
complement of `s`, moved along `k.succAbove`. -/
theorem compl_insert_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    (insert k (s.map k.succAboveEmb))ᶜ = sᶜ.map k.succAboveEmb := by
  ext x
  rcases k.eq_self_or_eq_succAbove x with rfl | ⟨y, rfl⟩ <;> simp [Fin.succAbove_ne]

/-- The complement of `s` moved along `k.succAbove` is the complement of `s`, moved along
`k.succAbove`, with the position `k` inserted. -/
@[simp]
theorem compl_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    (s.map k.succAboveEmb)ᶜ = insert k (sᶜ.map k.succAboveEmb) := by
  rw [← compl_compl (insert k _), compl_insert_map_succAboveEmb, compl_compl]

/-- Moving a set `t` of positions along `k.succAbove` keeps the number of its positions below
each moved position. -/
@[simp]
theorem card_filter_lt_succAbove_map_succAboveEmb (t : Finset (Fin n)) (k : Fin (n + 1))
    (a : Fin n) : #{b ∈ t.map k.succAboveEmb | b < k.succAbove a} = #{b ∈ t | b < a} := by
  simp [filter_map, Function.comp_def, (Fin.strictMono_succAbove k).lt_iff_lt]

/-- Moving `s` along `k.succAbove` and taking the preimage along `k.succAbove` gives back `s`. -/
@[simp]
theorem preimage_succAbove_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    (s.map k.succAboveEmb).preimage k.succAbove (Fin.succAbove_right_injective.injOn) = s := by
  simpa only [Fin.coe_succAboveEmb] using preimage_map k.succAboveEmb s

/-- A set `s` of positions of `Fin (n + 1)` that contains `k` is its preimage along
`k.succAbove`, moved back along `k.succAbove`, with the position `k` inserted. -/
theorem insert_map_preimage_succAbove (s : Finset (Fin (n + 1))) {k : Fin (n + 1)}
    (hk : k ∈ s) :
    insert k ((s.preimage k.succAbove (Fin.succAbove_right_injective.injOn)).map
      k.succAboveEmb) = s := by
  ext x
  rcases k.eq_self_or_eq_succAbove x with rfl | ⟨y, rfl⟩ <;> simp [hk, Fin.succAbove_ne]

/-- A set `s` of positions of `Fin (n + 1)` that does not contain `k` is its preimage along
`k.succAbove`, moved back along `k.succAbove`. -/
theorem map_preimage_succAbove (s : Finset (Fin (n + 1))) {k : Fin (n + 1)} (hk : k ∉ s) :
    (s.preimage k.succAbove (Fin.succAbove_right_injective.injOn)).map k.succAboveEmb = s :=
  map_preimage_of_subset_range fun x hx ↦ by simpa using ne_of_mem_of_not_mem hx hk

/-- The preimage along `k.succAbove` of a set `s` of positions of `Fin (n + 1)` that does not
contain `k` has as many positions as `s`. -/
theorem card_preimage_succAbove (s : Finset (Fin (n + 1))) {k : Fin (n + 1)} (hk : k ∉ s) :
    #(s.preimage k.succAbove (Fin.succAbove_right_injective.injOn)) = #s :=
  card_preimage_of_subset_range _ fun x hx ↦ by simpa using ne_of_mem_of_not_mem hx hk

end Finset

end
