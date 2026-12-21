/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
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
* `Finset.sum_subtype_card_insert_map_succAboveEmb`, `Finset.sum_subtype_card_map_succAboveEmb`:
  sums over the sets of a given number of positions of `Fin (n + 1)` that contain `k`, or do not,
  as sums over sets of positions of `Fin n`.
* `Finset.sum_filter_subtype_card_insert_map_succAboveEmb`,
  `Finset.sum_filter_subtype_card_map_succAboveEmb`: the same, for a summand that may use the
  number of positions of its set.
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

/-- A sum over the sets of `p + 1` positions of `Fin (n + 1)` that contain `k`, of a summand that
may use the number of positions, is a sum over the sets of `p` positions of `Fin n`, with `k`
inserted along `k.succAbove`. -/
theorem sum_filter_subtype_card_insert_map_succAboveEmb {M : Type*} [AddCommMonoid M] {p : ℕ}
    (k : Fin (n + 1)) (g : {c : Finset (Fin (n + 1)) // #c = p + 1} → M) :
    ∑ c : {c : Finset (Fin n) // #c = p}, g ⟨insert k (c.val.map k.succAboveEmb),
        (card_insert_map_succAboveEmb c.val k).trans (congrArg (· + 1) c.property)⟩ =
      ∑ c : {c : Finset (Fin (n + 1)) // #c = p + 1} with k ∈ c.val, g c := by
  refine sum_bij (fun c _ ↦ ⟨_, (card_insert_map_succAboveEmb c.val k).trans
      (congrArg (· + 1) c.property)⟩)
    (fun c _ ↦ by simp) (fun c _ d _ e ↦ Subtype.ext ?_) (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  · exact insert_map_succAboveEmb_injective k (congrArg Subtype.val e)
  · have e := insert_map_preimage_succAbove c.val (mem_filter.1 hc).2
    have hcard := card_insert_map_succAboveEmb
      (c.val.preimage k.succAbove Fin.succAbove_right_injective.injOn) k
    rw [e, c.property] at hcard
    exact ⟨⟨c.val.preimage k.succAbove Fin.succAbove_right_injective.injOn,
      (Nat.succ_injective hcard).symm⟩, mem_univ _, Subtype.ext e⟩

/-- A sum over the sets of `p + 1` positions of `Fin (n + 1)` that contain `k` is a sum over the
sets of `p` positions of `Fin n`, with `k` inserted along `k.succAbove`. -/
theorem sum_subtype_card_insert_map_succAboveEmb {M : Type*} [AddCommMonoid M] {p : ℕ}
    (k : Fin (n + 1)) (g : Finset (Fin (n + 1)) → M) :
    ∑ c : {c : Finset (Fin n) // #c = p}, g (insert k (c.val.map k.succAboveEmb)) =
      ∑ c : {c : Finset (Fin (n + 1)) // #c = p + 1}, if k ∈ c.val then g c.val else 0 := by
  rw [← sum_filter]
  exact sum_filter_subtype_card_insert_map_succAboveEmb k (g ·.val)

/-- A sum over the sets of `p` positions of `Fin (n + 1)` that do not contain `k`, of a summand
that may use the number of positions, is a sum over the sets of `p` positions of `Fin n`, moved
along `k.succAbove`. -/
theorem sum_filter_subtype_card_map_succAboveEmb {M : Type*} [AddCommMonoid M] {p : ℕ}
    (k : Fin (n + 1)) (g : {c : Finset (Fin (n + 1)) // #c = p} → M) :
    ∑ c : {c : Finset (Fin n) // #c = p},
        g ⟨c.val.map k.succAboveEmb, (card_map _).trans c.property⟩ =
      ∑ c : {c : Finset (Fin (n + 1)) // #c = p} with k ∉ c.val, g c := by
  refine sum_bij (fun c _ ↦ ⟨c.val.map k.succAboveEmb, (card_map _).trans c.property⟩)
    (fun c _ ↦ by simp) (fun c _ d _ e ↦ Subtype.ext ?_) (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  · exact map_injective _ (congrArg Subtype.val e)
  · have hk : k ∉ c.val := (mem_filter.1 hc).2
    exact ⟨⟨_, (card_preimage_succAbove c.val hk).trans c.property⟩, mem_univ _,
      Subtype.ext (map_preimage_succAbove c.val hk)⟩

/-- A sum over the sets of `p` positions of `Fin (n + 1)` that do not contain `k` is a sum over
the sets of `p` positions of `Fin n`, moved along `k.succAbove`. -/
theorem sum_subtype_card_map_succAboveEmb {M : Type*} [AddCommMonoid M] {p : ℕ}
    (k : Fin (n + 1)) (g : Finset (Fin (n + 1)) → M) :
    ∑ c : {c : Finset (Fin n) // #c = p}, g (c.val.map k.succAboveEmb) =
      ∑ c : {c : Finset (Fin (n + 1)) // #c = p}, if k ∈ c.val then 0 else g c.val := by
  rw [sum_filter_subtype_card_map_succAboveEmb k (g ·.val), sum_filter]
  exact sum_congr rfl fun _ _ ↦ ite_not _ _ _

end Finset

end
