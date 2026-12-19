/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.GroupTheory.Perm.Shuffle

/-!
# Signs of shuffle permutations

For a set `s` of positions in `Fin n`, Tau Ceti's `Finset.shufflePerm s` lists the positions of
`s` and then those of `sᶜ`, both in increasing order. Read as a `(#s, #sᶜ)`-shuffle, its sign is
the Eilenberg–Zilber sign `(-1) ^ N`, where `N` counts the pairs `b < a` with `a ∈ s` and
`b ∉ s`; this is the sign that Tau Ceti's `SSet.shuffleChain` gives to the lattice path whose
steps in the first factor are the positions of `s`. This file computes how the sign changes when
two adjacent positions, one in `s` and one not, are exchanged, and when a position is inserted.

## Main results

* `Finset.sign_shufflePerm`: the sign of `s.shufflePerm` as a product over `a ∈ s` of
  `(-1) ^ #{b ∈ sᶜ | b < a}`, from Tau Ceti's `Finset.koszulSign_shufflePerm`.
* `Finset.shufflePerm_map`: for a permutation `e` that is increasing on `s` and on `sᶜ`, the
  shuffle permutation of the image of `s` is `e * s.shufflePerm`.
* `Finset.sign_shufflePerm_map_swap`: exchanging two adjacent positions, exactly one of which is
  in `s`, changes the sign.
* `Finset.sign_shufflePerm_insert_map_succAboveEmb`,
  `Finset.sign_shufflePerm_map_succAboveEmb`: inserting a position `k` into `s`, or into its
  complement, multiplies the sign by `-1` for each position of the other set on the side of `k`
  that it passes.
* `Finset.insert_map_preimage_succAbove`, `Finset.map_preimage_succAbove`: every set of positions
  of `Fin (n + 1)` arises in this way from its preimage along `k.succAbove`.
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

/-- The increasing enumeration of the image of `s` along an embedding `e` that is increasing on
`s` is the image of the increasing enumeration of `s`. -/
theorem orderEmbOfFin_map_of_strictMonoOn {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {e : α ↪ β} (he : StrictMonoOn e s) {k : ℕ} (h : #(s.map e) = k)
    (i : Fin k) :
    (s.map e).orderEmbOfFin h i = e (s.orderEmbOfFin (by rwa [card_map] at h) i) := by
  refine (congrFun (orderEmbOfFin_unique h (f := fun i ↦ e (s.orderEmbOfFin _ i))
    (fun i ↦ mem_map_of_mem _ (orderEmbOfFin_mem ..)) fun i j hij ↦ ?_) i).symm
  exact he (orderEmbOfFin_mem ..) (orderEmbOfFin_mem ..) ((orderEmbOfFin _ _).strictMono hij)

variable {n : ℕ}

/-- The sign of the shuffle permutation of `s` is `(-1) ^ N`, where `N` counts the pairs `b < a`
with `a ∈ s` and `b ∉ s`, written as a product over `a ∈ s`. -/
theorem sign_shufflePerm (s : Finset (Fin n)) :
    Perm.sign s.shufflePerm = ∏ a ∈ s, (-1 : ℤˣ) ^ #{b ∈ sᶜ | b < a} := by
  rw [← s.shufflePerm.koszulSign_eq_sign (d := fun _ ↦ (1 : ℤ)) (fun _ ↦ by simp),
    koszulSign_shufflePerm]
  simp

/-- If a permutation `e` is increasing on `s` and on its complement, then the shuffle permutation
of the image of `s` is `e * s.shufflePerm`. -/
theorem shufflePerm_map (s : Finset (Fin n)) {e : Perm (Fin n)} (he : StrictMonoOn e s)
    (he' : StrictMonoOn e (sᶜ : Finset (Fin n))) :
    (s.map e.toEmbedding).shufflePerm = e * s.shufflePerm := by
  have hc : (s.map e.toEmbedding)ᶜ = sᶜ.map e.toEmbedding := by
    ext; simp
  ext k
  rw [Perm.mul_apply]
  by_cases hk : (k : ℕ) < #s
  · rw [shufflePerm_apply_of_lt _ (by rwa [card_map]), shufflePerm_apply_of_lt _ hk,
      orderEmbOfFin_map_of_strictMonoOn (e := e.toEmbedding) he]
    rfl
  · rw [not_lt] at hk
    rw [shufflePerm_apply_of_le _ (by rwa [card_map]), shufflePerm_apply_of_le _ hk]
    have hcast {m : ℕ} (h : #sᶜ = m) (i : Fin m) :
        sᶜ.orderEmbOfFin h i = sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i) := by
      subst h; rfl
    have key (t : Finset (Fin n)) (ht : t = sᶜ.map e.toEmbedding) {m : ℕ} (h : #t = m)
        (i : Fin m) :
        t.orderEmbOfFin h i = e (sᶜ.orderEmbOfFin rfl (Fin.cast (by simp_all) i)) := by
      subst ht
      rw [orderEmbOfFin_map_of_strictMonoOn (e := e.toEmbedding) he' h, hcast]
      rfl
    rw [key _ hc]
    simp [card_map]

/-- Exchanging two adjacent positions `k.castSucc` and `k.succ`, exactly one of which lies in
`s`, changes the sign of the shuffle permutation. -/
theorem sign_shufflePerm_map_swap (s : Finset (Fin (n + 1))) {k : Fin n}
    (hk : k.castSucc ∈ s ↔ k.succ ∉ s) :
    Perm.sign (s.map (swap k.castSucc k.succ).toEmbedding).shufflePerm =
      -Perm.sign s.shufflePerm := by
  rw [shufflePerm_map _ (Fin.strictMonoOn_swap_castSucc_succ fun h ↦ hk.1 h.1 h.2)
    (Fin.strictMonoOn_swap_castSucc_succ fun h ↦ by simp_all), Perm.sign_mul,
    Perm.sign_swap (Fin.castSucc_lt_succ : k.castSucc < k.succ).ne, neg_one_mul]

/-- Inserting the position `k` into `s`, along `k.succAbove`, gives one more position. -/
theorem card_insert_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    #(insert k (s.map k.succAboveEmb)) = #s + 1 := by
  rw [card_insert_of_notMem (by simp [Fin.succAbove_ne]), card_map]

/-- The complement of `s` with the position `k` inserted is the complement of `s`, moved along
`k.succAbove`. -/
theorem compl_insert_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    (insert k (s.map k.succAboveEmb))ᶜ = sᶜ.map k.succAboveEmb := by
  ext x
  rcases k.eq_self_or_eq_succAbove x with rfl | ⟨y, rfl⟩ <;> simp [Fin.succAbove_ne]

/-- The complement of `s` moved along `k.succAbove` is the complement of `s`, moved along
`k.succAbove`, with the position `k` inserted. -/
theorem compl_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    (s.map k.succAboveEmb)ᶜ = insert k (sᶜ.map k.succAboveEmb) := by
  rw [← compl_compl (insert k _), compl_insert_map_succAboveEmb, compl_compl]

/-- Moving a set `t` of positions along `k.succAbove` keeps the number of its positions below
each moved position. -/
theorem card_filter_lt_succAboveEmb_map_succAboveEmb (t : Finset (Fin n)) (k : Fin (n + 1))
    (a : Fin n) : #{b ∈ t.map k.succAboveEmb | b < k.succAboveEmb a} = #{b ∈ t | b < a} := by
  simp [filter_map, Function.comp_def, (Fin.strictMono_succAbove k).lt_iff_lt]

/-- Inserting the position `k` into `s` multiplies the sign of the shuffle permutation by `-1`
for each position `b < k` of the complement of `s`. -/
theorem sign_shufflePerm_insert_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    Perm.sign (insert k (s.map k.succAboveEmb)).shufflePerm =
      (-1) ^ #{b ∈ sᶜ | b.castSucc < k} * Perm.sign s.shufflePerm := by
  have h : #{b ∈ sᶜ.map k.succAboveEmb | b < k} = #{b ∈ sᶜ | b.castSucc < k} := by
    simp [filter_map, Function.comp_def]
  rw [sign_shufflePerm, sign_shufflePerm, compl_insert_map_succAboveEmb,
    prod_insert (by simp [Fin.succAbove_ne]), h, prod_map]
  simp only [card_filter_lt_succAboveEmb_map_succAboveEmb]

/-- Inserting the position `k` into the complement of `s` multiplies the sign of the shuffle
permutation by `-1` for each position `a ≥ k` of `s`. -/
theorem sign_shufflePerm_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    Perm.sign (s.map k.succAboveEmb).shufflePerm =
      (-1) ^ #{a ∈ s | k ≤ a.castSucc} * Perm.sign s.shufflePerm := by
  rw [sign_shufflePerm, sign_shufflePerm, compl_map_succAboveEmb, ← prod_const, prod_filter,
    ← prod_mul_distrib, prod_map]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [filter_insert]
  by_cases h : k ≤ a.castSucc
  · rw [ite_eq_left (show k < k.succAboveEmb a from (Fin.lt_succAbove_iff_le_castSucc ..).2 h),
      ite_eq_left h, card_insert_of_notMem (by simp [Fin.succAbove_ne]),
      card_filter_lt_succAboveEmb_map_succAboveEmb, pow_succ, mul_comm]
  · rw [ite_eq_right (show ¬k < k.succAboveEmb a from mt (Fin.lt_succAbove_iff_le_castSucc ..).1 h),
      ite_eq_right h, card_filter_lt_succAboveEmb_map_succAboveEmb, one_mul]

/-- A set `s` of positions of `Fin (n + 1)` that contains `k` is its preimage along
`k.succAbove` with the position `k` inserted. -/
theorem insert_map_preimage_succAbove (s : Finset (Fin (n + 1))) {k : Fin (n + 1)}
    (hk : k ∈ s) :
    insert k ((s.preimage k.succAbove (Fin.succAbove_right_injective.injOn)).map
      k.succAboveEmb) = s := by
  ext x
  rcases k.eq_self_or_eq_succAbove x with rfl | ⟨y, rfl⟩ <;> simp [hk, Fin.succAbove_ne]

/-- A set `s` of positions of `Fin (n + 1)` that does not contain `k` is its preimage along
`k.succAbove`, moved back along `k.succAbove`. -/
theorem map_preimage_succAbove (s : Finset (Fin (n + 1))) {k : Fin (n + 1)} (hk : k ∉ s) :
    (s.preimage k.succAbove (Fin.succAbove_right_injective.injOn)).map k.succAboveEmb = s := by
  ext x
  rcases k.eq_self_or_eq_succAbove x with rfl | ⟨y, rfl⟩ <;> simp [hk]

end Finset
