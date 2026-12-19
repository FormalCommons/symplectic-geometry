/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.GroupTheory.Perm.Shuffle
import SymplecticGeometry.Data.Fin.Finset
import SymplecticGeometry.Data.Finset.Sort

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
* `Finset.sign_shufflePerm_map_finCongr`: renaming the positions along `n = m` keeps the sign.
-/

public section

open Equiv

namespace Finset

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

/-- Inserting the position `k` into `s` multiplies the sign of the shuffle permutation by `-1`
for each position `b < k` of the complement of `s`. -/
theorem sign_shufflePerm_insert_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    Perm.sign (insert k (s.map k.succAboveEmb)).shufflePerm =
      (-1) ^ #{b ∈ sᶜ | b.castSucc < k} * Perm.sign s.shufflePerm := by
  have h : #{b ∈ sᶜ.map k.succAboveEmb | b < k} = #{b ∈ sᶜ | b.castSucc < k} := by
    simp [filter_map, Function.comp_def]
  rw [sign_shufflePerm, sign_shufflePerm, compl_insert_map_succAboveEmb,
    prod_insert (by simp [Fin.succAbove_ne]), h, prod_map]
  simp

/-- Inserting the position `k` into the complement of `s` multiplies the sign of the shuffle
permutation by `-1` for each position `a ≥ k` of `s`. -/
theorem sign_shufflePerm_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    Perm.sign (s.map k.succAboveEmb).shufflePerm =
      (-1) ^ #{a ∈ s | k ≤ a.castSucc} * Perm.sign s.shufflePerm := by
  rw [sign_shufflePerm, sign_shufflePerm, compl_map_succAboveEmb, ← prod_const, prod_filter,
    ← prod_mul_distrib, prod_map]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [Fin.coe_succAboveEmb, filter_insert]
  by_cases h : k ≤ a.castSucc
  · rw [ite_eq_left ((Fin.lt_succAbove_iff_le_castSucc ..).2 h), ite_eq_left h,
      card_insert_of_notMem (by simp [Fin.succAbove_ne]),
      card_filter_lt_succAbove_map_succAboveEmb, pow_succ, mul_comm]
  · rw [ite_eq_right (mt (Fin.lt_succAbove_iff_le_castSucc ..).1 h), ite_eq_right h,
      card_filter_lt_succAbove_map_succAboveEmb, one_mul]

/-- Renaming the positions along an equality `n = m` keeps the sign of the shuffle permutation. -/
theorem sign_shufflePerm_map_finCongr {m : ℕ} (s : Finset (Fin n)) (h : n = m) :
    Perm.sign (s.map (finCongr h).toEmbedding).shufflePerm = Perm.sign s.shufflePerm := by
  subst h
  simp

end Finset

end
