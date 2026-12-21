/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import TauCeti.Order.Interval.Set.Fin
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.SuccAbove

/-!
# Order embeddings of `Fin` onto faces of a simplex

The faces of the simplex `[0 … n]` that omit one vertex, or keep an initial or final segment, are
order embeddings into `Fin (n + 1)`. Mathlib has `Fin.succAboveOrderEmb` and
`Fin.castLEOrderEmb`, and Tau Ceti has `Fin.intervalOrderEmb`. This file adds a form of the first
whose source is indexed so that it composes with the others, and the identities between their
composites.

## Main definitions

* `Fin.omitOrderEmb n k h`: the order embedding `Fin (n - 1 + 1) ↪o Fin (n + 1)` onto
  `[0 … k̂ … n]`, for `k < n`.

## Main results

* `Fin.range_omitOrderEmb`: the range of `Fin.omitOrderEmb n k h` is the complement of `k`.
* `Fin.omitOrderEmb_trans_omitOrderEmb`: the simplicial identity for omitting two vertices.
* `Fin.omitOrderEmb_trans_castLEOrderEmb`: omitting a vertex of an initial segment.
* `Fin.intervalOrderEmb_trans_castLEOrderEmb`: a final segment of an initial segment is an
  initial segment of a final segment.
-/

public section

namespace Fin

/-- The order embedding `Fin (n - 1 + 1) ↪o Fin (n + 1)` onto `{0, …, n} \ {k}`, for
`k < n`: Mathlib's `Fin.succAboveOrderEmb k` after the identification
`Fin (n - 1 + 1) ≃ Fin n`. -/
def omitOrderEmb (n k : ℕ) (h : k < n) : Fin (n - 1 + 1) ↪o Fin (n + 1) :=
  (Fin.castOrderIso (by omega)).toOrderEmbedding.trans (Fin.succAboveOrderEmb ⟨k, by omega⟩)

lemma omitOrderEmb_apply (n k : ℕ) (h : k < n) (i : Fin (n - 1 + 1)) :
    omitOrderEmb n k h i = (⟨k, by omega⟩ : Fin (n + 1)).succAbove (i.cast (by omega)) := (rfl)

/-- The face omitting `k` hits every vertex of `[0 … n]` except `k`. -/
@[simp]
lemma range_omitOrderEmb (n k : ℕ) (h : k < n) :
    Set.range (omitOrderEmb n k h) = {⟨k, by omega⟩}ᶜ := by
  simp [omitOrderEmb]

lemma val_omitOrderEmb (n k : ℕ) (h : k < n) (i : Fin (n - 1 + 1)) :
    (omitOrderEmb n k h i : ℕ) = if (i : ℕ) < k then (i : ℕ) else (i : ℕ) + 1 := by
  simp [omitOrderEmb_apply, Fin.val_succAbove]

lemma val_omitOrderEmb_of_lt {n k : ℕ} (h : k < n) {i : Fin (n - 1 + 1)}
    (hi : (i : ℕ) < k) : (omitOrderEmb n k h i : ℕ) = i := by simp [val_omitOrderEmb, hi]

lemma val_omitOrderEmb_of_le {n k : ℕ} (h : k < n) {i : Fin (n - 1 + 1)}
    (hi : k ≤ (i : ℕ)) : (omitOrderEmb n k h i : ℕ) = i + 1 := by
  simp [val_omitOrderEmb, Nat.not_lt.2 hi]

/-- The face omitting an interior vertex `k` keeps the first vertex. -/
@[simp]
lemma omitOrderEmb_zero {n k : ℕ} (h : k < n) (h₀ : 0 < k) : omitOrderEmb n k h 0 = 0 :=
  Fin.ext (val_omitOrderEmb_of_lt h h₀)

/-- The face omitting a vertex `k < n` keeps the last vertex. -/
@[simp]
lemma omitOrderEmb_last {n k : ℕ} (h : k < n) : omitOrderEmb n k h (Fin.last _) = Fin.last n :=
  Fin.ext ((val_omitOrderEmb_of_le h (by simp only [val_last]; omega)).trans
    (by simp only [val_last]; omega))

/-- The back part of the front part `[0 … k]` is the front part of the back part `[l … n]`:
both are `[l … k]`. -/
lemma intervalOrderEmb_trans_castLEOrderEmb {n k l : ℕ} (hlk : l ≤ k) (hkn : k ≤ n) :
    (intervalOrderEmb (m := k + 1) (d := k - l) l (by omega)).trans
        (Fin.castLEOrderEmb (by omega : k + 1 ≤ n + 1)) =
      (Fin.castLEOrderEmb (by omega : k - l + 1 ≤ n - l + 1)).trans
        (intervalOrderEmb (m := n + 1) (d := n - l) l (by omega)) := by
  ext i; simp

/-- The simplicial identity for the faces omitting two vertices `j < k` of `[0 … n - 1]`. -/
lemma omitOrderEmb_trans_omitOrderEmb {n j k : ℕ} (hjk : j < k) (hk : k < n) :
    (omitOrderEmb (n - 1) j (by omega)).trans (omitOrderEmb n k hk) =
      (omitOrderEmb (n - 1) (k - 1) (by omega)).trans (omitOrderEmb n j (by omega)) := by
  ext i
  simp only [RelEmbedding.coe_trans, Function.comp_apply, val_omitOrderEmb]
  split_ifs <;> omega

/-- Omitting a vertex `j < k` of the front part `[0 … k]` is restricting the face omitting
`j` to its front part. -/
lemma omitOrderEmb_trans_castLEOrderEmb {n j k : ℕ} (hjk : j < k) (hk : k ≤ n) :
    (omitOrderEmb k j hjk).trans (Fin.castLEOrderEmb (by omega : k + 1 ≤ n + 1)) =
      (Fin.castLEOrderEmb (by omega : k - 1 + 1 ≤ n - 1 + 1)).trans
        (omitOrderEmb n j (by omega)) := by
  ext i; simp [val_omitOrderEmb]

end Fin

end
