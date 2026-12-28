/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Nat
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Data.Fin.PartialProd
import TauCeti.Data.List.OfFn

/-!
# Telescoping along a tuple, and block numbering by partial sums

If the terms `m 0, m 1, …, m n` of a tuple in a commutative monoid satisfy
`d s * m (s + 1) = m s` for factors `d s`, then `(∏ s, d s) * m n = m 0`
(`Fin.prod_mul_apply_last`), and additively `∑ s, d s + m n = m 0` (`Fin.sum_add_apply_last`).
It is the form of Mathlib's `Fin.prod_Iic_div` without division, so that it applies in `ℕ`: for
instance to natural numbers `m s` that drop by `d s + 1` from each term to the next.

Mathlib's `finSigmaFinEquiv` numbers the pairs `⟨i, j⟩` with `j : Fin (k i)` block by block;
`Fin.val_finSigmaFinEquiv_eq_partialSum` says that the pair `⟨i, j⟩` gets the number
`Fin.partialSum k i.castSucc + j`, the lengths of the earlier blocks plus `j`. It is read off from
Tau Ceti's `List.val_finSigmaFinEquiv_eq_sum_take_ofFn`, which states it with a sum over a prefix
of a list. So an equivalence `lev : Fin N ≃ Σ r, Fin (K r)` that agrees with
`finSigmaFinEquiv` sends the number `Fin.partialSum K r.castSucc + j` to `⟨r, j⟩`
(`Fin.eq_mk_of_finSigmaFinEquiv_eq_cast`).

When the blocks are chains of levels, block `r` with ends `o r 0, …, o r (K r + 1)`, joined
along values `g r` (`o r 0 = g r` and `o r (K r + 1) = g (r + 1)`), `Fin.blockEnds` lists the
ends along the flat numbering of the levels, and the end of the flat level `i` is the end of the
level `lev i` in its block (`Fin.blockEnds_castSucc`, `Fin.blockEnds_succ`).
-/

public section

namespace Fin

variable {M : Type*} [CommMonoid M]

/-- In a commutative monoid, if `d s * m s.succ = m s.castSucc` for every `s : Fin n`, then
`(∏ s, d s) * m (Fin.last n) = m 0`. -/
@[to_additive /-- In an additive commutative monoid, if `d s + m s.succ = m s.castSucc` for every
`s : Fin n`, then `∑ s, d s + m (Fin.last n) = m 0`. -/]
theorem prod_mul_apply_last {n : ℕ} {d : Fin n → M} {m : Fin (n + 1) → M}
    (h : ∀ s, d s * m s.succ = m s.castSucc) : (∏ s, d s) * m (Fin.last n) = m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_univ_castSucc, mul_assoc, ← succ_last, h, ← castSucc_zero]
    exact ih (m := fun s ↦ m s.castSucc) fun s ↦ by rw [← succ_castSucc, h]

/-- Mathlib's `finSigmaFinEquiv` sends the pair `⟨i, j⟩` to `j` past the start of block `i`,
which is the sum `Fin.partialSum k i.castSucc` of the lengths of the blocks before it. -/
theorem val_finSigmaFinEquiv_eq_partialSum {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (j : Fin (k i)) :
    (finSigmaFinEquiv (n := k) ⟨i, j⟩ : ℕ) = partialSum k i.castSucc + j := by
  rw [List.val_finSigmaFinEquiv_eq_sum_take_ofFn, partialSum, val_castSucc]

/-- **An element numbered by blocks, from its number.** If `lev : Fin N ≃ Σ r, Fin (K r)` agrees
with `finSigmaFinEquiv`, then it sends the element numbered `j` past the start
`Fin.partialSum K r.castSucc` of block `r` to `⟨r, j⟩`. -/
theorem eq_mk_of_finSigmaFinEquiv_eq_cast {m N : ℕ} {K : Fin m → ℕ}
    {lev : Fin N ≃ Σ r, Fin (K r)} (h : N = ∑ r, K r)
    (hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast h) {i : Fin N} {r : Fin m} {j : Fin (K r)}
    (hi : (i : ℕ) = partialSum K r.castSucc + j) :
    lev i = ⟨r, j⟩ := by
  refine finSigmaFinEquiv.injective (Fin.ext ?_)
  rw [hlev, val_cast, val_finSigmaFinEquiv_eq_partialSum, hi]

section Blocks

variable {α : Type*} {L k : ℕ} {K : Fin (L + 1) → ℕ} (lev : Fin (k + 1) ≃ Σ r, Fin (K r + 1))
  (o : ∀ r, Fin (K r + 2) → α) (g : Fin (L + 2) → α)

/-- **The ends of chains numbered by blocks.** Let each block `r` of levels have ends
`o r 0, …, o r (K r + 1)`, and let the levels be numbered by `Fin (k + 1)` through `lev`. The
start of the flat level `i` is the start `o r j` of the level `⟨r, j⟩ = lev i`, and the end of the
last level is `g (L + 1)`. -/
def blockEnds : Fin (k + 2) → α :=
  lastCases (g (last _)) fun i ↦ o (lev i).1 (lev i).2.castSucc

@[simp]
theorem blockEnds_castSucc (i : Fin (k + 1)) :
    blockEnds lev o g i.castSucc = o (lev i).1 (lev i).2.castSucc :=
  lastCases_castSucc i

@[simp]
theorem blockEnds_last : blockEnds lev o g (last _) = g (last _) :=
  lastCases_last

/-- **The first end** of the flat numbering is the start `g 0` of the first block, if `lev`
numbers the pairs `⟨r, j⟩` lexicographically and the first block starts at `g 0`. -/
theorem blockEnds_zero (h : k + 1 = ∑ r, (K r + 1))
    (hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast h) (ho₀ : ∀ r, o r 0 = g r.castSucc) :
    blockEnds lev o g 0 = g 0 := by
  rw [← castSucc_zero, blockEnds_castSucc,
    eq_mk_of_finSigmaFinEquiv_eq_cast (K := fun r ↦ K r + 1) h hlev (r := 0) (j := 0) (by simp)]
  exact (ho₀ 0).trans (congrArg g castSucc_zero)

/-- **The end of a flat level is the end of its level in its block.** If `lev` numbers the
pairs `⟨r, j⟩` lexicographically (it agrees with `finSigmaFinEquiv`), and the blocks are joined
along `g`, that is `o r 0 = g r` and `o r (K r + 1) = g (r + 1)`, then the end of the flat level
`i` is the end `o r (j + 1)` of the level `⟨r, j⟩ = lev i`. -/
theorem blockEnds_succ (h : k + 1 = ∑ r, (K r + 1))
    (hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast h) (ho₀ : ∀ r, o r 0 = g r.castSucc)
    (ho₁ : ∀ r, o r (last _) = g r.succ) (i : Fin (k + 1)) :
    blockEnds lev o g i.succ = o (lev i).1 (lev i).2.succ := by
  -- block `r` starts at the level `s r.castSucc` of the flat chain
  set s := partialSum fun r ↦ K r + 1
  have hsucc (r : Fin (L + 1)) : s r.succ = s r.castSucc + (K r + 1) :=
    partialSum_succ (fun r ↦ K r + 1) r
  have hsL : s (last (L + 1)) = k + 1 :=
    (partialSum_last fun r ↦ K r + 1).trans h.symm
  have hle (r : Fin (L + 1)) : s r.castSucc + (K r + 1) ≤ k + 1 :=
    hsL ▸ partialSum_castSucc_add_le (fun _ ↦ Nat.zero_le _) r
  have hval (i : Fin (k + 1)) : (i : ℕ) = s (lev i).1.castSucc + (lev i).2 := by
    have := congrArg Fin.val (hlev i)
    rw [val_finSigmaFinEquiv_eq_partialSum, val_cast] at this
    exact this.symm
  have hlev' (r : Fin (L + 1)) (j : ℕ) (hj : j < K r + 1) (hi : s r.castSucc + j < k + 1) :
      lev ⟨s r.castSucc + j, hi⟩ = ⟨r, ⟨j, hj⟩⟩ :=
    eq_mk_of_finSigmaFinEquiv_eq_cast (K := fun r ↦ K r + 1) h hlev rfl
  rcases hr : lev i with ⟨r, j⟩
  have hi := hval i
  rw [hr] at hi
  dsimp only at hi ⊢
  by_cases hj : (j : ℕ) < K r
  · have hlt : s r.castSucc + (j + 1) < k + 1 := by have := hle r; omega
    rw [show i.succ = (⟨s r.castSucc + (j + 1), hlt⟩ : Fin (k + 1)).castSucc from
      Fin.ext (by simp [hi]; omega), blockEnds_castSucc, hlev' r (j + 1) (by omega) hlt]
    exact congrArg (o r) (Fin.ext rfl)
  · have hjK : (j : ℕ) = K r := by omega
    rcases eq_castSucc_or_eq_last r with ⟨r, rfl⟩ | rfl
    · -- the next level is the first level of the next block
      have hs : s r.succ.castSucc = s r.castSucc.castSucc + (K r.castSucc + 1) := by
        rw [← hsucc, succ_castSucc]
      have hlt : s r.succ.castSucc + 0 < k + 1 := by have := hle r.succ; omega
      rw [show i.succ = (⟨s r.succ.castSucc + 0, hlt⟩ : Fin (k + 1)).castSucc from
        Fin.ext (by simp only [val_succ, val_castSucc]; omega), blockEnds_castSucc,
        hlev' r.succ 0 (by omega) hlt, show j.succ = last _ from Fin.ext (by simp [hjK]), ho₁,
        succ_castSucc, ← ho₀]
      exact congrArg (o r.succ) (Fin.ext (by simp))
    · -- the last level of the last block is the last flat level
      have hs := hsucc (last L)
      rw [succ_last, hsL] at hs
      rw [show i.succ = last _ from Fin.ext (by simp [hi]; omega), blockEnds_last,
        show j.succ = last _ from Fin.ext (by simp [hjK]), ho₁, succ_last]

end Blocks

end Fin
