/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel

/-!
# The alternating sums of the prism operator

The boundary of the prism operator of singular homology [Hatcher2002, §2.1, proof of
Theorem 2.10] is computed by a cancellation of signed terms indexed by `Fin`, which this file
states for an arbitrary additive commutative group `M`.

Splitting an alternating sum over `Fin (n + 2)` at the two neighbours `j.castSucc` and `j.succ`
of a vertex `j : Fin (n + 1)` leaves the terms at `u.castSucc` for `u < j` and at `u.succ` for
`j < u` (`Fin.sum_neg_one_pow_smul_eq_castSucc_sub_succ`).

Let `A j v`, for `j : Fin (n + 1)` and `v : Fin (n + 2)`, be the faces of the `j`-th simplex of
a prism, `F a` the faces between consecutive simplices, and `S i b` the `b`-th simplex of the
prism over the `i`-th face of the base. If the faces of the `j`-th simplex opposite to `j` and
`j + 1` are `F j` and `F (j + 1)`, and its other faces are the simplices `S i (j - 1)`, for
`i < j`, and `S i j`, for `j < i`, then the alternating sum of the faces of the alternating sum of
the simplices, plus the alternating sum of the prisms over the alternating sum of the faces of the
base, is `F 0 - F (n + 1)` (`Fin.sum_neg_one_pow_smul_sum_prism`): the faces `F a` between the two
ends cancel in pairs, and so do the side faces against the prism over the boundary.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, proof of Theorem 2.10
-/

public section

namespace Fin

variable {M : Type*} [AddCommGroup M]

/-- An alternating sum over `Fin (n + 2)`, split at the neighbours `j.castSucc` and `j.succ` of
`j : Fin (n + 1)`: the two terms there, and the terms at `u.castSucc` for `u < j` and at `u.succ`
for `j < u`, with the signs `(-1) ^ u` and `-(-1) ^ u`. -/
theorem sum_neg_one_pow_smul_eq_castSucc_sub_succ {n : ℕ} (A : Fin (n + 2) → M)
    (j : Fin (n + 1)) :
    ∑ v : Fin (n + 2), (-1 : ℤ) ^ (v : ℕ) • A v =
      (-1 : ℤ) ^ (j : ℕ) • A j.castSucc - (-1 : ℤ) ^ (j : ℕ) • A j.succ +
        ∑ u : Fin (n + 1), (if u < j then (-1 : ℤ) ^ (u : ℕ) • A u.castSucc else 0) -
        ∑ u : Fin (n + 1), (if j < u then (-1 : ℤ) ^ (u : ℕ) • A u.succ else 0) := by
  rw [sum_univ_succAbove _ j.castSucc]
  -- The term at `j.castSucc.succAbove u` is the term at `u.castSucc` for `u < j`, at `j.succ` for
  -- `u = j`, and at `u.succ` for `j < u`.
  have h (u : Fin (n + 1)) :
      (-1 : ℤ) ^ (j.castSucc.succAbove u : ℕ) • A (j.castSucc.succAbove u) =
        (if u < j then (-1 : ℤ) ^ (u : ℕ) • A u.castSucc else 0) -
          (if j < u then (-1 : ℤ) ^ (u : ℕ) • A u.succ else 0) -
          (if u = j then (-1 : ℤ) ^ (j : ℕ) • A j.succ else 0) := by
    rcases lt_trichotomy u j with h | rfl | h
    · simp [succAbove_of_castSucc_lt _ _ (castSucc_lt_castSucc_iff.2 h), h, lt_asymm h, h.ne]
    · simp [succAbove_of_le_castSucc _ _ le_rfl, pow_succ]
    · simp [succAbove_of_le_castSucc _ _ (castSucc_le_castSucc_iff.2 h.le), h, lt_asymm h, h.ne',
        pow_succ]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    val_castSucc]
  abel

/-- **The cancellation in the boundary of a prism.** Let `A j v` (`j : Fin (n + 1)`,
`v : Fin (n + 2)`), `F a` (`a : Fin (n + 2)`) and `S i b` (`i : Fin (n + 1)`, `b : Fin n`) be
elements of an additive commutative group with `A j j.castSucc = F j.castSucc`,
`A j j.succ = F j.succ`, `A j i.castSucc = S i (j - 1)` for `i < j` and `A j i.succ = S i j` for
`j < i`. Then
`∑ j, (-1) ^ j • ∑ v, (-1) ^ v • A j v + ∑ i, (-1) ^ i • ∑ b, (-1) ^ b • S i b = F 0 - F (n + 1)`.

These are the signs of the prism operator of singular homology [Hatcher2002, §2.1, proof of
Theorem 2.10], with `A j v` the faces of the `j`-th simplex of the prism, `F a` the faces between
consecutive simplices and `S i b` the simplices of the prism over the faces of the base. -/
theorem sum_neg_one_pow_smul_sum_prism {n : ℕ} (A : Fin (n + 1) → Fin (n + 2) → M)
    (F : Fin (n + 2) → M) (S : Fin (n + 1) → Fin n → M)
    (h₁ : ∀ j, A j j.castSucc = F j.castSucc) (h₂ : ∀ j, A j j.succ = F j.succ)
    (h₃ : ∀ i j (h : i < j), A j i.castSucc = S i (j.pred (ne_zero_of_lt h)))
    (h₄ : ∀ i j (h : j < i), A j i.succ = S i (j.castPred (ne_last_of_lt h))) :
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • ∑ v : Fin (n + 2), (-1 : ℤ) ^ (v : ℕ) • A j v +
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • ∑ b : Fin n, (-1 : ℤ) ^ (b : ℕ) • S i b =
      F 0 - F (last _) := by
  have hF : ∑ j : Fin (n + 1), F j.castSucc - ∑ j : Fin (n + 1), F j.succ = F 0 - F (last _) := by
    rw [sub_eq_sub_iff_add_eq_add, (sum_univ_castSucc F).symm.trans (sum_univ_succ F), add_comm]
  -- The faces of the `j`-th simplex, with its sign: the two faces `F`, and the side faces.
  have hj (j : Fin (n + 1)) :
      (-1 : ℤ) ^ (j : ℕ) • ∑ v : Fin (n + 2), (-1 : ℤ) ^ (v : ℕ) • A j v =
        F j.castSucc - F j.succ +
          ∑ u : Fin (n + 1), (if h : u < j then
            (-1 : ℤ) ^ ((j : ℕ) + u) • S u (j.pred (ne_zero_of_lt h)) else 0) -
          ∑ u : Fin (n + 1), (if h : j < u then
            (-1 : ℤ) ^ ((j : ℕ) + u) • S u (j.castPred (ne_last_of_lt h)) else 0) := by
    have hjj : (-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (j : ℕ) = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    have e₃ : ∑ u : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        (if u < j then (-1 : ℤ) ^ (u : ℕ) • A j u.castSucc else 0) =
        ∑ u : Fin (n + 1), (if h : u < j then
          (-1 : ℤ) ^ ((j : ℕ) + u) • S u (j.pred (ne_zero_of_lt h)) else 0) :=
      Finset.sum_congr rfl fun u _ => by
        split_ifs with h
        · rw [h₃ u j h, smul_smul, ← pow_add]
        · rw [smul_zero]
    have e₄ : ∑ u : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        (if j < u then (-1 : ℤ) ^ (u : ℕ) • A j u.succ else 0) =
        ∑ u : Fin (n + 1), (if h : j < u then
          (-1 : ℤ) ^ ((j : ℕ) + u) • S u (j.castPred (ne_last_of_lt h)) else 0) :=
      Finset.sum_congr rfl fun u _ => by
        split_ifs with h
        · rw [h₄ u j h, smul_smul, ← pow_add]
        · rw [smul_zero]
    rw [sum_neg_one_pow_smul_eq_castSucc_sub_succ _ j, smul_sub, smul_add, smul_sub, smul_smul,
      smul_smul, hjj, one_smul, one_smul, h₁, h₂, Finset.smul_sum, Finset.smul_sum, e₃, e₄]
  -- The side faces over the `u`-th face of the base cancel against the prism over that face.
  have hu (u : Fin (n + 1)) :
      ∑ j : Fin (n + 1), (if h : u < j then
          (-1 : ℤ) ^ ((j : ℕ) + u) • S u (j.pred (ne_zero_of_lt h)) else 0) -
        ∑ j : Fin (n + 1), (if h : j < u then
          (-1 : ℤ) ^ ((j : ℕ) + u) • S u (j.castPred (ne_last_of_lt h)) else 0) +
        (-1 : ℤ) ^ (u : ℕ) • ∑ b : Fin n, (-1 : ℤ) ^ (b : ℕ) • S u b = 0 := by
    rw [sum_univ_succ, sum_univ_castSucc (f := fun j => if h : j < u then _ else _)]
    simp only [not_lt_zero u, not_lt.2 (le_last u), ↓reduceDIte, zero_add, add_zero]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b.castSucc < u
    · have hb' : ¬ u < b.succ := not_lt.2 (castSucc_lt_iff_succ_le.1 hb)
      simp only [hb, hb', ↓reduceDIte]
      rw [castPred_castSucc, val_castSucc, smul_smul, ← pow_add, add_comm (u : ℕ)]
      abel
    · have hb' : u < b.succ := le_castSucc_iff.1 (not_lt.1 hb)
      simp only [hb, hb', ↓reduceDIte]
      rw [pred_succ, val_succ, smul_smul, ← pow_add, add_comm (u : ℕ), add_right_comm, pow_succ,
        mul_neg_one, neg_smul]
      abel
  have h₀ := Finset.sum_eq_zero (s := Finset.univ) fun u _ => hu u
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h₀
  have s₁ : ∑ j : Fin (n + 1), ∑ u : Fin (n + 1), (if h : u < j then
      (-1 : ℤ) ^ ((j : ℕ) + u) • S u (j.pred (ne_zero_of_lt h)) else 0) =
      ∑ u : Fin (n + 1), ∑ j : Fin (n + 1), (if h : u < j then
      (-1 : ℤ) ^ ((j : ℕ) + u) • S u (j.pred (ne_zero_of_lt h)) else 0) := Finset.sum_comm
  have s₂ : ∑ j : Fin (n + 1), ∑ u : Fin (n + 1), (if h : j < u then
      (-1 : ℤ) ^ ((j : ℕ) + u) • S u (j.castPred (ne_last_of_lt h)) else 0) =
      ∑ u : Fin (n + 1), ∑ j : Fin (n + 1), (if h : j < u then
      (-1 : ℤ) ^ ((j : ℕ) + u) • S u (j.castPred (ne_last_of_lt h)) else 0) := Finset.sum_comm
  simp only [hj, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [s₁, s₂, ← hF, ← sub_eq_zero]
  refine Eq.trans ?_ h₀
  abel

end Fin
