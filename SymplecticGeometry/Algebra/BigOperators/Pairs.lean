/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Iterated double sums folded onto increasing pairs

For `g : ι → ι → M` vanishing on the diagonal of a finite set `s` in a linear order, the iterated
double sum `∑ j ∈ s, ∑ k ∈ s, g j k` equals `∑ j ∈ s, ∑ k ∈ s with j < k, (g j k + g k j)`
(`Finset.sum_sum_eq_sum_sum_lt_add_swap`). This is the curried form of Tau Ceti's
`TauCeti.sum_offDiag_eq_sum_lt_add_swap` and `TauCeti.sum_univ_prod_eq_sum_lt_add_swap`, which
fold a sum over pairs `ι × ι`; it saves the conversion between iterated sums and sums over
products where the summand is written in two variables, as for the coordinate expansion of an
alternating form or a double sum of mixed partial derivatives.

As an application, for a square array `a` with entries in a ring with an involution, the sum over
the pairs `j < k` of `(a k j - a j k) * star (a k j - a j k)`, over `ℂ` the squared moduli of the
entries of `aᵀ - a` above the diagonal, is `∑ⱼₖ a j k * star (a j k) - ∑ⱼₖ a j k * star (a k j)`
(`Finset.sum_sum_lt_sub_swap_mul_star_sub_swap`).

For a finite linear order `ι`, the iterated sum `∑ j, ∑ k with j < k, f j k` is also the sum of
`f` over the subtype `{q : ι × ι // q.1 < q.2}` of increasing pairs
(`Finset.sum_sum_filter_lt_eq_sum_subtype`), the index type of families such as the wedges
`e j ∧ e k`, `j < k`, of a basis.
-/

public section

namespace Finset

/-- **An iterated double sum folded onto the increasing pairs.** If `g` vanishes on the diagonal
of `s`, then `∑ j ∈ s, ∑ k ∈ s, g j k = ∑ j ∈ s, ∑ k ∈ s with j < k, (g j k + g k j)`. -/
theorem sum_sum_eq_sum_sum_lt_add_swap {ι M : Type*} [LinearOrder ι] [AddCommMonoid M]
    (s : Finset ι) {g : ι → ι → M} (hg : ∀ i ∈ s, g i i = 0) :
    ∑ j ∈ s, ∑ k ∈ s, g j k = ∑ j ∈ s, ∑ k ∈ s with j < k, (g j k + g k j) := by
  rw [← sum_product' (f := g),
    ← sum_offDiag_eq_sum_product s (f := fun p ↦ g p.1 p.2) hg,
    TauCeti.sum_offDiag_eq_sum_lt_add_swap, sum_filter, sum_product]
  simp only [sum_filter, Prod.fst_swap, Prod.snd_swap]

/-- **The antisymmetric part of a square array, folded onto the increasing pairs.** For
`a : ι → ι → R` in a ring with an involution, the sum over the pairs `j < k` of `s` of
`(a k j - a j k) * star (a k j - a j k)` equals
`∑ j ∈ s, ∑ k ∈ s, a j k * star (a j k) - ∑ j ∈ s, ∑ k ∈ s, a j k * star (a k j)`. Over `ℂ`, the
left side is `∑_{j < k} ‖a k j - a j k‖²`. -/
theorem sum_sum_lt_sub_swap_mul_star_sub_swap {ι R : Type*} [LinearOrder ι]
    [NonUnitalNonAssocRing R] [StarAddMonoid R] (s : Finset ι) (a : ι → ι → R) :
    ∑ j ∈ s, ∑ k ∈ s with j < k, (a k j - a j k) * star (a k j - a j k) =
      ∑ j ∈ s, ∑ k ∈ s, a j k * star (a j k) - ∑ j ∈ s, ∑ k ∈ s, a j k * star (a k j) := by
  simp only [← sum_sub_distrib]
  rw [sum_sum_eq_sum_sum_lt_add_swap s
    (g := fun j k ↦ a j k * star (a j k) - a j k * star (a k j)) fun _ _ ↦ sub_self _]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  simp only [star_sub, mul_sub, sub_mul]
  abel

/-- **The increasing pairs of a finite linear order as a subtype.** The iterated sum
`∑ j, ∑ k with j < k, f j k` is the sum of `f` over the subtype of pairs `q` with
`q.1 < q.2`. -/
theorem sum_sum_filter_lt_eq_sum_subtype {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [AddCommMonoid M] (f : ι → ι → M) :
    ∑ j, ∑ k with j < k, f j k = ∑ q : {q : ι × ι // q.1 < q.2}, f q.val.1 q.val.2 := by
  rw [← sum_subtype (univ.filter fun q : ι × ι ↦ q.1 < q.2) (by simp) (fun q ↦ f q.1 q.2),
    sum_filter, Fintype.sum_prod_type]
  simp only [sum_filter]

end Finset

end
