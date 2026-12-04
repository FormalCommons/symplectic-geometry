/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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

end Finset

end
