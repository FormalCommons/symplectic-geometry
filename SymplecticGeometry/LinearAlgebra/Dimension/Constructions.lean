/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The dimension of a product over the difference of two finite sets

For finite sets `s ⊆ t` of indices and a family `M i` of finite free modules over a ring with the
strong rank condition, the product of the `M i` over `t \ s` has dimension
`∑ i ∈ t, dim M i - ∑ i ∈ s, dim M i`.

## Main results

* `Module.finrank_pi_sdiff_add_sum`: `dim (Π i : t \ s, M i) + ∑ i ∈ s, dim M i =
  ∑ i ∈ t, dim M i`.
* `Module.natCast_eq_finrank_sub_add_sum_of_add_finrank_pi_sdiff`: the same count, solved in `ℤ`
  for the remaining summand `m` of `m + k + dim (Π i : t \ s, M i) = dim (X × Π i : t, M i)`, the
  form in which implicit function charts along such a product give their dimension.

The first result is the count of dimensions in the proof of Tau Ceti's `private` lemma
`TauCeti.ImplicitAtlas.ThickeningData.finrank_ker_eq`, stated on its own: it combines Mathlib's
`Module.finrank_pi_fintype` with `Finset.sum_sdiff`. The second is the count of dimensions in the
proof of Tau Ceti's `TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`,
solved for the dimension of the chart.
-/

public section

namespace Module

variable {R ι : Type*} [Semiring R] [StrongRankCondition R] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
  [∀ i, Module.Finite R (M i)] [DecidableEq ι]

/-- For finite sets `s ⊆ t`, the dimension of the product of the `M i` over `t \ s`, added to the
dimensions of the `M i` for `i ∈ s`, is the sum of the dimensions of the `M i` for `i ∈ t`. -/
theorem finrank_pi_sdiff_add_sum {s t : Finset ι} (h : s ⊆ t) :
    finrank R ((i : ↥(t \ s)) → M i) + ∑ i ∈ s, finrank R (M i) = ∑ i ∈ t, finrank R (M i) := by
  rw [finrank_pi_fintype, Finset.sum_coe_sort (t \ s) fun i ↦ finrank R (M i),
    Finset.sum_sdiff h]

/-- If `m + k + dim (Π i : t \ s, M i) = dim (X × Π i : t, M i)` for finite sets `s ⊆ t`, then
`m = dim X - k + ∑ i ∈ s, dim M i` in `ℤ`. -/
theorem natCast_eq_finrank_sub_add_sum_of_add_finrank_pi_sdiff {R ι X : Type*} [Ring R]
    [StrongRankCondition R] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)] [DecidableEq ι] [AddCommGroup X]
    [Module R X] [Module.Free R X] [Module.Finite R X] {s t : Finset ι} (h : s ⊆ t) {m k : ℕ}
    (hm : m + k + finrank R ((i : ↥(t \ s)) → M i) = finrank R (X × ((i : ↥t) → M i))) :
    (m : ℤ) = finrank R X - k + ∑ i ∈ s, (finrank R (M i) : ℤ) := by
  have := finrank_pi_sdiff_add_sum (R := R) (M := M) h
  rw [finrank_prod, finrank_pi_fintype (R := R) (ι := t),
    Finset.sum_coe_sort t fun i ↦ finrank R (M i)] at hm
  rw [← Nat.cast_sum]
  omega

end Module

end
