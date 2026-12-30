/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The dimension of a product over a finite set

For a finite set `s` of indices and a family `M i` of finite free modules over a ring with the
strong rank condition, the product of the `M i` over `s` has dimension `∑ i ∈ s, dim M i`, also
after a cast to an additive monoid with one such as `ℤ`. For finite sets `s ⊆ t`, the product
of the `M i` over `t \ s` then has dimension `∑ i ∈ t, dim M i - ∑ i ∈ s, dim M i`.

## Main results

* `Module.finrank_pi_finset`: `dim (Π i : s, M i) = ∑ i ∈ s, dim M i`.
* `Module.natCast_finrank_pi_finset`: the dimension of `Π i : s, M i`, cast to `S`, is
  `∑ i ∈ s, (dim M i : S)`.
* `Module.finrank_pi_sdiff_add_sum`: `dim (Π i : t \ s, M i) + ∑ i ∈ s, dim M i =
  ∑ i ∈ t, dim M i`.
* `Module.finrank_prod_pi_eq_add_finrank_pi_sdiff_add_sum`: `dim (X × Π i : t, M i) =
  dim X + dim (Π i : t \ s, M i) + ∑ i ∈ s, dim M i`.
* `Module.finrank_pi_finset_eq_add_sdiff`: `dim (Π i : t, M i) =
  dim (Π i : s, M i) + dim (Π i : t \ s, M i)`.
* `Module.finrank_pi_sdiff_add_eq_of_intCast_eq`: for `a = d + dim (Π i : s, M i)` and
  `n = d + dim (Π i : t, M i)` in the integers, `dim (Π i : t \ s, M i) + a = n`.

The first is Mathlib's `Module.finrank_pi_fintype` for the subtype of a finite set, and the
second is its cast to `S`. The third and fourth are the count of dimensions in the proof of Tau
Ceti's `private` lemma `TauCeti.ImplicitAtlas.ThickeningData.finrank_ker_eq`, stated on its own:
the third combines the first with `Finset.sum_sdiff`, and the fourth adds `Module.finrank_prod`
for a first factor `X`. The fifth rewrites the third with the first for the products over `s`
and over `t`.
-/

public section

namespace Module

variable {R ι : Type*} [Semiring R] [StrongRankCondition R] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
  [∀ i, Module.Finite R (M i)]

/-- For a finite set `s`, the dimension of the product of the `M i` over `s` is the sum of the
dimensions of the `M i` for `i ∈ s`. -/
theorem finrank_pi_finset (s : Finset ι) :
    finrank R ((i : ↥s) → M i) = ∑ i ∈ s, finrank R (M i) := by
  rw [finrank_pi_fintype, Finset.sum_coe_sort s fun i ↦ finrank R (M i)]

/-- For a finite set `s`, the dimension of the product of the `M i` over `s`, cast to an additive
monoid with one `S` such as `ℤ`, is the sum of the dimensions of the `M i` for `i ∈ s`, cast to
`S`. -/
theorem natCast_finrank_pi_finset {S : Type*} [AddCommMonoidWithOne S] (s : Finset ι) :
    (finrank R ((i : ↥s) → M i) : S) = ∑ i ∈ s, (finrank R (M i) : S) := by
  rw [finrank_pi_finset, Nat.cast_sum]

variable [DecidableEq ι]

/-- For finite sets `s ⊆ t`, the dimension of the product of the `M i` over `t \ s`, added to the
dimensions of the `M i` for `i ∈ s`, is the sum of the dimensions of the `M i` for `i ∈ t`. -/
theorem finrank_pi_sdiff_add_sum {s t : Finset ι} (h : s ⊆ t) :
    finrank R ((i : ↥(t \ s)) → M i) + ∑ i ∈ s, finrank R (M i) = ∑ i ∈ t, finrank R (M i) := by
  rw [finrank_pi_finset, Finset.sum_sdiff h]

/-- For finite sets `s ⊆ t`, the dimension of `X × Π i : t, M i` is the dimension of `X`, plus
that of the product of the `M i` over `t \ s`, plus the dimensions of the `M i` for `i ∈ s`. -/
theorem finrank_prod_pi_eq_add_finrank_pi_sdiff_add_sum {X : Type*} [AddCommMonoid X]
    [Module R X] [Module.Free R X] [Module.Finite R X] {s t : Finset ι} (h : s ⊆ t) :
    finrank R (X × ((i : ↥t) → M i)) =
      finrank R X + finrank R ((i : ↥(t \ s)) → M i) + ∑ i ∈ s, finrank R (M i) := by
  rw [finrank_prod, add_assoc, finrank_pi_sdiff_add_sum h, finrank_pi_finset]

/-- For finite sets `s ⊆ t`, the dimension of the product of the `M i` over `t` is the sum of the
dimensions of the products over `s` and over `t \ s`. -/
theorem finrank_pi_finset_eq_add_sdiff {s t : Finset ι} (h : s ⊆ t) :
    finrank R ((i : ↥t) → M i) =
      finrank R ((i : ↥s) → M i) + finrank R ((i : ↥(t \ s)) → M i) := by
  rw [add_comm, finrank_pi_finset s, finrank_pi_sdiff_add_sum h, finrank_pi_finset]

/-- **Degrees shifted by the dimensions of products.** For finite sets `s ⊆ t`, an integer `d`
and natural numbers `a = d + dim (Π i : s, M i)` and `n = d + dim (Π i : t, M i)`, the degree
`n` is `a` shifted by the dimension of the product of the `M i` over `t \ s`. -/
theorem finrank_pi_sdiff_add_eq_of_intCast_eq {s t : Finset ι} (h : s ⊆ t) {d : ℤ} {a n : ℕ}
    (ha : (a : ℤ) = d + finrank R ((i : ↥s) → M i))
    (hn : (n : ℤ) = d + finrank R ((i : ↥t) → M i)) :
    finrank R ((i : ↥(t \ s)) → M i) + a = n := by
  have := finrank_pi_finset_eq_add_sdiff (R := R) (M := M) h
  omega

end Module

end
