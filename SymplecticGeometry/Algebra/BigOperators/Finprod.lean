/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Products over a predicate whose factors depend on the proof

* `finprod_cond_eq_finprod_subtype`: a product `∏ᶠ (a) (h : p a), g a h`, whose factors may
  depend on the proof of `p a`, is the product of `g` over the subtype `{a // p a}`. It is the
  dependent counterpart of Mathlib's `finprod_subtype_eq_finprod_cond`, and needs no finiteness.
* `finprod_cond_eq_prod_of_equiv`: the same product is the `Fintype` product of `g` along any
  equivalence between a finite type and `{a // p a}`. The ambient type need not be finite.

Their additive versions are `finsum_cond_eq_finsum_subtype` and `finsum_cond_eq_sum_of_equiv`.

The proof of the first reindexes along the injection `Subtype.val` by Tau Ceti's
`TauCeti.finprod_comp_eq_of_injective`.
-/

public section

variable {α ι M : Type*} [CommMonoid M]

/-- **A product over a predicate is a product over the subtype.** The product of `g a h` over the
`a` with `h : p a` is the product of `g x x.property` over `x : {a // p a}`, even when the
factors depend on the proof of `p a`. -/
@[to_additive /-- **A sum over a predicate is a sum over the subtype.** The sum of `g a h` over
the `a` with `h : p a` is the sum of `g x x.property` over `x : {a // p a}`, even when the terms
depend on the proof of `p a`. -/]
theorem finprod_cond_eq_finprod_subtype {p : α → Prop} (g : ∀ a, p a → M) :
    ∏ᶠ (a) (h : p a), g a h = ∏ᶠ x : {a // p a}, g x x.property := by
  classical
  rw [← TauCeti.finprod_comp_eq_of_injective (g := Subtype.val) Subtype.val_injective _
    fun a ha ↦ by rw [finprod_eq_dif, dite_eq_right fun h ↦ ha ⟨⟨a, h⟩, rfl⟩]]
  exact finprod_congr fun x ↦ by rw [finprod_eq_dif, dite_eq_left x.property]

/-- **A product over a predicate, along an enumeration.** For an equivalence `e` between a finite
type `ι` and `{a // p a}`, the product of `g a h` over the `a` with `h : p a` is the product over
`i : ι` of `g` at `e i`. -/
@[to_additive /-- **A sum over a predicate, along an enumeration.** For an equivalence `e` between
a finite type `ι` and `{a // p a}`, the sum of `g a h` over the `a` with `h : p a` is the sum over
`i : ι` of `g` at `e i`. -/]
theorem finprod_cond_eq_prod_of_equiv [Fintype ι] {p : α → Prop} (g : ∀ a, p a → M)
    (e : ι ≃ {a // p a}) :
    ∏ᶠ (a) (h : p a), g a h = ∏ i, g (e i) (e i).property := by
  rw [finprod_cond_eq_finprod_subtype, ← finprod_comp_equiv e, finprod_eq_prod_of_fintype]

end
