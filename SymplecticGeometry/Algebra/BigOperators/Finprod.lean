/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Finite products over a predicate, along an enumeration

`finprod_cond_eq_prod_of_equiv`: a product `∏ᶠ (a) (h : p a), g a h`, whose factors may depend on
the proof of `p a`, is the `Fintype` product of `g` along any equivalence between a finite type
and the subtype `{a // p a}`. Its additive version is `finsum_cond_eq_sum_of_equiv`. The ambient
type need not be finite.

The proof reindexes along the injection `fun i ↦ (e i : α)` by Tau Ceti's
`TauCeti.finprod_comp_eq_of_injective`.
-/

public section

variable {α ι M : Type*} [CommMonoid M]

/-- **A product over a predicate, along an enumeration.** For an equivalence `e` between a finite
type `ι` and `{a // p a}`, the product of `g a h` over the `a` with `h : p a` is the product over
`i : ι` of `g` at `e i`. -/
@[to_additive /-- **A sum over a predicate, along an enumeration.** For an equivalence `e` between
a finite type `ι` and `{a // p a}`, the sum of `g a h` over the `a` with `h : p a` is the sum over
`i : ι` of `g` at `e i`. -/]
theorem finprod_cond_eq_prod_of_equiv [Fintype ι] {p : α → Prop} (g : ∀ a, p a → M)
    (e : ι ≃ {a // p a}) :
    ∏ᶠ (a) (h : p a), g a h = ∏ i, g (e i) (e i).property := by
  classical
  rw [← TauCeti.finprod_comp_eq_of_injective (g := fun i ↦ (e i : α))
    (Subtype.val_injective.comp e.injective) _ fun a ha ↦ by
      rw [finprod_eq_dif, dite_eq_right fun h ↦ ha ⟨e.symm ⟨a, h⟩, by simp⟩],
    finprod_eq_prod_of_fintype]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [finprod_eq_dif, dite_eq_left (e i).property]

end
