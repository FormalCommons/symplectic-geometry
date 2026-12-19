/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Interval.Finset.Nat

/-!
# Long chains in a product of two finite linear orders

For finite nonempty subsets `s` of a linear order `α` and `t` of a linear order `β`, a chain of
`s ×ˢ t` for the coordinatewise order is a monotone lattice path, possibly with gaps. This file
shows that every such chain extends to one with `#s + #t - 1` elements, a lattice path from
`(min s, min t)` to `(max s, max t)` that moves one step in one coordinate at a time. This is
the step behind the purity of the staircase triangulation of a product of simplices. The bound on
the size of a chain, and the facts about its top corner, hold for partial orders.

## Main results

* `IsChain.card_le_of_subset_product`: a chain of `s ×ˢ t` has at most `#s + #t - 1` elements.
* `IsChain.mem_of_subset_product_of_card_eq`: a chain of `s ×ˢ t` with `#s + #t - 1` elements
  contains each upper bound of `s ×ˢ t` in `s ×ˢ t`.
* `IsChain.erase_subset_product_erase_or`: a chain of `s ×ˢ t` with an upper bound `(a, b)`
  removed avoids the column of `a` or the row of `b`.
* `IsChain.exists_superset_subset_product_card_eq`: every chain of `s ×ˢ t` lies in a chain of
  `s ×ˢ t` with `#s + #t - 1` elements.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open Finset

variable {α β : Type*}

section PartialOrder

variable [PartialOrder α] [PartialOrder β]

/-- A chain of `s ×ˢ t` for the coordinatewise order has at most `#s + #t - 1` elements: the
number of elements of `s` below the first coordinate plus the number of elements of `t` below the
second strictly increases along the chain, and takes values from `2` to `#s + #t`. -/
theorem IsChain.card_le_of_subset_product {s : Finset α} {t : Finset β} {σ : Finset (α × β)}
    (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t) :
    σ.card ≤ s.card + t.card - 1 := by
  classical
  let f : α × β → ℕ := fun p => #{x ∈ s | x ≤ p.1} + #{y ∈ t | y ≤ p.2}
  have hlt : ∀ q ∈ σ, ∀ p, p ≤ q → p ≠ q → f p < f q := by
    intro q hq p hpq hne
    have hs : {x ∈ s | x ≤ p.1} ⊆ {x ∈ s | x ≤ q.1} := fun _ hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hpq.1⟩
    have ht : {y ∈ t | y ≤ p.2} ⊆ {y ∈ t | y ≤ q.2} := fun _ hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hpq.2⟩
    have hq' := mem_product.mp (hσst hq)
    have h1 : #{x ∈ s | x ≤ p.1} ≤ #{x ∈ s | x ≤ q.1} :=
      card_le_card (hs)
    have h2 : #{y ∈ t | y ≤ p.2} ≤ #{y ∈ t | y ≤ q.2} :=
      card_le_card (ht)
    rcases lt_or_eq_of_le hpq.1 with h | h
    · have : #{x ∈ s | x ≤ p.1} < #{x ∈ s | x ≤ q.1} :=
        card_lt_card ⟨hs, fun hsub =>
          (mem_filter.mp (hsub (mem_filter.mpr ⟨hq'.1, le_rfl⟩))).2.not_gt h⟩
      simp only [f]
      omega
    · have h' : p.2 < q.2 := lt_of_le_of_ne hpq.2 fun h' => hne (Prod.ext h h')
      have : #{y ∈ t | y ≤ p.2} < #{y ∈ t | y ≤ q.2} :=
        card_lt_card ⟨ht, fun hsub =>
          (mem_filter.mp (hsub (mem_filter.mpr ⟨hq'.2, le_rfl⟩))).2.not_gt h'⟩
      simp only [f]
      omega
  have hmaps : Set.MapsTo f σ (Icc 2 (s.card + t.card)) := by
    intro p hp
    have hp' := mem_product.mp (hσst (mem_coe.mp hp))
    have h1 : 0 < #{x ∈ s | x ≤ p.1} := card_pos.mpr ⟨p.1, mem_filter.mpr ⟨hp'.1, le_rfl⟩⟩
    have h2 : 0 < #{y ∈ t | y ≤ p.2} := card_pos.mpr ⟨p.2, mem_filter.mpr ⟨hp'.2, le_rfl⟩⟩
    have h3 := card_filter_le s (· ≤ p.1)
    have h4 := card_filter_le t (· ≤ p.2)
    simp only [coe_Icc, Set.mem_Icc, f]
    omega
  have hinj : Set.InjOn f σ := by
    intro p hp q hq hf
    by_contra hne
    rcases hσ hp hq hne with h | h
    · exact (hlt q hq p h hne).ne hf
    · exact (hlt p hp q h (Ne.symm hne)).ne hf.symm
  have := card_le_card_of_injOn f hmaps hinj
  rw [Nat.card_Icc] at this
  omega

/-- Removing an upper bound `(a, b)` of `s ×ˢ t` from a chain of `s ×ˢ t` leaves a chain that
avoids the column of `a` or the row of `b`: a point `(a, y)` with `y < b` and a point `(x, b)` with
`x < a` are not comparable. -/
theorem IsChain.erase_subset_product_erase_or [DecidableEq α] [DecidableEq β] {s : Finset α}
    {t : Finset β} {σ : Finset (α × β)} (hσ : IsChain (· ≤ ·) (σ : Set (α × β)))
    (hσst : σ ⊆ s ×ˢ t) {a : α} {b : β} (ha : ∀ x ∈ s, x ≤ a) (hb : ∀ y ∈ t, y ≤ b) :
    σ.erase (a, b) ⊆ s.erase a ×ˢ t ∨ σ.erase (a, b) ⊆ s ×ˢ t.erase b := by
  by_contra hc
  simp only [not_or, not_subset] at hc
  obtain ⟨⟨p, hp, hpa⟩, ⟨q, hq, hqb⟩⟩ := hc
  obtain ⟨hpab, hp⟩ := mem_erase.mp hp
  obtain ⟨hqab, hq⟩ := mem_erase.mp hq
  have hp' := mem_product.mp (hσst hp)
  have hq' := mem_product.mp (hσst hq)
  have hpa : p.1 = a := by
    by_contra h
    exact hpa (mem_product.mpr ⟨mem_erase.mpr ⟨h, hp'.1⟩, hp'.2⟩)
  have hqb : q.2 = b := by
    by_contra h
    exact hqb (mem_product.mpr ⟨hq'.1, mem_erase.mpr ⟨h, hq'.2⟩⟩)
  -- `p = (a, p.2)` with `p.2 < b` and `q = (q.1, b)` with `q.1 < a` are not comparable.
  have hp2 : p.2 ≠ b := fun h => hpab (Prod.ext hpa h)
  have hq1 : q.1 ≠ a := fun h => hqab (Prod.ext h hqb)
  have hpq : p ≠ q := fun h => hq1 (h ▸ hpa)
  rcases hσ (mem_coe.mpr hp) (mem_coe.mpr hq) hpq with h | h
  · exact hq1 (le_antisymm (ha _ hq'.1) (hpa ▸ h.1))
  · exact hp2 (le_antisymm (hb _ hp'.2) (hqb ▸ h.2))

/-- A chain of `s ×ˢ t` with `#s + #t - 1` elements, for the coordinatewise order, contains every
upper bound `(a, b)` of `s ×ˢ t` that lies in `s ×ˢ t`: adding it would give a longer chain. -/
theorem IsChain.mem_of_subset_product_of_card_eq {s : Finset α} {t : Finset β}
    {σ : Finset (α × β)} (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t) {a : α}
    {b : β} (has : a ∈ s) (hbt : b ∈ t) (ha : ∀ x ∈ s, x ≤ a) (hb : ∀ y ∈ t, y ≤ b)
    (hσc : σ.card + 1 = s.card + t.card) : (a, b) ∈ σ := by
  classical
  by_contra h
  have hch : IsChain (· ≤ ·) ((insert (a, b) σ : Finset (α × β)) : Set (α × β)) := by
    rw [coe_insert]
    exact hσ.insert fun p hp _ =>
      Or.inr ⟨ha _ (mem_product.mp (hσst hp)).1, hb _ (mem_product.mp (hσst hp)).2⟩
  have := hch.card_le_of_subset_product (insert_subset (mem_product.mpr ⟨has, hbt⟩) hσst)
  rw [card_insert_of_notMem h] at this
  omega


end PartialOrder

section LinearOrder

variable [LinearOrder α] [LinearOrder β]

/-- A chain of `{a} ×ˢ t` or of `s ×ˢ {b}`: a product of finite sets one of which has one element
is a chain for the coordinatewise order. -/
private theorem isChain_coe_product_of_card_eq_one {s : Finset α} {t : Finset β}
    (h : s.card = 1 ∨ t.card = 1) : IsChain (· ≤ ·) ((s ×ˢ t : Finset (α × β)) : Set (α × β)) := by
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq -
  simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
  rcases h with h | h
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    obtain rfl := mem_singleton.mp hp.1
    obtain rfl := mem_singleton.mp hq.1
    exact (le_total y y').imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨le_rfl, h⟩
  · obtain ⟨b, rfl⟩ := card_eq_one.mp h
    obtain rfl := mem_singleton.mp hp.2
    obtain rfl := mem_singleton.mp hq.2
    exact (le_total x x').imp (fun h => ⟨h, le_rfl⟩) fun h => ⟨h, le_rfl⟩

/-- Every chain of `s ×ˢ t`, for the coordinatewise order, lies in a chain of `s ×ˢ t` with
`#s + #t - 1` elements, when `s` and `t` are nonempty: a monotone lattice path from
`(min s, min t)` to `(max s, max t)`. -/
theorem IsChain.exists_superset_subset_product_card_eq {s : Finset α} {t : Finset β}
    {σ : Finset (α × β)} (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t)
    (hs : s.Nonempty) (ht : t.Nonempty) :
    ∃ τ : Finset (α × β), σ ⊆ τ ∧ τ ⊆ s ×ˢ t ∧ IsChain (· ≤ ·) (τ : Set (α × β)) ∧
      τ.card + 1 = s.card + t.card := by
  induction hn : s.card + t.card using Nat.strong_induction_on generalizing s t σ with
  | _ n ih =>
  by_cases h1 : s.card = 1 ∨ t.card = 1
  · refine ⟨s ×ˢ t, hσst, subset_rfl, isChain_coe_product_of_card_eq_one h1, ?_⟩
    rw [card_product]
    rcases h1 with h | h <;> rw [h] at hn ⊢ <;> omega
  push Not at h1
  have hs2 : 1 < s.card := lt_of_le_of_ne hs.card_pos h1.1.symm
  have ht2 : 1 < t.card := lt_of_le_of_ne ht.card_pos h1.2.symm
  set a := s.max' hs
  set b := t.max' ht
  have ha : a ∈ s := s.max'_mem hs
  have hb : b ∈ t := t.max'_mem ht
  -- The corner `(a, b)` lies above every element of `s ×ˢ t`; removing it from `σ` leaves a
  -- chain in a product with one element fewer, to which the induction applies.
  have step : ∀ s' : Finset α, ∀ t' : Finset β, s' ⊆ s → t' ⊆ t → s'.Nonempty → t'.Nonempty →
      s'.card + t'.card + 1 = n → (a, b) ∉ s' ×ˢ t' → σ.erase (a, b) ⊆ s' ×ˢ t' →
      ∃ τ : Finset (α × β), σ ⊆ τ ∧ τ ⊆ s ×ˢ t ∧ IsChain (· ≤ ·) (τ : Set (α × β)) ∧
        τ.card + 1 = s.card + t.card := by
    intro s' t' hs' ht' hs'ne ht'ne hcard hab hsub
    obtain ⟨τ, hστ, hτst, hτ, hτc⟩ := ih _ (by omega)
      (hσ.mono (coe_subset.mpr (erase_subset _ _))) hsub hs'ne ht'ne rfl
    have hτab : (a, b) ∉ τ := fun h => hab (hτst h)
    have hτst' : τ ⊆ s ×ˢ t := hτst.trans (product_subset_product hs' ht')
    refine ⟨insert (a, b) τ, fun p hp => ?_, insert_subset (mem_product.mpr ⟨ha, hb⟩) hτst', ?_,
      ?_⟩
    · by_cases hpab : p = (a, b)
      · exact hpab ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (hστ (mem_erase.mpr ⟨hpab, hp⟩))
    · rw [coe_insert]
      refine hτ.insert fun q hq _ => Or.inr ?_
      have hq := mem_product.mp (hτst' (mem_coe.mp hq))
      exact ⟨s.le_max' _ hq.1, t.le_max' _ hq.2⟩
    · rw [card_insert_of_notMem hτab]
      omega
  rw [← hn]
  rcases hσ.erase_subset_product_erase_or (a := a) (b := b) hσst (fun x hx => s.le_max' x hx)
    (fun y hy => t.le_max' y hy) with h | h
  · refine step (s.erase a) t (erase_subset _ _) subset_rfl ?_ ht ?_ (by simp) h
    · exact (s.erase_nonempty ha).mpr (one_lt_card_iff_nontrivial.mp hs2)
    · rw [card_erase_of_mem ha]
      omega
  · refine step s (t.erase b) subset_rfl (erase_subset _ _) hs ?_ ?_ (by simp) h
    · exact (t.erase_nonempty hb).mpr (one_lt_card_iff_nontrivial.mp ht2)
    · rw [card_erase_of_mem hb]
      omega

end LinearOrder
