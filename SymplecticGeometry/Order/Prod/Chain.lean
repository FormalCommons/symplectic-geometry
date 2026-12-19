/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Preorder.Chain

/-!
# Long chains in a product of two finite linear orders

For finite nonempty subsets `s` of a linear order `α` and `t` of a linear order `β`, a chain of
`s ×ˢ t` for the coordinatewise order is a monotone lattice path, possibly with gaps. This file
shows that every such chain extends to one with `#s + #t - 1` elements, a lattice path from
`(min s, min t)` to `(max s, max t)` that moves one step in one coordinate at a time. This is
the step behind the purity of the staircase triangulation of a product of simplices.

## Main results

* `IsChain.exists_superset_subset_product_card_eq`: every chain of `s ×ˢ t` lies in a chain of
  `s ×ˢ t` with `#s + #t - 1` elements.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open Finset

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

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
  by_cases hcase : ∀ p ∈ σ, p ≠ (a, b) → p.1 ≠ a
  · refine step (s.erase a) t (erase_subset _ _) subset_rfl ?_ ht ?_ (by simp) fun p hp => ?_
    · exact (s.erase_nonempty ha).mpr (one_lt_card_iff_nontrivial.mp hs2)
    · rw [card_erase_of_mem ha]
      omega
    · obtain ⟨hpab, hp⟩ := mem_erase.mp hp
      have := mem_product.mp (hσst hp)
      exact mem_product.mpr ⟨mem_erase.mpr ⟨hcase p hp hpab, this.1⟩, this.2⟩
  · push Not at hcase
    obtain ⟨p, hp, hpab, hpa⟩ := hcase
    refine step s (t.erase b) subset_rfl (erase_subset _ _) hs ?_ ?_ (by simp) fun q hq => ?_
    · exact (t.erase_nonempty hb).mpr (one_lt_card_iff_nontrivial.mp ht2)
    · rw [card_erase_of_mem hb]
      omega
    · obtain ⟨hqab, hq⟩ := mem_erase.mp hq
      have hq' := mem_product.mp (hσst hq)
      have hp' := mem_product.mp (hσst hp)
      refine mem_product.mpr ⟨hq'.1, mem_erase.mpr ⟨fun hqb => ?_, hq'.2⟩⟩
      -- `p = (a, p.2)` with `p.2 < b` and `q = (q.1, b)` with `q.1 < a` are not comparable.
      have hp2 : p.2 ≠ b := fun h => hpab (Prod.ext hpa h)
      have hq1 : q.1 ≠ a := fun h => hqab (Prod.ext h hqb)
      have hpq : p ≠ q := fun h => hq1 (h ▸ hpa)
      rcases hσ (mem_coe.mpr hp) (mem_coe.mpr hq) hpq with h | h
      · exact hq1 (le_antisymm (s.le_max' _ hq'.1) (hpa ▸ h.1))
      · exact hp2 (le_antisymm (t.le_max' _ hp'.2) (hqb ▸ h.2))
