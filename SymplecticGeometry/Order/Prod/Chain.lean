/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Order.Chain

/-!
# Long chains in a product of two finite linear orders

For finite nonempty subsets `s` of a linear order `α` and `t` of a linear order `β`, a chain of
`s ×ˢ t` for the coordinatewise order is a monotone lattice path, possibly with gaps. This file
shows that every such chain extends to one with `#s + #t - 1` elements, a lattice path from
`(min s, min t)` to `(max s, max t)` that moves one step in one coordinate at a time. This is
the step behind the purity of the staircase triangulation of a product of simplices. It also shows
that the coordinates of a chain of that length run through all of `s` and `t`, and that adding
one element `a` to `s` lengthens such a chain in exactly one way, while a chain with one element
fewer whose coordinates still run through all of `s` and `t` lengthens in exactly two ways, the
two corners of its one diagonal step. The bound on the size of a
chain and the facts about its top corner and its coordinates hold for partial orders.

## Main results

* `IsChain.card_le_of_subset_product`: a chain of `s ×ˢ t` has at most `#s + #t - 1` elements.
* `IsChain.mem_of_insert_of_card_add_one_eq`: a chain of `s ×ˢ t` with `#s + #t - 1` elements
  contains each point of `s ×ˢ t` that is comparable with all of its elements.
* `IsChain.exists_strictMono_val_add_val_eq`: in `Fin (p + 1) × Fin (q + 1)`, the sum of the
  coordinates numbers the elements of a chain with `p + q + 1` elements from `0` to `p + q`.
* `IsChain.mem_of_subset_product_of_card_eq`: a chain of `s ×ˢ t` with `#s + #t - 1` elements
  contains each upper bound of `s ×ˢ t` in `s ×ˢ t`.
* `IsChain.erase_subset_product_erase_or`: a chain of `s ×ˢ t` with an upper bound `(a, b)`
  removed avoids the column of `a` or the row of `b`.
* `IsChain.exists_superset_subset_product_card_eq`: every chain of `s ×ˢ t` lies in a chain of
  `s ×ˢ t` with `#s + #t - 1` elements.
* `IsChain.image_fst_eq_of_card_add_one_eq`, `IsChain.image_snd_eq_of_card_add_one_eq`: the
  projections of a chain with `#s + #t - 1` elements are `s` and `t`.
* `IsChain.existsUnique_insert_superset_card_eq`: for `a ∉ s`, such a chain lies in exactly one
  chain of `(insert a s) ×ˢ t` with one element more, and
  `IsChain.exists_mem_insert_eq_of_card_eq_add_one` says that it adds a point `(a, b)`.
* `IsChain.exists_superset_card_eq_eq_pair`: a chain of `s ×ˢ t` with `#s + #t - 2` elements
  whose projections are `s` and `t` has a step `u → v` that moves both coordinates, and the chains
  of `s ×ˢ t` with one element more that contain it add `(u.1, v.2)` or `(v.1, u.2)`;
  `IsChain.ncard_superset_card_eq_two` counts them.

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

/-- A chain of `s ×ˢ t` with `#s + #t - 1` elements, for the coordinatewise order, cannot be
lengthened inside `s ×ˢ t`: if adding a point `p` of `s ×ˢ t` to `ρ` gives a chain, then `p` is
already in `ρ`. -/
theorem IsChain.mem_of_insert_of_card_add_one_eq {s : Finset α} {t : Finset β}
    {ρ : Finset (α × β)} {p : α × β} (h : IsChain (· ≤ ·) (insert p (ρ : Set (α × β))))
    (hρst : ρ ⊆ s ×ˢ t) (hp : p ∈ s ×ˢ t) (hρc : ρ.card + 1 = s.card + t.card) : p ∈ ρ := by
  classical
  by_contra hpρ
  have := IsChain.card_le_of_subset_product (σ := insert p ρ) (by rwa [coe_insert])
    (insert_subset hp hρst)
  rw [card_insert_of_notMem hpρ] at this
  omega

/-- A chain of `Fin (p + 1) × Fin (q + 1)` with `p + q + 1` elements, for the coordinatewise order,
is listed in increasing order by the sum of the coordinates, which takes each value from `0` to
`p + q` once: there is a strictly monotone `r : Fin (p + q + 1) → Fin (p + 1) × Fin (q + 1)` with
values in the chain whose `k`-th value has coordinates of sum `k`. -/
theorem IsChain.exists_strictMono_val_add_val_eq {p q : ℕ}
    {ρ : Finset (Fin (p + 1) × Fin (q + 1))}
    (hρ : IsChain (· ≤ ·) (ρ : Set (Fin (p + 1) × Fin (q + 1)))) (hρc : #ρ = p + q + 1) :
    ∃ r : Fin (p + q + 1) → Fin (p + 1) × Fin (q + 1), StrictMono r ∧ (∀ k, r k ∈ ρ) ∧
      ∀ k, (r k).1.val + (r k).2.val = k := by
  let f : Fin (p + 1) × Fin (q + 1) → ℕ := fun r ↦ r.1.val + r.2.val
  have hf : StrictMono f := fun r r' h ↦ by
    rcases Prod.lt_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · simp only [f, Fin.lt_def, Fin.le_def] at *; omega
  have hsurj : Set.SurjOn f ρ (range (p + q + 1) : Finset ℕ) :=
    surjOn_of_injOn_of_card_le f (fun r _ ↦ by simp only [coe_range, Set.mem_Iio, f]; omega)
      (hρ.injOn_of_strictMonoOn (hf.strictMonoOn _)) (by simp [hρc])
  choose r hrρ hrk using fun k : Fin (p + q + 1) ↦ hsurj (mem_coe.2 (mem_range.2 k.isLt))
  refine ⟨r, strictMono_of_le_iff_le fun k k' ↦ ?_, hrρ, hrk⟩
  rw [hρ.le_iff_le_of_strictMonoOn (hf.strictMonoOn _) (hrρ k) (hrρ k'), hrk, hrk, Fin.le_def]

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
  exact (hσ.insert fun p hp _ => Or.inr ⟨ha _ (mem_product.mp (hσst hp)).1,
    hb _ (mem_product.mp (hσst hp)).2⟩).mem_of_insert_of_card_add_one_eq hσst
    (mem_product.mpr ⟨has, hbt⟩) hσc

/-- A chain of `s ×ˢ t` with `#s + #t - 1` elements passes through every element of `s` in its
first coordinate, when `t` is nonempty. -/
theorem IsChain.image_fst_eq_of_card_add_one_eq [DecidableEq α] {s : Finset α} {t : Finset β}
    {σ : Finset (α × β)} (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t)
    (ht : t.Nonempty) (hcard : σ.card + 1 = s.card + t.card) :
    σ.image Prod.fst = s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp_all
  have hfst : σ.image Prod.fst ⊆ s := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hσst hp)).1
  have hsnd : σ.image Prod.snd ⊆ t := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    exact (mem_product.mp (hσst hp)).2
  have hσne : σ.Nonempty := card_pos.mp (by have := hs.card_pos; have := ht.card_pos; omega)
  have := hσ.card_le_of_subset_product (subset_product (s := σ))
  have := (hσne.image Prod.fst).card_pos
  have := (hσne.image Prod.snd).card_pos
  exact eq_of_subset_of_card_le hfst (by have := card_le_card hsnd; omega)

/-- A chain of `s ×ˢ t` with `#s + #t - 1` elements passes through every element of `t` in its
second coordinate, when `s` is nonempty. -/
theorem IsChain.image_snd_eq_of_card_add_one_eq [DecidableEq β] {s : Finset α} {t : Finset β}
    {σ : Finset (α × β)} (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t)
    (hs : s.Nonempty) (hcard : σ.card + 1 = s.card + t.card) :
    σ.image Prod.snd = t := by
  classical
  -- Swap the coordinates and apply `IsChain.image_fst_eq_of_card_add_one_eq`.
  have hswap : IsChain (· ≤ ·) ((σ.image Prod.swap : Finset (β × α)) : Set (β × α)) := by
    rw [coe_image]
    exact Monotone.isChain_image (fun _ _ h => Prod.swap_le_swap.mpr h) hσ
  have h := hswap.image_fst_eq_of_card_add_one_eq (s := t) (t := s)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      have := mem_product.mp (hσst hq)
      exact mem_product.mpr ⟨this.2, this.1⟩)
    hs (by rw [card_image_of_injective _ Prod.swap_injective]; omega)
  rwa [image_image] at h

/-- Let `σ ⊆ s ×ˢ t` have `#s + #t - 1` elements, and `a ∉ s`. A chain `ρ` of
`(insert a s) ×ˢ t` that contains `σ` and has one element more is `σ` with one point `(a, b)`
added, for some `b ∈ t`. -/
theorem IsChain.exists_mem_insert_eq_of_card_eq_add_one [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β}
    {σ ρ : Finset (α × β)} (hρ : IsChain (· ≤ ·) (ρ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t)
    (hcard : σ.card + 1 = s.card + t.card) {a : α} (ha : a ∉ s) (hσρ : σ ⊆ ρ)
    (hρst : ρ ⊆ insert a s ×ˢ t) (hρc : ρ.card = σ.card + 1) :
    ∃ b ∈ t, insert (a, b) σ = ρ := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp only [product_empty, subset_empty] at hρst
    simp [hρst] at hρc
  obtain ⟨p, -, rfl⟩ := exists_eq_insert_iff.mpr ⟨hσρ, hρc.symm⟩
  have himage := hρ.image_fst_eq_of_card_add_one_eq hρst ht
    (by rw [hρc, card_insert_of_notMem ha]; omega)
  obtain ⟨q, hq, hqa⟩ := mem_image.mp (himage ▸ mem_insert_self a s)
  rcases mem_insert.mp hq with rfl | hq
  · exact ⟨q.2, (mem_product.mp (hρst (mem_insert_self _ _))).2, by rw [← hqa]⟩
  · exact absurd (hqa ▸ (mem_product.mp (hσst hq)).1) ha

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

/-- Let `σ` be a chain of `s ×ˢ t` with `#s + #t - 1` elements, and `a ∉ s`. Then `σ` lies in
exactly one chain of `(insert a s) ×ˢ t` with one element more. -/
theorem IsChain.existsUnique_insert_superset_card_eq {s : Finset α} {t : Finset β}
    {σ : Finset (α × β)} (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t)
    (ht : t.Nonempty) (hcard : σ.card + 1 = s.card + t.card) {a : α} (ha : a ∉ s) :
    ∃! ρ : Finset (α × β), σ ⊆ ρ ∧ ρ ⊆ insert a s ×ˢ t ∧ IsChain (· ≤ ·) (ρ : Set (α × β)) ∧
      ρ.card = σ.card + 1 := by
  classical
  have hσst' : σ ⊆ insert a s ×ˢ t := hσst.trans (product_subset_product (subset_insert _ _) le_rfl)
  have hfst : ∀ p ∈ σ, p.1 ≠ a := fun p hp h => ha (h ▸ (mem_product.mp (hσst hp)).1)
  obtain ⟨τ, hστ, hτst, hτ, hτc⟩ :=
    hσ.exists_superset_subset_product_card_eq hσst' (insert_nonempty _ _) ht
  have hτc' : τ.card = σ.card + 1 := by rw [card_insert_of_notMem ha] at hτc; omega
  refine ⟨τ, ⟨hστ, hτst, hτ, hτc'⟩, ?_⟩
  obtain ⟨b, -, rfl⟩ := hτ.exists_mem_insert_eq_of_card_eq_add_one hσst hcard ha hστ hτst hτc'
  rintro ρ ⟨hσρ, hρst, hρ, hρc⟩
  obtain ⟨b', hb', rfl⟩ := hρ.exists_mem_insert_eq_of_card_eq_add_one hσst hcard ha hσρ hρst hρc
  by_contra hne
  have hbb' : b ≠ b' := fun h => hne (h ▸ rfl)
  -- Otherwise `σ` with both `(a, b)` and `(a, b')` is a chain of `(insert a s) ×ˢ t` that is
  -- too long.
  have hchain : IsChain (· ≤ ·)
      (insert (a, b) ((insert (a, b') σ : Finset (α × β)) : Set (α × β))) := by
    refine hρ.insert fun r hr hne' => ?_
    rcases mem_insert.mp (mem_coe.mp hr) with rfl | hr
    · exact (le_total b b').imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨le_rfl, h⟩
    · rw [coe_insert] at hτ
      exact hτ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (mem_coe.mpr hr)) hne'
  rcases mem_insert.mp (hchain.mem_of_insert_of_card_add_one_eq hρst
    (hτst (mem_insert_self _ _)) (by rw [hρc, card_insert_of_notMem ha]; omega)) with h | h
  · exact hbb' (Prod.ext_iff.mp h).2
  · exact hfst _ h rfl

/-- Let the projections of `τ` be `s` and `t`, and let every element of `τ` lie below `u` or above
`v`. Then a point of `s ×ˢ t` between `u` and `v`, other than them, is `(u.1, v.2)` or
`(v.1, u.2)`. -/
private theorem eq_or_eq_of_forall_le_or_le {s : Finset α} {t : Finset β}
    {τ : Finset (α × β)} {u v p : α × β} (hfst : τ.image Prod.fst = s)
    (hsnd : τ.image Prod.snd = t) (hside : ∀ w ∈ τ, w ≤ u ∨ v ≤ w) (hp : p ∈ s ×ˢ t)
    (hup : u ≤ p) (hpv : p ≤ v) (hpu : p ≠ u) (hpv' : p ≠ v) :
    p = (u.1, v.2) ∨ p = (v.1, u.2) := by
  obtain ⟨w₁, hw₁, hw₁p⟩ := mem_image.mp (hfst ▸ (mem_product.mp hp).1)
  obtain ⟨w₂, hw₂, hw₂p⟩ := mem_image.mp (hsnd ▸ (mem_product.mp hp).2)
  have hp₁ : p.1 = u.1 ∨ p.1 = v.1 := (hside w₁ hw₁).imp
    (fun h => le_antisymm (hw₁p.ge.trans h.1) hup.1) fun h =>
      le_antisymm hpv.1 (h.1.trans hw₁p.le)
  have hp₂ : p.2 = u.2 ∨ p.2 = v.2 := (hside w₂ hw₂).imp
    (fun h => le_antisymm (hw₂p.ge.trans h.2) hup.2) fun h =>
      le_antisymm hpv.2 (h.2.trans hw₂p.le)
  rcases hp₁ with h | h <;> rcases hp₂ with h' | h'
  · exact absurd (Prod.ext h h') hpu
  · exact Or.inl (Prod.ext h h')
  · exact Or.inr (Prod.ext h h')
  · exact absurd (Prod.ext h h') hpv'

/-- A chain `τ` of `s ×ˢ t` with `#s + #t - 2` elements whose projections are `s` and `t` has two
elements `u` and `v` with `u.1 < v.1` and `u.2 < v.2` such that every element of `τ` lies below
`u` or above `v`: `τ` is a lattice path with one step `u → v` that moves both coordinates. -/
private theorem IsChain.exists_lt_lt_forall_le_or_le {s : Finset α} {t : Finset β}
    {τ : Finset (α × β)} (hτ : IsChain (· ≤ ·) (τ : Set (α × β)))
    (hcard : τ.card + 2 = s.card + t.card) (hfst : τ.image Prod.fst = s)
    (hsnd : τ.image Prod.snd = t) :
    ∃ u ∈ τ, ∃ v ∈ τ, u.1 < v.1 ∧ u.2 < v.2 ∧ ∀ w ∈ τ, w ≤ u ∨ v ≤ w := by
  have hτst : τ ⊆ s ×ˢ t := hfst ▸ hsnd ▸ subset_product
  rcases τ.eq_empty_or_nonempty with rfl | hτne
  · simp only [image_empty] at hfst hsnd
    simp [← hfst, ← hsnd] at hcard
  -- Extend `τ` by one point `P` to a chain with `#s + #t - 1` elements.
  obtain ⟨ρ, hτρ, hρst, hρ, hρc⟩ := hτ.exists_superset_subset_product_card_eq hτst
    (hfst ▸ hτne.image _) (hsnd ▸ hτne.image _)
  obtain ⟨P, hPτ, rfl⟩ := exists_eq_insert_iff.mpr ⟨hτρ, by omega⟩
  have hne : ∀ w ∈ τ, w ≠ P := fun w hw h => hPτ (h ▸ hw)
  have hcomp : ∀ w ∈ τ, w ≤ P ∨ P ≤ w := fun w hw =>
    hρ.total (mem_coe.mpr (mem_insert_of_mem hw)) (mem_coe.mpr (mem_insert_self _ _))
  have hP := mem_product.mp (hρst (mem_insert_self _ _))
  obtain ⟨w₁, hw₁, h₁⟩ := mem_image.mp (hfst ▸ hP.1)
  obtain ⟨w₂, hw₂, h₂⟩ := mem_image.mp (hsnd ▸ hP.2)
  -- Some element of `τ` lies below `P`, and some above: otherwise `w₁` and `w₂` are not
  -- comparable.
  have hbelow : (τ.filter (· ≤ P)).Nonempty := by
    by_contra hb
    have hb' : ∀ w ∈ τ, P ≤ w := fun w hw => (hcomp w hw).resolve_left fun h =>
      hb ⟨w, mem_filter.mpr ⟨hw, h⟩⟩
    rcases hτ.total (mem_coe.mpr hw₁) (mem_coe.mpr hw₂) with h | h
    · exact hne w₁ hw₁ (Prod.ext h₁ (le_antisymm (h.2.trans h₂.le) (hb' w₁ hw₁).2))
    · exact hne w₂ hw₂ (Prod.ext (le_antisymm (h.1.trans h₁.le) (hb' w₂ hw₂).1) h₂)
  have habove : (τ.filter (P ≤ ·)).Nonempty := by
    by_contra hb
    have hb' : ∀ w ∈ τ, w ≤ P := fun w hw => (hcomp w hw).resolve_right fun h =>
      hb ⟨w, mem_filter.mpr ⟨hw, h⟩⟩
    rcases hτ.total (mem_coe.mpr hw₁) (mem_coe.mpr hw₂) with h | h
    · exact hne w₂ hw₂ (Prod.ext (le_antisymm (hb' w₂ hw₂).1 (h₁.ge.trans h.1)) h₂)
    · exact hne w₁ hw₁ (Prod.ext h₁ (le_antisymm (hb' w₁ hw₁).2 (h₂.ge.trans h.2)))
  -- `u` is the greatest element of `τ` below `P`, and `v` the least above it.
  obtain ⟨u, hu, humax⟩ := exists_maximal hbelow
  obtain ⟨v, hv, hvmin⟩ := exists_minimal habove
  obtain ⟨huτ, huP⟩ := mem_filter.mp hu
  obtain ⟨hvτ, hPv⟩ := mem_filter.mp hv
  have hside : ∀ w ∈ τ, w ≤ u ∨ v ≤ w := fun w hw => by
    rcases hcomp w hw with h | h
    · exact Or.inl ((hτ.total (mem_coe.mpr hw) (mem_coe.mpr huτ)).elim id
        fun h' => humax (mem_filter.mpr ⟨hw, h⟩) h')
    · exact Or.inr ((hτ.total (mem_coe.mpr hvτ) (mem_coe.mpr hw)).elim id
        fun h' => hvmin (mem_filter.mpr ⟨hw, h⟩) h')
  -- `P` is a corner `(u.1, v.2)` or `(v.1, u.2)`, so `u` and `v` differ in both coordinates.
  have hPc := eq_or_eq_of_forall_le_or_le hfst hsnd hside (hρst (mem_insert_self _ _)) huP hPv
    (hne u huτ).symm (hne v hvτ).symm
  rcases hPc with rfl | rfl
  · exact ⟨u, huτ, v, hvτ, hPv.1.lt_of_ne fun h => hne v hvτ (Prod.ext h.symm rfl),
      huP.2.lt_of_ne fun h => hne u huτ (Prod.ext rfl h), hside⟩
  · exact ⟨u, huτ, v, hvτ, huP.1.lt_of_ne fun h => hne u huτ (Prod.ext h rfl),
      hPv.2.lt_of_ne fun h => hne v hvτ (Prod.ext rfl h.symm), hside⟩

/-- Let `τ` be a chain of `s ×ˢ t` with `#s + #t - 2` elements whose projections are `s` and `t`.
Then `τ` has elements `u` and `v` with `u.1 < v.1` and `u.2 < v.2` such that the chains of
`s ×ˢ t` that contain `τ` and have one element more are exactly `insert (u.1, v.2) τ` and
`insert (v.1, u.2) τ`. -/
theorem IsChain.exists_superset_card_eq_eq_pair {s : Finset α} {t : Finset β}
    {τ : Finset (α × β)} (hτ : IsChain (· ≤ ·) (τ : Set (α × β)))
    (hcard : τ.card + 2 = s.card + t.card) (hfst : τ.image Prod.fst = s)
    (hsnd : τ.image Prod.snd = t) :
    ∃ u ∈ τ, ∃ v ∈ τ, u.1 < v.1 ∧ u.2 < v.2 ∧
      {ρ : Finset (α × β) | τ ⊆ ρ ∧ ρ ⊆ s ×ˢ t ∧ IsChain (· ≤ ·) (ρ : Set (α × β)) ∧
        ρ.card = τ.card + 1} = {insert (u.1, v.2) τ, insert (v.1, u.2) τ} := by
  have hτst : τ ⊆ s ×ˢ t := hfst ▸ hsnd ▸ subset_product
  obtain ⟨u, hu, v, hv, h₁, h₂, hside⟩ := hτ.exists_lt_lt_forall_le_or_le hcard hfst hsnd
  refine ⟨u, hu, v, hv, h₁, h₂, ?_⟩
  have hus := mem_product.mp (hτst hu)
  have hvs := mem_product.mp (hτst hv)
  -- A point between `u` and `v` is comparable with every element of `τ`, and is in `τ` only if it
  -- is `u` or `v`.
  have hcomp : ∀ p, u ≤ p → p ≤ v → ∀ w ∈ τ, p ≠ w → p ≤ w ∨ w ≤ p := fun p hup hpv w hw _ =>
    (hside w hw).symm.imp hpv.trans (·.trans hup)
  have hnot : ∀ p, p ≠ u → p ≠ v → u ≤ p → p ≤ v → p ∉ τ := fun p hpu hpv hup hpv' hp =>
    (hside p hp).elim (fun h => hpu (le_antisymm h hup)) fun h => hpv (le_antisymm hpv' h)
  have hR₁ : (u.1, v.2) ∈ s ×ˢ t := mem_product.mpr ⟨hus.1, hvs.2⟩
  have hR₂ : (v.1, u.2) ∈ s ×ˢ t := mem_product.mpr ⟨hvs.1, hus.2⟩
  have hR₁u : ((u.1, v.2) : α × β) ≠ u := fun h => h₂.ne' (Prod.ext_iff.mp h).2
  have hR₁v : ((u.1, v.2) : α × β) ≠ v := fun h => h₁.ne (Prod.ext_iff.mp h).1
  have hR₂u : ((v.1, u.2) : α × β) ≠ u := fun h => h₁.ne' (Prod.ext_iff.mp h).1
  have hR₂v : ((v.1, u.2) : α × β) ≠ v := fun h => h₂.ne (Prod.ext_iff.mp h).2
  have huR₁ : u ≤ (u.1, v.2) := ⟨le_rfl, h₂.le⟩
  have hR₁v' : ((u.1, v.2) : α × β) ≤ v := ⟨h₁.le, le_rfl⟩
  have huR₂ : u ≤ (v.1, u.2) := ⟨h₁.le, le_rfl⟩
  have hR₂v' : ((v.1, u.2) : α × β) ≤ v := ⟨le_rfl, h₂.le⟩
  -- Adding a point between `u` and `v`, other than them, gives a chain with one element more.
  have hfill : ∀ p ∈ s ×ˢ t, p ≠ u → p ≠ v → u ≤ p → p ≤ v →
      τ ⊆ insert p τ ∧ insert p τ ⊆ s ×ˢ t ∧
        IsChain (· ≤ ·) ((insert p τ : Finset (α × β)) : Set (α × β)) ∧
        (insert p τ).card = τ.card + 1 := fun p hp hpu hpv hup hpv' =>
    ⟨subset_insert _ _, insert_subset hp hτst, by
      rw [coe_insert]; exact hτ.insert fun w hw => hcomp p hup hpv' w (mem_coe.mp hw),
      card_insert_of_notMem (hnot p hpu hpv hup hpv')⟩
  -- A point `p ≠ (u.1, v.2)` comparable with `(u.1, v.2)` and with `τ` leaves room for
  -- `(u.1, v.2)` too, and gives a chain that is too long.
  have hlong : ∀ p ∈ s ×ˢ t, p ∉ τ →
      IsChain (· ≤ ·) ((insert p τ : Finset (α × β)) : Set (α × β)) → p ≠ (u.1, v.2) →
      ¬ (p ≤ (u.1, v.2) ∨ (u.1, v.2) ≤ p) := by
    intro p hp hpτ hch hpR hcmp
    have hRp : ((u.1, v.2) : α × β) ∉ insert p τ := by
      rw [mem_insert, not_or]
      exact ⟨Ne.symm hpR, hnot _ hR₁u hR₁v huR₁ hR₁v'⟩
    have hch' : IsChain (· ≤ ·)
        (insert (u.1, v.2) ((insert p τ : Finset (α × β)) : Set (α × β))) := by
      refine hch.insert fun w hw hne => ?_
      rcases mem_insert.mp (mem_coe.mp hw) with rfl | hw
      · exact hcmp.symm
      · exact hcomp _ huR₁ hR₁v' w hw hne
    exact hRp (hch'.mem_of_insert_of_card_add_one_eq (insert_subset hp hτst) hR₁
      (by rw [card_insert_of_notMem hpτ]; omega))
  -- So a chain with one element more adds a point between `u` and `v`.
  have hbetween : ∀ p ∈ s ×ˢ t, p ∉ τ →
      IsChain (· ≤ ·) ((insert p τ : Finset (α × β)) : Set (α × β)) → u ≤ p ∧ p ≤ v := by
    intro p hp hpτ hch
    have hle : ∀ w ∈ τ, w ≤ p ∨ p ≤ w := fun w hw =>
      hch.total (mem_coe.mpr (mem_insert_of_mem hw)) (mem_coe.mpr (mem_insert_self _ _))
    constructor
    · rcases hle u hu with h | h
      · exact h
      · refine absurd (Or.inl (h.trans huR₁)) (hlong p hp hpτ hch fun e => ?_)
        subst e
        exact h₂.not_ge h.2
    · rcases hle v hv with h | h
      · refine absurd (Or.inr (hR₁v'.trans h)) (hlong p hp hpτ hch fun e => ?_)
        subst e
        exact h₁.not_ge h.1
      · exact h
  ext ρ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hτρ, hρst, hρ, hρc⟩
    obtain ⟨p, hpτ, rfl⟩ := exists_eq_insert_iff.mpr ⟨hτρ, hρc.symm⟩
    have hp := hρst (mem_insert_self _ _)
    obtain ⟨hup, hpv⟩ := hbetween p hp hpτ hρ
    rcases eq_or_eq_of_forall_le_or_le hfst hsnd hside hp hup hpv (fun h => hpτ (by rwa [h]))
      (fun h => hpτ (by rwa [h])) with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [hfill _ hR₁ hR₁u hR₁v huR₁ hR₁v', hfill _ hR₂ hR₂u hR₂v huR₂ hR₂v']

/-- A chain of `s ×ˢ t` with `#s + #t - 2` elements whose projections are `s` and `t` lies in
exactly two chains of `s ×ˢ t` with one element more. -/
theorem IsChain.ncard_superset_card_eq_two {s : Finset α} {t : Finset β}
    {τ : Finset (α × β)} (hτ : IsChain (· ≤ ·) (τ : Set (α × β)))
    (hcard : τ.card + 2 = s.card + t.card) (hfst : τ.image Prod.fst = s)
    (hsnd : τ.image Prod.snd = t) :
    {ρ : Finset (α × β) | τ ⊆ ρ ∧ ρ ⊆ s ×ˢ t ∧ IsChain (· ≤ ·) (ρ : Set (α × β)) ∧
      ρ.card = τ.card + 1}.ncard = 2 := by
  obtain ⟨u, -, v, -, h₁, -, hset⟩ := hτ.exists_superset_card_eq_eq_pair hcard hfst hsnd
  -- The chain `insert (u.1, v.2) τ` has one element more than `τ`, so `(u.1, v.2) ∉ τ`.
  have hnot : (u.1, v.2) ∉ τ := fun h => by
    have hmem : insert (u.1, v.2) τ ∈ {ρ : Finset (α × β) | τ ⊆ ρ ∧ ρ ⊆ s ×ˢ t ∧
        IsChain (· ≤ ·) (ρ : Set (α × β)) ∧ ρ.card = τ.card + 1} :=
      hset ▸ Set.mem_insert _ _
    have := hmem.2.2.2
    rw [insert_eq_of_mem h] at this
    omega
  rw [hset, Set.ncard_pair fun h : insert (u.1, v.2) τ = insert (v.1, u.2) τ =>
    h₁.ne (Prod.ext_iff.mp ((insert_inj hnot).mp h)).1]

end LinearOrder
