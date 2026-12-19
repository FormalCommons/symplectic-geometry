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
the step behind the purity of the staircase triangulation of a product of simplices. It also shows
that no chain is longer, that the coordinates of a chain of that length run through all of `s`
and `t`, and that adding one element `a` to `s` lengthens such a chain in exactly one way.

## Main results

* `IsChain.exists_superset_subset_product_card_eq`: every chain of `s ×ˢ t` lies in a chain of
  `s ×ˢ t` with `#s + #t - 1` elements.
* `IsChain.card_add_one_le_card_add_card`: a chain of `s ×ˢ t` has at most `#s + #t - 1`
  elements.
* `IsChain.image_fst_eq_of_card_add_one_eq`, `IsChain.image_snd_eq_of_card_add_one_eq`: the
  projections of a chain with `#s + #t - 1` elements are `s` and `t`.
* `IsChain.existsUnique_insert_superset_card_eq`: for `a ∉ s`, such a chain lies in exactly one
  chain of `(insert a s) ×ˢ t` with one element more, and
  `IsChain.exists_mem_insert_eq_of_card_eq_add_one` says that it adds a point `(a, b)`.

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

/-- The number of elements of `u` below `x` is monotone in `x`. -/
private theorem card_filter_lt_le_card_filter_lt {γ : Type*} [LinearOrder γ] (u : Finset γ)
    {x x' : γ} (h : x ≤ x') : #{z ∈ u | z < x} ≤ #{z ∈ u | z < x'} :=
  card_le_card <| monotone_filter_right u fun _ _ hz => hz.trans_le h

/-- The number of elements of `u` below `x` grows strictly from one element `x` of `u` to a
larger `x'`. -/
private theorem card_filter_lt_lt_card_filter_lt {γ : Type*} [LinearOrder γ] {u : Finset γ}
    {x x' : γ} (hx : x ∈ u) (h : x < x') : #{z ∈ u | z < x} < #{z ∈ u | z < x'} :=
  card_lt_card <| (ssubset_iff_of_subset (monotone_filter_right u fun _ _ hz => hz.trans h)).mpr
    ⟨x, by simp [hx, h], by simp⟩

/-- An element `x` of `u` has fewer than `#u` elements of `u` below it. -/
private theorem card_filter_lt_lt_card {γ : Type*} [LinearOrder γ] {u : Finset γ} {x : γ}
    (hx : x ∈ u) : #{z ∈ u | z < x} < #u :=
  card_lt_card <| (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x, hx, by simp⟩

/-- A chain of `s ×ˢ t`, for the coordinatewise order, has at most `#s + #t - 1` elements, when `s`
is nonempty. Along the chain the sum of the ranks of the two coordinates in `s` and `t` strictly
increases, and it takes values between `0` and `#s + #t - 2`. -/
theorem IsChain.card_add_one_le_card_add_card {s : Finset α} {t : Finset β}
    {σ : Finset (α × β)} (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t)
    (hs : s.Nonempty) : σ.card + 1 ≤ s.card + t.card := by
  classical
  -- The rank of `p`: the number of elements of `s` below `p.1` plus those of `t` below `p.2`.
  let f : α × β → ℕ := fun p => #{x ∈ s | x < p.1} + #{y ∈ t | y < p.2}
  have hlt : ∀ p ∈ σ, ∀ q ∈ σ, p < q → f p < f q := by
    intro p hp q _ hpq
    have hp' := mem_product.mp (hσst hp)
    rcases lt_or_eq_of_le hpq.le.1 with h1 | h1
    · exact Nat.add_lt_add_of_lt_of_le (card_filter_lt_lt_card_filter_lt hp'.1 h1)
        (card_filter_lt_le_card_filter_lt t hpq.le.2)
    · have h2 : p.2 < q.2 := lt_of_le_of_ne hpq.le.2 fun h2 => hpq.ne (Prod.ext h1 h2)
      exact Nat.add_lt_add_of_le_of_lt (h1 ▸ le_rfl)
        (card_filter_lt_lt_card_filter_lt hp'.2 h2)
  have hmaps : Set.MapsTo f σ (range (s.card + t.card - 1)) := by
    intro p hp
    have hp' := mem_product.mp (hσst (mem_coe.mp hp))
    have := card_filter_lt_lt_card hp'.1
    have := card_filter_lt_lt_card hp'.2
    simp only [f, coe_range, Set.mem_Iio]
    omega
  have hinj : Set.InjOn f σ := by
    intro p hp q hq hfpq
    by_contra hpq
    rcases hσ hp hq hpq with h | h
    · exact (hlt p hp q hq (lt_of_le_of_ne h hpq)).ne hfpq
    · exact (hlt q hq p hp (lt_of_le_of_ne h (Ne.symm hpq))).ne hfpq.symm
  have := card_le_card_of_injOn f hmaps hinj
  rw [card_range] at this
  have := hs.card_pos
  omega

/-- A chain of `s ×ˢ t` with `#s + #t - 1` elements passes through every element of `s` in its
first coordinate, when `s` and `t` are nonempty. -/
theorem IsChain.image_fst_eq_of_card_add_one_eq {s : Finset α} {t : Finset β}
    {σ : Finset (α × β)} (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t)
    (hs : s.Nonempty) (ht : t.Nonempty) (hcard : σ.card + 1 = s.card + t.card) :
    σ.image Prod.fst = s := by
  have hfst : σ.image Prod.fst ⊆ s := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hσst hp)).1
  have hsnd : σ.image Prod.snd ⊆ t := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    exact (mem_product.mp (hσst hp)).2
  have hσne : σ.Nonempty := card_pos.mp (by have := hs.card_pos; have := ht.card_pos; omega)
  have := hσ.card_add_one_le_card_add_card (subset_product (s := σ)) (hσne.image _)
  exact eq_of_subset_of_card_le hfst (by have := card_le_card hsnd; omega)

/-- A chain of `s ×ˢ t` with `#s + #t - 1` elements passes through every element of `t` in its
second coordinate, when `s` and `t` are nonempty. -/
theorem IsChain.image_snd_eq_of_card_add_one_eq {s : Finset α} {t : Finset β}
    {σ : Finset (α × β)} (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t)
    (hs : s.Nonempty) (ht : t.Nonempty) (hcard : σ.card + 1 = s.card + t.card) :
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
    ht hs (by rw [card_image_of_injective _ Prod.swap_injective]; omega)
  rwa [image_image] at h

/-- Let `σ` be a chain of `s ×ˢ t` with `#s + #t - 1` elements, and `a ∉ s`. A chain `ρ` of
`(insert a s) ×ˢ t` that contains `σ` and has one element more is `σ` with one point `(a, b)`
added, for some `b ∈ t`. -/
theorem IsChain.exists_mem_insert_eq_of_card_eq_add_one {s : Finset α} {t : Finset β}
    {σ ρ : Finset (α × β)} (hρ : IsChain (· ≤ ·) (ρ : Set (α × β))) (hσst : σ ⊆ s ×ˢ t)
    (ht : t.Nonempty) (hcard : σ.card + 1 = s.card + t.card) {a : α} (ha : a ∉ s) (hσρ : σ ⊆ ρ)
    (hρst : ρ ⊆ insert a s ×ˢ t) (hρc : ρ.card = σ.card + 1) :
    ∃ b ∈ t, insert (a, b) σ = ρ := by
  classical
  obtain ⟨p, -, rfl⟩ := exists_eq_insert_iff.mpr ⟨hσρ, hρc.symm⟩
  have himage := hρ.image_fst_eq_of_card_add_one_eq hρst (insert_nonempty _ _) ht
    (by rw [hρc, card_insert_of_notMem ha]; omega)
  obtain ⟨q, hq, hqa⟩ := mem_image.mp (himage ▸ mem_insert_self a s)
  rcases mem_insert.mp hq with rfl | hq
  · exact ⟨q.2, (mem_product.mp (hρst (mem_insert_self _ _))).2, by rw [← hqa]⟩
  · exact absurd (hqa ▸ (mem_product.mp (hσst hq)).1) ha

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
  obtain ⟨b, -, rfl⟩ := hτ.exists_mem_insert_eq_of_card_eq_add_one hσst ht hcard ha hστ hτst hτc'
  rintro ρ ⟨hσρ, hρst, hρ, hρc⟩
  obtain ⟨b', hb', rfl⟩ := hρ.exists_mem_insert_eq_of_card_eq_add_one hσst ht hcard ha hσρ hρst hρc
  by_contra hne
  have hbb' : b ≠ b' := fun h => hne (h ▸ rfl)
  -- Otherwise `σ` with both `(a, b)` and `(a, b')` is a chain of `(insert a s) ×ˢ t` that is
  -- too long.
  have hchain : IsChain (· ≤ ·)
      ((insert (a, b) (insert (a, b') σ) : Finset (α × β)) : Set (α × β)) := by
    rw [coe_insert]
    refine hρ.insert fun r hr hne' => ?_
    rcases mem_insert.mp (mem_coe.mp hr) with rfl | hr
    · exact (le_total b b').imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨le_rfl, h⟩
    · rw [coe_insert] at hτ
      exact hτ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (mem_coe.mpr hr)) hne'
  have hlen := hchain.card_add_one_le_card_add_card
    (insert_subset (hτst (mem_insert_self _ _)) hρst) (insert_nonempty _ _)
  have hbσ : (a, b) ∉ insert (a, b') σ := fun h =>
    (mem_insert.mp h).elim (fun h => hbb' (Prod.ext_iff.mp h).2) fun h => hfst _ h rfl
  rw [card_insert_of_notMem hbσ, card_insert_of_notMem (fun h => hfst _ h rfl),
    card_insert_of_notMem ha] at hlen
  omega
