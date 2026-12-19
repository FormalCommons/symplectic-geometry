/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Product
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pure
import SymplecticGeometry.Order.Prod.Chain

/-!
# Top simplices of staircase products are connected through codimension-one simplices

Let `K` and `L` be pre-complexes on linearly ordered vertex types, with faces of at most `k + 1`
and `l + 1` vertices. If any two `k`-simplices of `K` are joined by a chain of `k`-simplices in
which consecutive ones share a `(k - 1)`-simplex (`PreAbstractSimplicialComplex.FacetAdj`), and
the same holds for the `l`-simplices of `L`, then the same holds for the `(k + l)`-simplices of
the staircase product `K.orderedProd L`, and of `K.orderedProdLex L` on `α ×ₗ β`.

A `(k + l)`-simplex of the product is a chain of `s ×ˢ t` with `k + l + 1` elements, where `s`
and `t` are its projections, a `k`-simplex of `K` and an `l`-simplex of `L`. The proof has two
steps.

* In a fixed `s ×ˢ t`, any two such chains are joined (induction on `#s + #t`). Each contains the
  top corner `(max s, max t)`, and removing it leaves a longest chain in the product with the
  column of `max s` or the row of `max t` removed. A longest chain through the two points next to
  the corner, `(a', max t)` and `(max s, b')`, shares all but one point with a longest chain
  through the other, and joins the two cases.
* If `s` and `s'` share a `(k - 1)`-simplex `u` of `K`, a longest chain of `u ×ˢ t` extends to a
  longest chain of `s ×ˢ t` and to one of `s' ×ˢ t`, which then share a `(k + l - 1)`-simplex; the
  same holds in the second factor.

The cases `k = 0` and `l = 0` are included.

## Main results

* `PreAbstractSimplicialComplex.reflTransGen_facetAdj_orderedProd`,
  `PreAbstractSimplicialComplex.reflTransGen_facetAdj_orderedProdLex`: any two
  `(k + l)`-simplices of the staircase product are joined by a chain of `(k + l)`-simplices in
  which consecutive ones share a `(k + l - 1)`-simplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
-/

public section

open Finset Relation

namespace PreAbstractSimplicialComplex

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- Adjacent `n`-simplices of `K.orderedProd L` that both lie in `s ×ˢ t`. -/
private def FacetAdjIn (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (n : ℕ) (s : Finset α) (t : Finset β) (σ σ' : Finset (α × β)) : Prop :=
  (K.orderedProd L).FacetAdj n σ σ' ∧ σ ⊆ s ×ˢ t ∧ σ' ⊆ s ×ˢ t

private theorem FacetAdjIn.symm {n : ℕ} {s : Finset α} {t : Finset β} {σ σ' : Finset (α × β)}
    (h : FacetAdjIn K L n s t σ σ') : FacetAdjIn K L n s t σ' σ :=
  ⟨by
    obtain ⟨η, hη, hηc, h1, h2⟩ := facetAdj_iff.mp h.1
    exact facetAdj_iff.mpr ⟨η, hη, hηc, h2, h1⟩, h.2.2, h.2.1⟩

/-- Adding an upper bound `(a, b) ∈ s ×ˢ t` of `s ×ˢ t` to two adjacent faces of
`K.orderedProd L` in `s ×ˢ t` that miss it gives two adjacent faces. -/
private theorem facetAdjIn_insert {n : ℕ} {s : Finset α} {t : Finset β} {a : α} {b : β}
    (hs : s ∈ K) (ht : t ∈ L) (hab : (a, b) ∈ s ×ˢ t) (hle : ∀ p ∈ s ×ˢ t, p ≤ (a, b))
    {ρ ρ' : Finset (α × β)} (h : (K.orderedProd L).FacetAdj n ρ ρ')
    (hρ : ρ ⊆ (s ×ˢ t).erase (a, b)) (hρ' : ρ' ⊆ (s ×ˢ t).erase (a, b)) :
    FacetAdjIn K L (n + 1) s t (insert (a, b) ρ) (insert (a, b) ρ') := by
  have ins : ∀ μ ⊆ (s ×ˢ t).erase (a, b), μ ∈ K.orderedProd L →
      insert (a, b) μ ∈ K.orderedProd L ∧ insert (a, b) μ ⊆ s ×ˢ t ∧
        (insert (a, b) μ).card = μ.card + 1 := by
    intro μ hμ hμP
    have hsub : insert (a, b) μ ⊆ s ×ˢ t := insert_subset hab (hμ.trans (erase_subset _ _))
    refine ⟨mem_orderedProd_of_subset_product hs ht hsub (insert_nonempty _ _) ?_, hsub,
      card_insert_of_notMem fun h => notMem_erase _ _ (hμ h)⟩
    rw [coe_insert]
    exact (mem_orderedProd_iff.mp hμP).2.2.insert fun p hp _ =>
      Or.inr (hle p (erase_subset _ _ (hμ (mem_coe.mp hp))))
  obtain ⟨η, hη, hηc, hρm, hρ'm⟩ := facetAdj_iff.mp h
  obtain ⟨hρP, hρc, hηρ⟩ := mem_cofacets.mp hρm
  obtain ⟨hρ'P, hρ'c, hηρ'⟩ := mem_cofacets.mp hρ'm
  obtain ⟨hη1, -, hη3⟩ := ins η (hηρ.trans hρ) hη
  obtain ⟨hρ1, hρ2, hρ3⟩ := ins ρ hρ hρP
  obtain ⟨hρ'1, hρ'2, hρ'3⟩ := ins ρ' hρ' hρ'P
  exact ⟨facetAdj_iff.mpr ⟨insert (a, b) η, hη1, by omega,
    mem_cofacets.mpr ⟨hρ1, by omega, insert_subset_insert _ hηρ⟩,
    mem_cofacets.mpr ⟨hρ'1, by omega, insert_subset_insert _ hηρ'⟩⟩, hρ2, hρ'2⟩

/-- Two chains of `s ×ˢ t` with `#s + #t - 1` elements, for faces `s` of `K` and `t` of `L`, are
joined by a chain of adjacent faces of `K.orderedProd L` in `s ×ˢ t`. -/
private theorem reflTransGen_facetAdjIn {n : ℕ} {s : Finset α} {t : Finset β} (hs : s ∈ K)
    (ht : t ∈ L) (hn : n + 2 = s.card + t.card) {σ σ' : Finset (α × β)} (hσst : σ ⊆ s ×ˢ t)
    (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσc : σ.card = n + 1) (hσ'st : σ' ⊆ s ×ˢ t)
    (hσ' : IsChain (· ≤ ·) (σ' : Set (α × β))) (hσ'c : σ'.card = n + 1) :
    ReflTransGen (FacetAdjIn K L n s t) σ σ' := by
  -- When `s` or `t` has one element, `s ×ˢ t` is the only such chain.
  have eq_product : ∀ {s : Finset α} {t : Finset β} {σ : Finset (α × β)},
      s.card = 1 ∨ t.card = 1 → σ ⊆ s ×ˢ t → σ.card + 1 = s.card + t.card → σ = s ×ˢ t :=
    fun h1 hσst hσc => eq_of_subset_of_card_le hσst
      (by rw [card_product]; rcases h1 with h | h <;> simp [h] <;> omega)
  induction n generalizing s t σ σ' with
  | zero =>
    have := (K.isRelLowerSet_faces hs).1.card_pos
    have := (L.isRelLowerSet_faces ht).1.card_pos
    have h1 : s.card = 1 ∨ t.card = 1 := by omega
    rw [eq_product h1 hσst (by omega), eq_product h1 hσ'st (by omega)]
  | succ m ih =>
  have hsne := (K.isRelLowerSet_faces hs).1
  have htne := (L.isRelLowerSet_faces ht).1
  by_cases h1 : s.card = 1 ∨ t.card = 1
  · rw [eq_product h1 hσst (by omega), eq_product h1 hσ'st (by omega)]
  push Not at h1
  have hs2 : 1 < s.card := lt_of_le_of_ne hsne.card_pos h1.1.symm
  have ht2 : 1 < t.card := lt_of_le_of_ne htne.card_pos h1.2.symm
  set a := s.max' hsne
  set b := t.max' htne
  have ha : a ∈ s := max'_mem _ _
  have hb : b ∈ t := max'_mem _ _
  have hab : (a, b) ∈ s ×ˢ t := mem_product.mpr ⟨ha, hb⟩
  have hle : ∀ p ∈ s ×ˢ t, p ≤ (a, b) := fun p hp =>
    ⟨s.le_max' _ (mem_product.mp hp).1, t.le_max' _ (mem_product.mp hp).2⟩
  have hs₀ : (s.erase a).Nonempty :=
    (s.erase_nonempty ha).mpr (one_lt_card_iff_nontrivial.mp hs2)
  have ht₀ : (t.erase b).Nonempty :=
    (t.erase_nonempty hb).mpr (one_lt_card_iff_nontrivial.mp ht2)
  have hs₀K : s.erase a ∈ K := (K.isRelLowerSet_faces hs).2 (erase_subset _ _) hs₀
  have ht₀L : t.erase b ∈ L := (L.isRelLowerSet_faces ht).2 (erase_subset _ _) ht₀
  have hcs := card_erase_of_mem ha
  have hct := card_erase_of_mem hb
  have hcol : s.erase a ×ˢ t ⊆ (s ×ˢ t).erase (a, b) := fun p hp =>
    mem_erase.mpr ⟨fun h => by simp [h] at hp,
      product_subset_product (erase_subset _ _) subset_rfl hp⟩
  have hrow : s ×ˢ t.erase b ⊆ (s ×ˢ t).erase (a, b) := fun p hp =>
    mem_erase.mpr ⟨fun h => by simp [h] at hp,
      product_subset_product subset_rfl (erase_subset _ _) hp⟩
  -- Longest chains of a smaller product, with the corner `(a, b)` added.
  have lift : ∀ (s' : Finset α) (t' : Finset β), s' ∈ K → t' ∈ L →
      s' ×ˢ t' ⊆ (s ×ˢ t).erase (a, b) → m + 2 = s'.card + t'.card →
      ∀ ρ ρ' : Finset (α × β), ρ ⊆ s' ×ˢ t' → IsChain (· ≤ ·) (ρ : Set (α × β)) →
        ρ.card = m + 1 → ρ' ⊆ s' ×ˢ t' → IsChain (· ≤ ·) (ρ' : Set (α × β)) →
        ρ'.card = m + 1 →
        ReflTransGen (FacetAdjIn K L (m + 1) s t) (insert (a, b) ρ) (insert (a, b) ρ') := by
    intro s' t' hs' ht' hsub hn' ρ ρ' hρ hρch hρc hρ' hρ'ch hρ'c
    exact (ih hs' ht' hn' hρ hρch hρc hρ' hρ'ch hρ'c).lift (insert (a, b)) fun _ _ h =>
      facetAdjIn_insert hs ht hab hle h.1 (h.2.1.trans hsub) (h.2.2.trans hsub)
  -- A longest chain contains the corner, and avoids the column of `a` or the row of `b` off it.
  have peel : ∀ σ : Finset (α × β), σ ⊆ s ×ˢ t → IsChain (· ≤ ·) (σ : Set (α × β)) →
      σ.card = m + 2 → σ = insert (a, b) (σ.erase (a, b)) ∧ (σ.erase (a, b)).card = m + 1 ∧
        IsChain (· ≤ ·) ((σ.erase (a, b) : Finset (α × β)) : Set (α × β)) ∧
        (σ.erase (a, b) ⊆ s.erase a ×ˢ t ∨ σ.erase (a, b) ⊆ s ×ˢ t.erase b) := by
    intro σ hσst hσ hσc
    have hmem : (a, b) ∈ σ := by
      by_contra h
      have hch : IsChain (· ≤ ·) ((insert (a, b) σ : Finset (α × β)) : Set (α × β)) := by
        rw [coe_insert]
        exact hσ.insert fun p hp _ => Or.inr (hle p (hσst (mem_coe.mp hp)))
      have := hch.card_le_of_subset_product (insert_subset hab hσst)
      rw [card_insert_of_notMem h] at this
      omega
    exact ⟨(insert_erase hmem).symm, by rw [card_erase_of_mem hmem]; omega,
      hσ.mono (coe_subset.mpr (erase_subset _ _)),
      hσ.erase_subset_product_erase_or (a := a) (b := b) hσst (fun x hx => s.le_max' x hx)
        (fun y hy => t.le_max' y hy)⟩
  -- Two longest chains, through `(a', b)` and through `(a, b')`, that share all other points.
  obtain ⟨ρ₀, -, hρ₀st, hρ₀, hρ₀c⟩ := IsChain.exists_superset_subset_product_card_eq
    (σ := (∅ : Finset (α × β))) (by simp [IsChain]) (empty_subset _) hs₀ ht₀
  set a' := (s.erase a).max' hs₀
  set b' := (t.erase b).max' ht₀
  have ha' : a' ∈ s.erase a := max'_mem _ _
  have hb' : b' ∈ t.erase b := max'_mem _ _
  have hρ₀s : ρ₀ ⊆ s ×ˢ t :=
    hρ₀st.trans (product_subset_product (erase_subset _ _) (erase_subset _ _))
  have hγ₁st : insert (a', b) ρ₀ ⊆ s.erase a ×ˢ t := insert_subset (mem_product.mpr ⟨ha', hb⟩)
    (hρ₀st.trans (product_subset_product subset_rfl (erase_subset _ _)))
  have hγ₂st : insert (a, b') ρ₀ ⊆ s ×ˢ t.erase b := insert_subset (mem_product.mpr ⟨ha, hb'⟩)
    (hρ₀st.trans (product_subset_product (erase_subset _ _) subset_rfl))
  have hγ₁ : IsChain (· ≤ ·) ((insert (a', b) ρ₀ : Finset (α × β)) : Set (α × β)) := by
    rw [coe_insert]
    refine hρ₀.insert fun p hp _ => Or.inr ?_
    have hp := mem_product.mp (hρ₀st (mem_coe.mp hp))
    exact ⟨(s.erase a).le_max' _ hp.1, t.le_max' _ (erase_subset _ _ hp.2)⟩
  have hγ₂ : IsChain (· ≤ ·) ((insert (a, b') ρ₀ : Finset (α × β)) : Set (α × β)) := by
    rw [coe_insert]
    refine hρ₀.insert fun p hp _ => Or.inr ?_
    have hp := mem_product.mp (hρ₀st (mem_coe.mp hp))
    exact ⟨s.le_max' _ (erase_subset _ _ hp.1), (t.erase b).le_max' _ hp.2⟩
  have hγ₁c : (insert (a', b) ρ₀).card = m + 1 := by
    rw [card_insert_of_notMem fun h => notMem_erase b t (mem_product.mp (hρ₀st h)).2]
    omega
  have hγ₂c : (insert (a, b') ρ₀).card = m + 1 := by
    rw [card_insert_of_notMem fun h => notMem_erase a s (mem_product.mp (hρ₀st h)).1]
    omega
  have hlink : FacetAdjIn K L (m + 1) s t (insert (a, b) (insert (a, b') ρ₀))
      (insert (a, b) (insert (a', b) ρ₀)) := by
    refine facetAdjIn_insert hs ht hab hle ?_ (hγ₂st.trans hrow) (hγ₁st.trans hcol)
    have hρ₀ne : ρ₀.Nonempty := card_pos.mp (by omega)
    exact facetAdj_iff.mpr ⟨ρ₀, mem_orderedProd_of_subset_product hs ht hρ₀s hρ₀ne hρ₀,
      by omega,
      mem_cofacets.mpr ⟨mem_orderedProd_of_subset_product hs ht
        (hγ₂st.trans (product_subset_product subset_rfl (erase_subset _ _)))
        (insert_nonempty _ _) hγ₂, hγ₂c, subset_insert _ _⟩,
      mem_cofacets.mpr ⟨mem_orderedProd_of_subset_product hs ht
        (hγ₁st.trans (product_subset_product (erase_subset _ _) subset_rfl))
        (insert_nonempty _ _) hγ₁, hγ₁c, subset_insert _ _⟩⟩
  -- Every longest chain is joined to the one through `(a', b)`.
  have key : ∀ σ : Finset (α × β), σ ⊆ s ×ˢ t → IsChain (· ≤ ·) (σ : Set (α × β)) →
      σ.card = m + 2 →
      ReflTransGen (FacetAdjIn K L (m + 1) s t) σ (insert (a, b) (insert (a', b) ρ₀)) := by
    intro σ hσst hσ hσc
    obtain ⟨hσeq, hρc, hρ, hcase⟩ := peel σ hσst hσ hσc
    rw [hσeq]
    rcases hcase with h | h
    · exact lift _ _ hs₀K ht hcol (by omega) _ _ h hρ hρc hγ₁st hγ₁ hγ₁c
    · exact (lift _ _ hs ht₀L hrow (by omega) _ _ h hρ hρc hγ₂st hγ₂ hγ₂c).tail hlink
  exact (key σ hσst hσ hσc).trans
    (ReflTransGen.mono (fun _ _ h => FacetAdjIn.symm h) _ _
      (ReflTransGen.swap _ _ (key σ' hσ'st hσ' hσ'c)))

/-- If `s, s'` and `t, t'` are faces of `K` and `L` with `u ⊆ s ∩ s'` and `v ⊆ t ∩ t'` faces with
`#u + #v = #s + #t - 1 = #s' + #t' - 1`, then some chain of `s ×ˢ t` and some chain of `s' ×ˢ t'`,
each with `#s + #t - 1` elements, are adjacent faces of `K.orderedProd L`: they extend a longest
chain of `u ×ˢ v`. -/
private theorem exists_facetAdj_of_subset {n : ℕ} {s s' u : Finset α} {t t' v : Finset β}
    (hs : s ∈ K) (ht : t ∈ L) (hs' : s' ∈ K) (ht' : t' ∈ L) (hu : u ∈ K) (hv : v ∈ L)
    (hus : u ⊆ s) (hus' : u ⊆ s') (hvt : v ⊆ t) (hvt' : v ⊆ t')
    (hn : n + 2 = s.card + t.card) (hn' : n + 2 = s'.card + t'.card)
    (huv : n + 1 = u.card + v.card) :
    ∃ τ τ' : Finset (α × β), τ ⊆ s ×ˢ t ∧ IsChain (· ≤ ·) (τ : Set (α × β)) ∧
      τ.card = n + 1 ∧ τ' ⊆ s' ×ˢ t' ∧ IsChain (· ≤ ·) (τ' : Set (α × β)) ∧
      τ'.card = n + 1 ∧ (K.orderedProd L).FacetAdj n τ τ' := by
  obtain ⟨ρ, hρ, -, hρuv, hρc⟩ :=
    exists_superset_mem_orderedProd hu hv (empty_subset _) (by simp [IsChain])
  have hρch := (mem_orderedProd_iff.mp hρ).2.2
  have ext : ∀ (s' : Finset α) (t' : Finset β), s' ∈ K → t' ∈ L → u ⊆ s' → v ⊆ t' →
      n + 2 = s'.card + t'.card → ∃ τ, ρ ⊆ τ ∧ τ ∈ K.orderedProd L ∧ τ ⊆ s' ×ˢ t' ∧
        IsChain (· ≤ ·) (τ : Set (α × β)) ∧ τ.card = n + 1 := by
    intro s' t' hs' ht' hus' hvt' hn'
    obtain ⟨τ, hρτ, hτst, hτ, hτc⟩ := hρch.exists_superset_subset_product_card_eq
      (hρuv.trans (product_subset_product hus' hvt')) (K.isRelLowerSet_faces hs').1
      (L.isRelLowerSet_faces ht').1
    exact ⟨τ, hρτ, mem_orderedProd_of_subset_product hs' ht' hτst (card_pos.mp (by omega)) hτ,
      hτst, hτ, by omega⟩
  obtain ⟨τ, hρτ, hτP, hτst, hτ, hτc⟩ := ext s t hs ht hus hvt hn
  obtain ⟨τ', hρτ', hτ'P, hτ'st, hτ', hτ'c⟩ := ext s' t' hs' ht' hus' hvt' hn'
  exact ⟨τ, τ', hτst, hτ, hτc, hτ'st, hτ', hτ'c, facetAdj_iff.mpr
    ⟨ρ, hρ, by omega, mem_cofacets.mpr ⟨hτP, hτc, hρτ⟩, mem_cofacets.mpr ⟨hτ'P, hτ'c, hρτ'⟩⟩⟩

/-- Pairs of a `k`-simplex of `K` and an `l`-simplex of `L` that differ by an adjacency in one
factor. -/
private def FactorAdj (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (k l : ℕ) (p q : Finset α × Finset β) : Prop :=
  (K.FacetAdj k p.1 q.1 ∧ p.2 = q.2 ∧ p.2 ∈ L ∧ p.2.card = l + 1) ∨
    (L.FacetAdj l p.2 q.2 ∧ p.1 = q.1 ∧ p.1 ∈ K ∧ p.1.card = k + 1)

/-- Along a chain of pairs of top simplices that differ by an adjacency in one factor, longest
chains of the products of the pairs are joined by adjacent `(k + l)`-simplices. -/
private theorem reflTransGen_of_factorAdj {k l : ℕ} {p q : Finset α × Finset β} (hp₁ : p.1 ∈ K)
    (hp₂ : p.2 ∈ L) (hp₁c : p.1.card = k + 1) (hp₂c : p.2.card = l + 1)
    (h : ReflTransGen (FactorAdj K L k l) p q) {σ σ' : Finset (α × β)}
    (hσst : σ ⊆ p.1 ×ˢ p.2) (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) (hσc : σ.card = k + l + 1)
    (hσ'st : σ' ⊆ q.1 ×ˢ q.2) (hσ' : IsChain (· ≤ ·) (σ' : Set (α × β)))
    (hσ'c : σ'.card = k + l + 1) :
    ReflTransGen ((K.orderedProd L).FacetAdj (k + l)) σ σ' := by
  induction h generalizing σ' with
  | refl =>
    exact ReflTransGen.mono (fun _ _ h => h.1) _ _
      (reflTransGen_facetAdjIn hp₁ hp₂ (by omega) hσst hσ hσc hσ'st hσ' hσ'c)
  | @tail q r _ hqr ih =>
    -- The top simplices `r.1`, `r.2`, and chains of `q.1 ×ˢ q.2` and `r.1 ×ˢ r.2` that are
    -- adjacent.
    obtain ⟨hr₁, hr₂, hr₁c, hr₂c, τ, τ', hτst, hτ, hτc, hτ'st, hτ', hτ'c, hadj⟩ :
        r.1 ∈ K ∧ r.2 ∈ L ∧ r.1.card = k + 1 ∧ r.2.card = l + 1 ∧
        ∃ τ τ' : Finset (α × β), τ ⊆ q.1 ×ˢ q.2 ∧ IsChain (· ≤ ·) (τ : Set (α × β)) ∧
          τ.card = k + l + 1 ∧ τ' ⊆ r.1 ×ˢ r.2 ∧ IsChain (· ≤ ·) (τ' : Set (α × β)) ∧
          τ'.card = k + l + 1 ∧ (K.orderedProd L).FacetAdj (k + l) τ τ' := by
      rcases hqr with ⟨hadj, h2, hq₂, hq₂c⟩ | ⟨hadj, h1, hq₁, hq₁c⟩
      · obtain ⟨u, hu, huc, hq₁m, hr₁m⟩ := facetAdj_iff.mp hadj
        obtain ⟨hq₁, hq₁c, huq⟩ := mem_cofacets.mp hq₁m
        obtain ⟨hr₁, hr₁c, hur⟩ := mem_cofacets.mp hr₁m
        rw [h2] at hq₂ hq₂c ⊢
        exact ⟨hr₁, hq₂, hr₁c, hq₂c, exists_facetAdj_of_subset hq₁ hq₂ hr₁ hq₂ hu hq₂ huq hur
          subset_rfl subset_rfl (by omega) (by omega) (by omega)⟩
      · obtain ⟨v, hv, hvc, hq₂m, hr₂m⟩ := facetAdj_iff.mp hadj
        obtain ⟨hq₂, hq₂c, hvq⟩ := mem_cofacets.mp hq₂m
        obtain ⟨hr₂, hr₂c, hvr⟩ := mem_cofacets.mp hr₂m
        rw [h1] at hq₁ hq₁c ⊢
        exact ⟨hq₁, hr₂, hq₁c, hr₂c, exists_facetAdj_of_subset hq₁ hq₂ hq₁ hr₂ hq₁ hv subset_rfl
          subset_rfl hvq hvr (by omega) (by omega) (by omega)⟩
    exact ((ih hτst hτ hτc).tail hadj).trans (ReflTransGen.mono (fun _ _ h => h.1) _ _
      (reflTransGen_facetAdjIn hr₁ hr₂ (by omega) hτ'st hτ' hτ'c hσ'st hσ' hσ'c))

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, any two `k`-simplices
of `K` are joined by a chain of `k`-simplices in which consecutive ones share a `(k - 1)`-simplex,
and the same holds for the `l`-simplices of `L`, then any two `(k + l)`-simplices of the staircase
product `K.orderedProd L` are joined by a chain of `(k + l)`-simplices in which consecutive ones
share a `(k + l - 1)`-simplex. -/
theorem reflTransGen_facetAdj_orderedProd {k l : ℕ} (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1)
    (hKc : ∀ s ∈ K, s.card = k + 1 → ∀ s' ∈ K, s'.card = k + 1 →
      ReflTransGen (K.FacetAdj k) s s')
    (hLc : ∀ t ∈ L, t.card = l + 1 → ∀ t' ∈ L, t'.card = l + 1 →
      ReflTransGen (L.FacetAdj l) t t')
    {σ σ' : Finset (α × β)} (hσ : σ ∈ K.orderedProd L) (hσc : σ.card = k + l + 1)
    (hσ' : σ' ∈ K.orderedProd L) (hσ'c : σ'.card = k + l + 1) :
    ReflTransGen ((K.orderedProd L).FacetAdj (k + l)) σ σ' := by
  -- The projections of a `(k + l)`-simplex are a `k`-simplex and an `l`-simplex.
  have proj : ∀ σ ∈ K.orderedProd L, σ.card = k + l + 1 →
      σ ⊆ σ.image Prod.fst ×ˢ σ.image Prod.snd ∧ IsChain (· ≤ ·) (σ : Set (α × β)) ∧
        (σ.image Prod.fst).card = k + 1 ∧ (σ.image Prod.snd).card = l + 1 := by
    intro σ hσ hσc
    obtain ⟨h₁, h₂, hch⟩ := mem_orderedProd_iff.mp hσ
    have hsub : σ ⊆ σ.image Prod.fst ×ˢ σ.image Prod.snd := fun p hp =>
      mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
    have := hch.card_le_of_subset_product hsub
    have := hK _ h₁
    have := hL _ h₂
    exact ⟨hsub, hch, by omega, by omega⟩
  obtain ⟨hσst, hσch, hσ₁, hσ₂⟩ := proj σ hσ hσc
  obtain ⟨hσ'st, hσ'ch, hσ'₁, hσ'₂⟩ := proj σ' hσ' hσ'c
  obtain ⟨h₁, h₂, -⟩ := mem_orderedProd_iff.mp hσ
  obtain ⟨h'₁, h'₂, -⟩ := mem_orderedProd_iff.mp hσ'
  -- Move the first projection along `K`, then the second along `L`.
  have hpath : ReflTransGen (FactorAdj K L k l) (σ.image Prod.fst, σ.image Prod.snd)
      (σ'.image Prod.fst, σ'.image Prod.snd) :=
    ((hKc _ h₁ hσ₁ _ h'₁ hσ'₁).lift (fun s => (s, σ.image Prod.snd)) fun _ _ h =>
      Or.inl ⟨h, rfl, h₂, hσ₂⟩).trans
    ((hLc _ h₂ hσ₂ _ h'₂ hσ'₂).lift (fun t => (σ'.image Prod.fst, t)) fun _ _ h =>
      Or.inr ⟨h, rfl, h'₁, hσ'₁⟩)
  exact reflTransGen_of_factorAdj h₁ h₂ hσ₁ hσ₂ hpath hσst hσch hσc hσ'st hσ'ch hσ'c

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, any two `k`-simplices
of `K` are joined by a chain of `k`-simplices in which consecutive ones share a `(k - 1)`-simplex,
and the same holds for the `l`-simplices of `L`, then any two `(k + l)`-simplices of the staircase
product `K.orderedProdLex L` on `α ×ₗ β` are joined by a chain of `(k + l)`-simplices in which
consecutive ones share a `(k + l - 1)`-simplex. -/
theorem reflTransGen_facetAdj_orderedProdLex {k l : ℕ} (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1)
    (hKc : ∀ s ∈ K, s.card = k + 1 → ∀ s' ∈ K, s'.card = k + 1 →
      ReflTransGen (K.FacetAdj k) s s')
    (hLc : ∀ t ∈ L, t.card = l + 1 → ∀ t' ∈ L, t'.card = l + 1 →
      ReflTransGen (L.FacetAdj l) t t')
    {σ σ' : Finset (α ×ₗ β)} (hσ : σ ∈ K.orderedProdLex L) (hσc : σ.card = k + l + 1)
    (hσ' : σ' ∈ K.orderedProdLex L) (hσ'c : σ'.card = k + l + 1) :
    ReflTransGen ((K.orderedProdLex L).FacetAdj (k + l)) σ σ' := by
  -- Relabel through `toLex`, which keeps faces, cardinalities and inclusions.
  have hcard : ∀ ρ : Finset (α × β), (ρ.image toLex).card = ρ.card := fun ρ =>
    card_image_of_injective _ toLex.injective
  have hback : ∀ ρ : Finset (α ×ₗ β), (ρ.image ofLex).image toLex = ρ := fun ρ => by
    rw [image_image]
    exact (image_congr fun x _ => toLex_ofLex x).trans image_id
  have hrel := reflTransGen_facetAdj_orderedProd hK hL hKc hLc (mem_orderedProdLex_iff.mp hσ)
    (by rw [card_image_of_injective _ ofLex.injective, hσc])
    (mem_orderedProdLex_iff.mp hσ') (by rw [card_image_of_injective _ ofLex.injective, hσ'c])
  rw [← hback σ, ← hback σ']
  refine hrel.lift (fun ρ => ρ.image toLex) fun ρ ρ' h => ?_
  obtain ⟨η, hη, hηc, hρm, hρ'm⟩ := facetAdj_iff.mp h
  obtain ⟨hρ, hρc, hηρ⟩ := mem_cofacets.mp hρm
  obtain ⟨hρ', hρ'c, hηρ'⟩ := mem_cofacets.mp hρ'm
  exact facetAdj_iff.mpr ⟨η.image toLex, image_toLex_mem_orderedProdLex_iff.mpr hη,
    by rw [hcard, hηc],
    mem_cofacets.mpr ⟨image_toLex_mem_orderedProdLex_iff.mpr hρ, by rw [hcard, hρc],
      image_subset_image hηρ⟩,
    mem_cofacets.mpr ⟨image_toLex_mem_orderedProdLex_iff.mpr hρ', by rw [hcard, hρ'c],
      image_subset_image hηρ'⟩⟩

end PreAbstractSimplicialComplex

end
