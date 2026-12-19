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
# Cofacets of codimension-one simplices of staircase products

Let `K` and `L` be pre-complexes on linearly ordered vertex types whose faces have at most `k + 1`
and `l + 1` vertices, as when `K` is pure of dimension `k` and `L` pure of dimension `l`
(`PreAbstractSimplicialComplex.IsPure.card_le`). This file counts the `(k + l)`-simplices of the
staircase product `K.orderedProd L` that contain a `(k + l - 1)`-simplex `τ`, in terms of the
projections `s' = τ.image Prod.fst` and `t' = τ.image Prod.snd`.

A face of the product is a chain of the product of its projections, so it has at most
`#s' + #t' - 1` vertices (`IsChain.card_le_of_subset_product`). Hence `τ` falls in one of three
cases.

* `#s' = k + 1` and `#t' = l + 1`: the cofacets of `τ` are the chains of `s' ×ˢ t'` with one
  element more, and there are exactly two of them, the two corners of the one diagonal step of
  `τ` (`IsChain.ncard_superset_card_eq_two`).
* `#s' = k` and `#t' = l + 1`: taking the first projection is a bijection from the cofacets of
  `τ` to the `k`-simplices of `K` that contain `s'`, since a longest chain of `s' ×ˢ t'` lies in
  exactly one longest chain of `(insert a s') ×ˢ t'` for each `a ∉ s'`
  (`IsChain.existsUnique_insert_superset_card_eq`).
* `#s' = k + 1` and `#t' = l`: the previous case with the factors swapped
  (`PreAbstractSimplicialComplex.map_orderedProd_swap`).

The same counts hold for `K.orderedProdLex L` on `α ×ₗ β`, since the relabelling `toLex` is
injective (`PreAbstractSimplicialComplex.ncard_cofacets_map_image`). The cases `k = 0` and
`l = 0` are included; there the second or third case does not occur.

## Main results

* `PreAbstractSimplicialComplex.card_image_fst_snd_of_mem_orderedProd`,
  `PreAbstractSimplicialComplex.card_image_fst_snd_of_mem_orderedProdLex`: the three cases for
  the projections of a `(k + l - 1)`-simplex.
* `PreAbstractSimplicialComplex.ncard_cofacets_orderedProd_eq_two`,
  `PreAbstractSimplicialComplex.ncard_cofacets_orderedProdLex_eq_two`: the first case.
* `PreAbstractSimplicialComplex.ncard_cofacets_orderedProd_eq_fst`,
  `PreAbstractSimplicialComplex.ncard_cofacets_orderedProdLex_eq_fst`: the second case.
* `PreAbstractSimplicialComplex.ncard_cofacets_orderedProd_eq_snd`,
  `PreAbstractSimplicialComplex.ncard_cofacets_orderedProdLex_eq_snd`: the third case.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {k l : ℕ}

/-! ### The staircase product on `α × β` -/

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, the projections of a
`(k + l)`-simplex of `K.orderedProd L` are a `k`-simplex of `K` and an `l`-simplex of `L`. -/
theorem card_image_fst_snd_eq_of_mem_orderedProd (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {σ : Finset (α × β)} (hσ : σ ∈ K.orderedProd L)
    (hσc : σ.card = k + l + 1) :
    (σ.image Prod.fst).card = k + 1 ∧ (σ.image Prod.snd).card = l + 1 := by
  obtain ⟨h₁, h₂, hch⟩ := mem_orderedProd_iff.mp hσ
  have := hch.card_le_of_subset_product subset_product
  have := hK _ h₁
  have := hL _ h₂
  omega

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, the projections of a
`(k + l - 1)`-simplex of `K.orderedProd L` have `k + 1` and `l + 1`, `k` and `l + 1`, or `k + 1`
and `l` vertices. -/
theorem card_image_fst_snd_of_mem_orderedProd (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {τ : Finset (α × β)} (hτ : τ ∈ K.orderedProd L)
    (hτc : τ.card = k + l) :
    (τ.image Prod.fst).card = k + 1 ∧ (τ.image Prod.snd).card = l + 1 ∨
      (τ.image Prod.fst).card = k ∧ (τ.image Prod.snd).card = l + 1 ∨
      (τ.image Prod.fst).card = k + 1 ∧ (τ.image Prod.snd).card = l := by
  obtain ⟨h₁, h₂, hch⟩ := mem_orderedProd_iff.mp hτ
  have := hch.card_le_of_subset_product subset_product
  have := hK _ h₁
  have := hL _ h₂
  have := ((K.orderedProd L).isRelLowerSet_faces hτ).1.card_pos
  omega

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, and the projections of
a `(k + l - 1)`-simplex `τ` of `K.orderedProd L` have `k + 1` and `l + 1` vertices, then `τ` lies
in exactly two `(k + l)`-simplices of `K.orderedProd L`. -/
theorem ncard_cofacets_orderedProd_eq_two (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {τ : Finset (α × β)} (hτ : τ ∈ K.orderedProd L)
    (hτc : τ.card = k + l) (hs : (τ.image Prod.fst).card = k + 1)
    (ht : (τ.image Prod.snd).card = l + 1) :
    ((K.orderedProd L).cofacets (k + l) τ).ncard = 2 := by
  obtain ⟨h₁, h₂, hch⟩ := mem_orderedProd_iff.mp hτ
  -- The cofacets of `τ` are the chains of `s' ×ˢ t'` with one element more.
  have heq : (K.orderedProd L).cofacets (k + l) τ =
      {ρ : Finset (α × β) | τ ⊆ ρ ∧ ρ ⊆ τ.image Prod.fst ×ˢ τ.image Prod.snd ∧
        IsChain (· ≤ ·) (ρ : Set (α × β)) ∧ ρ.card = τ.card + 1} := by
    ext σ
    simp only [mem_cofacets, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hσ, hσc, hτσ⟩
      obtain ⟨hσ₁, hσ₂⟩ := card_image_fst_snd_eq_of_mem_orderedProd hK hL hσ hσc
      have e₁ := eq_of_subset_of_card_le (image_subset_image (f := Prod.fst) hτσ) (by omega)
      have e₂ := eq_of_subset_of_card_le (image_subset_image (f := Prod.snd) hτσ) (by omega)
      exact ⟨hτσ, e₁ ▸ e₂ ▸ subset_product, isChain_of_mem_orderedProd hσ, by omega⟩
    · rintro ⟨hτσ, hσst, hσch, hσc⟩
      exact ⟨mem_orderedProd_of_subset_product h₁ h₂ hσst (card_pos.mp (by omega)) hσch,
        by omega, hτσ⟩
  rw [heq]
  exact hch.ncard_superset_card_eq_two (by omega) rfl rfl

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, and the projections of
a `(k + l - 1)`-simplex `τ` of `K.orderedProd L` have `k` and `l + 1` vertices, then `τ` lies in
as many `(k + l)`-simplices of `K.orderedProd L` as its first projection lies in `k`-simplices of
`K`. -/
theorem ncard_cofacets_orderedProd_eq_fst (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {τ : Finset (α × β)} (hτ : τ ∈ K.orderedProd L)
    (hτc : τ.card = k + l) (hs : (τ.image Prod.fst).card = k)
    (ht : (τ.image Prod.snd).card = l + 1) :
    ((K.orderedProd L).cofacets (k + l) τ).ncard = (K.cofacets k (τ.image Prod.fst)).ncard := by
  obtain ⟨-, h₂, hch⟩ := mem_orderedProd_iff.mp hτ
  have htne : (τ.image Prod.snd).Nonempty := card_pos.mp (by omega)
  -- The first projection of a cofacet `σ` of `τ` is a cofacet of `s'`, and its second projection
  -- is `t'`.
  have hcof : ∀ σ ∈ (K.orderedProd L).cofacets (k + l) τ,
      σ.image Prod.fst ∈ K.cofacets k (τ.image Prod.fst) ∧
        σ ⊆ σ.image Prod.fst ×ˢ τ.image Prod.snd := by
    intro σ hσ'
    obtain ⟨hσ, hσc, hτσ⟩ := mem_cofacets.mp hσ'
    obtain ⟨hσ₁, hσ₂⟩ := card_image_fst_snd_eq_of_mem_orderedProd hK hL hσ hσc
    have e₂ := eq_of_subset_of_card_le (image_subset_image (f := Prod.snd) hτσ) (by omega)
    exact ⟨mem_cofacets.mpr ⟨image_fst_mem_of_mem_orderedProd hσ, hσ₁, image_subset_image hτσ⟩,
      e₂ ▸ subset_product⟩
  refine Set.ncard_congr (fun σ _ => σ.image Prod.fst) (fun σ hσ => (hcof σ hσ).1) ?_ ?_
  · -- Two cofacets with the same first projection `insert a s'` are both the unique longest
    -- chain of `(insert a s') ×ˢ t'` that contains `τ`.
    intro σ₁ σ₂ hσ₁ hσ₂ he
    obtain ⟨-, hc, hsS⟩ := mem_cofacets.mp (hcof σ₁ hσ₁).1
    obtain ⟨a, has, hS⟩ := exists_eq_insert_iff.mpr ⟨hsS, by omega⟩
    have hst₁ := (hcof σ₁ hσ₁).2
    have hst₂ := (hcof σ₂ hσ₂).2
    rw [← he, ← hS] at hst₂
    rw [← hS] at hst₁
    obtain ⟨hσ₁, hσ₁c, hτσ₁⟩ := mem_cofacets.mp hσ₁
    obtain ⟨hσ₂, hσ₂c, hτσ₂⟩ := mem_cofacets.mp hσ₂
    have huniq := hch.existsUnique_insert_superset_card_eq subset_product htne (by omega) has
    exact huniq.unique ⟨hτσ₁, hst₁, isChain_of_mem_orderedProd hσ₁, by omega⟩
      ⟨hτσ₂, hst₂, isChain_of_mem_orderedProd hσ₂, by omega⟩
  · -- A cofacet `insert a s'` of `s'` is the first projection of the unique longest chain of
    -- `(insert a s') ×ˢ t'` that contains `τ`.
    intro S hS
    obtain ⟨hSK, hSc, hsS⟩ := mem_cofacets.mp hS
    obtain ⟨a, has, rfl⟩ := exists_eq_insert_iff.mpr ⟨hsS, by omega⟩
    obtain ⟨ρ, ⟨hτρ, hρst, hρch, hρc⟩, -⟩ :=
      hch.existsUnique_insert_superset_card_eq subset_product htne (by omega) has
    refine ⟨ρ, mem_cofacets.mpr ⟨mem_orderedProd_of_subset_product hSK h₂ hρst
      (card_pos.mp (by omega)) hρch, by omega, hτρ⟩, ?_⟩
    exact hρch.image_fst_eq_of_card_add_one_eq hρst htne (by rw [card_insert_of_notMem has]; omega)

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, and the projections of
a `(k + l - 1)`-simplex `τ` of `K.orderedProd L` have `k + 1` and `l` vertices, then `τ` lies in
as many `(k + l)`-simplices of `K.orderedProd L` as its second projection lies in `l`-simplices of
`L`. -/
theorem ncard_cofacets_orderedProd_eq_snd (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {τ : Finset (α × β)} (hτ : τ ∈ K.orderedProd L)
    (hτc : τ.card = k + l) (hs : (τ.image Prod.fst).card = k + 1)
    (ht : (τ.image Prod.snd).card = l) :
    ((K.orderedProd L).cofacets (k + l) τ).ncard = (L.cofacets l (τ.image Prod.snd)).ncard := by
  have hfst : (τ.image Prod.swap).image Prod.fst = τ.image Prod.snd := by
    simp [image_image, Function.comp_def]
  have hsnd : (τ.image Prod.swap).image Prod.snd = τ.image Prod.fst := by
    simp [image_image, Function.comp_def]
  rw [← ncard_cofacets_map_image Prod.swap_injective, map_orderedProd_swap, add_comm k l,
    ← hfst]
  refine ncard_cofacets_orderedProd_eq_fst hL hK (image_swap_mem_orderedProd_iff.mpr hτ)
    ?_ (hfst ▸ ht) (hsnd ▸ hs)
  rw [card_image_of_injective _ Prod.swap_injective, hτc, add_comm]

/-! ### The staircase product on `α ×ₗ β` -/

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, the projections of a
`(k + l - 1)`-simplex of `K.orderedProdLex L` have `k + 1` and `l + 1`, `k` and `l + 1`, or
`k + 1` and `l` vertices. -/
theorem card_image_fst_snd_of_mem_orderedProdLex (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {τ : Finset (α ×ₗ β)} (hτ : τ ∈ K.orderedProdLex L)
    (hτc : τ.card = k + l) :
    ((τ.image ofLex).image Prod.fst).card = k + 1 ∧
        ((τ.image ofLex).image Prod.snd).card = l + 1 ∨
      ((τ.image ofLex).image Prod.fst).card = k ∧
        ((τ.image ofLex).image Prod.snd).card = l + 1 ∨
      ((τ.image ofLex).image Prod.fst).card = k + 1 ∧
        ((τ.image ofLex).image Prod.snd).card = l :=
  card_image_fst_snd_of_mem_orderedProd hK hL (mem_orderedProdLex_iff.mp hτ)
    (by rwa [card_image_of_injective _ ofLex.injective])

/-- A finite set `τ` of vertices of `K.orderedProdLex L` lies in as many `n`-simplices of
`K.orderedProdLex L` as `τ.image ofLex` lies in `n`-simplices of `K.orderedProd L`. -/
theorem ncard_cofacets_orderedProdLex (n : ℕ) (τ : Finset (α ×ₗ β)) :
    ((K.orderedProdLex L).cofacets n τ).ncard =
      ((K.orderedProd L).cofacets n (τ.image ofLex)).ncard := by
  have hτ : (τ.image ofLex).image toLex = τ := by simp [image_image, Function.comp_def]
  conv_lhs => rw [← hτ]
  rw [orderedProdLex_def, ncard_cofacets_map_image toLex.injective]

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, and the projections of
a `(k + l - 1)`-simplex `τ` of `K.orderedProdLex L` have `k + 1` and `l + 1` vertices, then `τ`
lies in exactly two `(k + l)`-simplices of `K.orderedProdLex L`. -/
theorem ncard_cofacets_orderedProdLex_eq_two (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {τ : Finset (α ×ₗ β)} (hτ : τ ∈ K.orderedProdLex L)
    (hτc : τ.card = k + l) (hs : ((τ.image ofLex).image Prod.fst).card = k + 1)
    (ht : ((τ.image ofLex).image Prod.snd).card = l + 1) :
    ((K.orderedProdLex L).cofacets (k + l) τ).ncard = 2 := by
  rw [ncard_cofacets_orderedProdLex]
  exact ncard_cofacets_orderedProd_eq_two hK hL (mem_orderedProdLex_iff.mp hτ)
    (by rwa [card_image_of_injective _ ofLex.injective]) hs ht

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, and the projections of
a `(k + l - 1)`-simplex `τ` of `K.orderedProdLex L` have `k` and `l + 1` vertices, then `τ` lies
in as many `(k + l)`-simplices of `K.orderedProdLex L` as its first projection lies in
`k`-simplices of `K`. -/
theorem ncard_cofacets_orderedProdLex_eq_fst (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {τ : Finset (α ×ₗ β)} (hτ : τ ∈ K.orderedProdLex L)
    (hτc : τ.card = k + l) (hs : ((τ.image ofLex).image Prod.fst).card = k)
    (ht : ((τ.image ofLex).image Prod.snd).card = l + 1) :
    ((K.orderedProdLex L).cofacets (k + l) τ).ncard =
      (K.cofacets k ((τ.image ofLex).image Prod.fst)).ncard := by
  rw [ncard_cofacets_orderedProdLex]
  exact ncard_cofacets_orderedProd_eq_fst hK hL (mem_orderedProdLex_iff.mp hτ)
    (by rwa [card_image_of_injective _ ofLex.injective]) hs ht

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, and the projections of
a `(k + l - 1)`-simplex `τ` of `K.orderedProdLex L` have `k + 1` and `l` vertices, then `τ` lies
in as many `(k + l)`-simplices of `K.orderedProdLex L` as its second projection lies in
`l`-simplices of `L`. -/
theorem ncard_cofacets_orderedProdLex_eq_snd (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {τ : Finset (α ×ₗ β)} (hτ : τ ∈ K.orderedProdLex L)
    (hτc : τ.card = k + l) (hs : ((τ.image ofLex).image Prod.fst).card = k + 1)
    (ht : ((τ.image ofLex).image Prod.snd).card = l) :
    ((K.orderedProdLex L).cofacets (k + l) τ).ncard =
      (L.cofacets l ((τ.image ofLex).image Prod.snd)).ncard := by
  rw [ncard_cofacets_orderedProdLex]
  exact ncard_cofacets_orderedProd_eq_snd hK hL (mem_orderedProdLex_iff.mp hτ)
    (by rwa [card_image_of_injective _ ofLex.injective]) hs ht

end PreAbstractSimplicialComplex

end
