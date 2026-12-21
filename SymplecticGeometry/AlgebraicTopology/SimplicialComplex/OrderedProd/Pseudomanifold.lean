/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Product
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pure
import SymplecticGeometry.Data.Finset.Image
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

Two consequences follow. If every `(k - 1)`-simplex of `K` and every `(l - 1)`-simplex of `L`
lies in one or two top simplices, the same holds for the `(k + l - 1)`-simplices of the product.
If `K` and `L` are pure, a face of the product lies in its boundary subcomplex
(`PreAbstractSimplicialComplex.pseudomanifoldBoundary`) exactly when its first projection lies in
that of `K` or its second projection in that of `L`. A `(k + l - 1)`-simplex with a single
cofacet is in the second or third case, which gives one inclusion; for the other, a face whose
first projection lies in a `(k - 1)`-simplex `τK` of `K` with a single cofacet extends to a
longest chain of `τK ×ˢ t`, for a top simplex `t` of `L`
(`PreAbstractSimplicialComplex.exists_superset_mem_orderedProd`), which is in the second case.
For `k = 0` the boundary subcomplex of `K` is empty, so only `L` contributes, and likewise for
`l = 0`.

When `L` is a simplex `simplex V`, its boundary subcomplex is `simplexBoundary V`
(`PreAbstractSimplicialComplex.pseudomanifoldBoundary_simplex`), so the boundary of the product
is the union of the products of `K` with `simplexBoundary V` and of the boundary of `K` with
`simplex V`. For the cylinder `K.orderedProdLex ⊤` on `α ×ₗ Fin 2`, where the full complex `⊤`
is `simplex univ` (`PreAbstractSimplicialComplex.simplex_univ`), the product of `K` with
`simplexBoundary univ` is the union of the two ends, the copies of `K` at `0` and at `1`
(`PreAbstractSimplicialComplex.orderedProdLex_simplex_singleton`).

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
* `PreAbstractSimplicialComplex.ncard_cofacets_orderedProd_eq_one_or_two`,
  `PreAbstractSimplicialComplex.ncard_cofacets_orderedProdLex_eq_one_or_two`: one or two
  cofacets in the factors give one or two cofacets in the product.
* `PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProd_iff`,
  `PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_iff`: the boundary
  subcomplex of the product.
* `PreAbstractSimplicialComplex.pseudomanifoldBoundary_orderedProdLex`: the same, as an equality
  of families of faces.
* `PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_simplex_iff`: the
  boundary subcomplex of the product with a simplex.
* `PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_top_iff`: the
  boundary subcomplex of the cylinder on `α ×ₗ Fin 2` has three pieces, the cylinder on the
  boundary of `K` and the two ends.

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

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, and every
`(k - 1)`-simplex of `K` and every `(l - 1)`-simplex of `L` lies in one or two top simplices, then
every `(k + l - 1)`-simplex of `K.orderedProd L` lies in one or two `(k + l)`-simplices. -/
theorem ncard_cofacets_orderedProd_eq_one_or_two (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1)
    (hK₂ : ∀ s ∈ K, s.card = k → (K.cofacets k s).ncard = 1 ∨ (K.cofacets k s).ncard = 2)
    (hL₂ : ∀ t ∈ L, t.card = l → (L.cofacets l t).ncard = 1 ∨ (L.cofacets l t).ncard = 2)
    {τ : Finset (α × β)} (hτ : τ ∈ K.orderedProd L) (hτc : τ.card = k + l) :
    ((K.orderedProd L).cofacets (k + l) τ).ncard = 1 ∨
      ((K.orderedProd L).cofacets (k + l) τ).ncard = 2 := by
  rcases card_image_fst_snd_of_mem_orderedProd hK hL hτ hτc with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact Or.inr (ncard_cofacets_orderedProd_eq_two hK hL hτ hτc hs ht)
  · rw [ncard_cofacets_orderedProd_eq_fst hK hL hτ hτc hs ht]
    exact hK₂ _ (image_fst_mem_of_mem_orderedProd hτ) hs
  · rw [ncard_cofacets_orderedProd_eq_snd hK hL hτ hτc hs ht]
    exact hL₂ _ (image_snd_mem_of_mem_orderedProd hτ) ht

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, then for each face of
the boundary subcomplex of `K.orderedProd L`, as a pseudomanifold of dimension `k + l`, its first
projection lies in the boundary subcomplex of `K` or its second projection in that of `L`. -/
theorem image_fst_mem_or_image_snd_mem_of_mem_pseudomanifoldBoundary_orderedProd
    (hK : ∀ s ∈ K, s.card ≤ k + 1) (hL : ∀ t ∈ L, t.card ≤ l + 1) {σ : Finset (α × β)}
    (hσ : σ ∈ (K.orderedProd L).pseudomanifoldBoundary (k + l)) :
    σ.image Prod.fst ∈ K.pseudomanifoldBoundary k ∨
      σ.image Prod.snd ∈ L.pseudomanifoldBoundary l := by
  obtain ⟨hne, τ, hτ, hτc, h1, hστ⟩ := mem_pseudomanifoldBoundary.mp hσ
  -- `τ` lies in exactly one cofacet, so it is not in the first case of the count.
  rcases card_image_fst_snd_of_mem_orderedProd hK hL hτ hτc with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [ncard_cofacets_orderedProd_eq_two hK hL hτ hτc hs ht] at h1
    exact absurd h1 (by decide)
  · rw [ncard_cofacets_orderedProd_eq_fst hK hL hτ hτc hs ht] at h1
    exact Or.inl (mem_pseudomanifoldBoundary.mpr ⟨hne.image _, _,
      image_fst_mem_of_mem_orderedProd hτ, hs, h1, image_subset_image hστ⟩)
  · rw [ncard_cofacets_orderedProd_eq_snd hK hL hτ hτc hs ht] at h1
    exact Or.inr (mem_pseudomanifoldBoundary.mpr ⟨hne.image _, _,
      image_snd_mem_of_mem_orderedProd hτ, ht, h1, image_subset_image hστ⟩)

/-- If the faces of `K` have at most `k + 1` vertices and `L` is pure of dimension `l`, a face of
`K.orderedProd L` whose first projection lies in the boundary subcomplex of `K` lies in the
boundary subcomplex of `K.orderedProd L`, as a pseudomanifold of dimension `k + l`. -/
theorem mem_pseudomanifoldBoundary_orderedProd_of_image_fst_mem (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : L.IsPure l) {σ : Finset (α × β)} (hσ : σ ∈ K.orderedProd L)
    (hσK : σ.image Prod.fst ∈ K.pseudomanifoldBoundary k) :
    σ ∈ (K.orderedProd L).pseudomanifoldBoundary (k + l) := by
  obtain ⟨hne, τK, hτK, hτKc, h1, hστK⟩ := mem_pseudomanifoldBoundary.mp hσK
  obtain ⟨-, hσL, hch⟩ := mem_orderedProd_iff.mp hσ
  obtain ⟨t, ht, hσt, htc⟩ := hL.exists_coface hσL
  have hσst : σ ⊆ τK ×ˢ t := subset_product.trans (product_subset_product hστK hσt)
  -- Extend `σ` to a longest chain `τ` of `τK ×ˢ t`; its projections are `τK` and `t`.
  obtain ⟨τ, hτ, hστ, hτst, hτc⟩ := exists_superset_mem_orderedProd hτK ht hσst hch
  have hτs : τ.image Prod.fst ⊆ τK := (image_subset_image hτst).trans subset_product_image_fst
  have hτt : τ.image Prod.snd ⊆ t := (image_subset_image hτst).trans subset_product_image_snd
  have hL' : ∀ t ∈ L, t.card ≤ l + 1 := fun _ h => hL.card_le h
  have hτc' : τ.card = k + l := by omega
  obtain ⟨hs, ht'⟩ : (τ.image Prod.fst).card = k ∧ (τ.image Prod.snd).card = l + 1 := by
    have := card_image_fst_snd_of_mem_orderedProd hK hL' hτ hτc'
    have := card_le_card hτs
    have := card_le_card hτt
    omega
  have hs' : τ.image Prod.fst = τK := eq_of_subset_of_card_le hτs (by omega)
  refine mem_pseudomanifoldBoundary.mpr ⟨hne.of_image, τ, hτ, hτc', ?_, hστ⟩
  rw [ncard_cofacets_orderedProd_eq_fst hK hL' hτ hτc' hs ht', hs', h1]

/-- If `K` is pure of dimension `k` and the faces of `L` have at most `l + 1` vertices, a face of
`K.orderedProd L` whose second projection lies in the boundary subcomplex of `L` lies in the
boundary subcomplex of `K.orderedProd L`, as a pseudomanifold of dimension `k + l`. -/
theorem mem_pseudomanifoldBoundary_orderedProd_of_image_snd_mem (hK : K.IsPure k)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {σ : Finset (α × β)} (hσ : σ ∈ K.orderedProd L)
    (hσL : σ.image Prod.snd ∈ L.pseudomanifoldBoundary l) :
    σ ∈ (K.orderedProd L).pseudomanifoldBoundary (k + l) := by
  -- The case of the first factor, through the swap of the factors.
  rw [← image_mem_pseudomanifoldBoundary_map_iff Prod.swap_injective,
    map_orderedProd_swap, add_comm k l]
  refine mem_pseudomanifoldBoundary_orderedProd_of_image_fst_mem hL hK
    (image_swap_mem_orderedProd_iff.mpr hσ) ?_
  simpa [image_image, Function.comp_def] using hσL

/-- If `K` is pure of dimension `k` and `L` pure of dimension `l`, the boundary subcomplex of
`K.orderedProd L`, as a pseudomanifold of dimension `k + l`, consists of the faces of
`K.orderedProd L` whose first projection lies in the boundary subcomplex of `K` or whose second
projection lies in that of `L`. -/
theorem mem_pseudomanifoldBoundary_orderedProd_iff (hK : K.IsPure k) (hL : L.IsPure l)
    {σ : Finset (α × β)} :
    σ ∈ (K.orderedProd L).pseudomanifoldBoundary (k + l) ↔
      σ ∈ K.orderedProd L ∧ (σ.image Prod.fst ∈ K.pseudomanifoldBoundary k ∨
        σ.image Prod.snd ∈ L.pseudomanifoldBoundary l) := by
  have hK' : ∀ s ∈ K, s.card ≤ k + 1 := fun _ h => hK.card_le h
  have hL' : ∀ t ∈ L, t.card ≤ l + 1 := fun _ h => hL.card_le h
  refine ⟨fun hσ => ⟨pseudomanifoldBoundary_le _ _ hσ,
    image_fst_mem_or_image_snd_mem_of_mem_pseudomanifoldBoundary_orderedProd hK' hL' hσ⟩, ?_⟩
  rintro ⟨hσ, hσK | hσL⟩
  · exact mem_pseudomanifoldBoundary_orderedProd_of_image_fst_mem hK' hL hσ hσK
  · exact mem_pseudomanifoldBoundary_orderedProd_of_image_snd_mem hK hL' hσ hσL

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
  conv_lhs => rw [← image_toLex_image_ofLex τ]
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

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, and every
`(k - 1)`-simplex of `K` and every `(l - 1)`-simplex of `L` lies in one or two top simplices, then
every `(k + l - 1)`-simplex of `K.orderedProdLex L` lies in one or two `(k + l)`-simplices. -/
theorem ncard_cofacets_orderedProdLex_eq_one_or_two (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1)
    (hK₂ : ∀ s ∈ K, s.card = k → (K.cofacets k s).ncard = 1 ∨ (K.cofacets k s).ncard = 2)
    (hL₂ : ∀ t ∈ L, t.card = l → (L.cofacets l t).ncard = 1 ∨ (L.cofacets l t).ncard = 2)
    {τ : Finset (α ×ₗ β)} (hτ : τ ∈ K.orderedProdLex L) (hτc : τ.card = k + l) :
    ((K.orderedProdLex L).cofacets (k + l) τ).ncard = 1 ∨
      ((K.orderedProdLex L).cofacets (k + l) τ).ncard = 2 := by
  rw [ncard_cofacets_orderedProdLex]
  exact ncard_cofacets_orderedProd_eq_one_or_two hK hL hK₂ hL₂ (mem_orderedProdLex_iff.mp hτ)
    (by rwa [card_image_of_injective _ ofLex.injective])

/-- A finite set `σ` of vertices of `K.orderedProdLex L` lies in the boundary subcomplex of
`K.orderedProdLex L`, as a pseudomanifold of dimension `n`, exactly when `σ.image ofLex` lies in
that of `K.orderedProd L`. -/
theorem mem_pseudomanifoldBoundary_orderedProdLex_iff_image_ofLex {n : ℕ}
    {σ : Finset (α ×ₗ β)} :
    σ ∈ (K.orderedProdLex L).pseudomanifoldBoundary n ↔
      σ.image ofLex ∈ (K.orderedProd L).pseudomanifoldBoundary n := by
  conv_lhs => rw [← image_toLex_image_ofLex σ]
  rw [orderedProdLex_def, image_mem_pseudomanifoldBoundary_map_iff toLex.injective]

/-- If `K` is pure of dimension `k` and `L` pure of dimension `l`, the boundary subcomplex of
`K.orderedProdLex L`, as a pseudomanifold of dimension `k + l`, consists of the faces of
`K.orderedProdLex L` whose first projection lies in the boundary subcomplex of `K` or whose second
projection lies in that of `L`. -/
theorem mem_pseudomanifoldBoundary_orderedProdLex_iff (hK : K.IsPure k) (hL : L.IsPure l)
    {σ : Finset (α ×ₗ β)} :
    σ ∈ (K.orderedProdLex L).pseudomanifoldBoundary (k + l) ↔
      σ ∈ K.orderedProdLex L ∧
        ((σ.image ofLex).image Prod.fst ∈ K.pseudomanifoldBoundary k ∨
          (σ.image ofLex).image Prod.snd ∈ L.pseudomanifoldBoundary l) := by
  rw [mem_pseudomanifoldBoundary_orderedProdLex_iff_image_ofLex,
    mem_pseudomanifoldBoundary_orderedProd_iff hK hL, mem_orderedProdLex_iff]

/-- If `K` is pure of dimension `k` and `L` pure of dimension `l`, the boundary subcomplex of
`K.orderedProdLex L`, as a pseudomanifold of dimension `k + l`, is the union of
`(K.pseudomanifoldBoundary k).orderedProdLex L` and `K.orderedProdLex (L.pseudomanifoldBoundary l)`.
-/
theorem pseudomanifoldBoundary_orderedProdLex (hK : K.IsPure k) (hL : L.IsPure l) :
    (K.orderedProdLex L).pseudomanifoldBoundary (k + l) =
      (K.pseudomanifoldBoundary k).orderedProdLex L ⊔
        K.orderedProdLex (L.pseudomanifoldBoundary l) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_sup, mem_pseudomanifoldBoundary_orderedProdLex_iff hK hL]
  refine ⟨fun ⟨hσ, h⟩ => ?_, fun h => ?_⟩
  · have hσ' := (mem_orderedProdLex_iff_of_mem hσ).mp hσ
    exact h.imp (fun h => (mem_orderedProdLex_iff_of_mem hσ).mpr ⟨h, hσ'.2⟩)
      fun h => (mem_orderedProdLex_iff_of_mem hσ).mpr ⟨hσ'.1, h⟩
  · rcases h with h | h
    · exact ⟨orderedProdLex_mono (pseudomanifoldBoundary_le _ _) le_rfl h,
        Or.inl ((mem_orderedProdLex_iff_of_mem h).mp h).1⟩
    · exact ⟨orderedProdLex_mono le_rfl (pseudomanifoldBoundary_le _ _) h,
        Or.inr ((mem_orderedProdLex_iff_of_mem h).mp h).2⟩


/-- If `K` is pure of dimension `k` and `V` has `l + 1` elements, the boundary subcomplex of
`K.orderedProdLex (simplex V)`, as a pseudomanifold of dimension `k + l`, is the union of
`(K.pseudomanifoldBoundary k).orderedProdLex (simplex V)` and
`K.orderedProdLex (simplexBoundary V)`. -/
theorem mem_pseudomanifoldBoundary_orderedProdLex_simplex_iff (hK : K.IsPure k) {V : Finset β}
    (hV : V.card = l + 1) {σ : Finset (α ×ₗ β)} :
    σ ∈ (K.orderedProdLex (simplex V)).pseudomanifoldBoundary (k + l) ↔
      σ ∈ (K.pseudomanifoldBoundary k).orderedProdLex (simplex V) ∨
        σ ∈ K.orderedProdLex (simplexBoundary V) := by
  have hKb : (σ.image ofLex).image Prod.fst ∈ K.pseudomanifoldBoundary k →
      (σ.image ofLex).image Prod.fst ∈ K := fun h => K.pseudomanifoldBoundary_le k h
  have hVb : (σ.image ofLex).image Prod.snd ∈ simplexBoundary V →
      (σ.image ofLex).image Prod.snd ∈ simplex V := fun h => simplexBoundary_le_simplex h
  simp only [mem_pseudomanifoldBoundary_orderedProdLex_iff hK (isPure_simplex hV),
    pseudomanifoldBoundary_simplex hV, mem_orderedProdLex_iff, mem_orderedProd_iff]
  tauto

/-- If `K` is pure of dimension `k`, the boundary subcomplex of the cylinder
`K.orderedProdLex ⊤` on `α ×ₗ Fin 2`, as a pseudomanifold of dimension `k + 1`, has three
pieces: the cylinder `(K.pseudomanifoldBoundary k).orderedProdLex ⊤` on the boundary of `K`, and
the copies of `K` at the ends `0` and `1`. -/
theorem mem_pseudomanifoldBoundary_orderedProdLex_top_iff (hK : K.IsPure k)
    {σ : Finset (α ×ₗ Fin 2)} :
    σ ∈ (K.orderedProdLex ⊤).pseudomanifoldBoundary (k + 1) ↔
      σ ∈ (K.pseudomanifoldBoundary k).orderedProdLex ⊤ ∨
        σ ∈ K.map (fun a => toLex (a, 0)) ∨ σ ∈ K.map (fun a => toLex (a, 1)) := by
  rw [← simplex_univ]
  have hV : ∀ t : Finset (Fin 2),
      t ∈ simplexBoundary univ ↔ t ∈ simplex {0} ∨ t ∈ simplex {1} := by
    simp only [mem_simplexBoundary, mem_simplex]
    decide
  rw [mem_pseudomanifoldBoundary_orderedProdLex_simplex_iff hK (by simp),
    ← orderedProdLex_simplex_singleton, ← orderedProdLex_simplex_singleton]
  simp only [mem_orderedProdLex_iff, mem_orderedProd_iff, hV]
  tauto

end PreAbstractSimplicialComplex

end
