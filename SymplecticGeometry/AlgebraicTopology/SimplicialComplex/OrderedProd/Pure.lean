/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Product
import SymplecticGeometry.Order.Prod.Chain

/-!
# Purity of staircase products

Let `K` and `L` be pre-complexes on linearly ordered vertex types. A face of the ordered
(staircase) product `K.orderedProd L` whose projections lie in faces `s` of `K` and `t` of `L` is a
chain of `s ×ˢ t`, and it extends to a chain of `s ×ˢ t` with `#s + #t - 1` elements, a monotone
lattice path (`IsChain.exists_superset_subset_product_card_eq`), which is again a face. So if `K`
is pure of dimension `k` and `L` pure of dimension `l`, the staircase product is pure of dimension
`k + l`, and a `k`-simplex of `K` with an `l`-simplex of `L` give a `(k + l)`-simplex of the
product. Purity passes to the product on the vertex type `α ×ₗ β` through the injective relabelling
`toLex` (Tau Ceti's `PreAbstractSimplicialComplex.isPure_map_iff`). The cases `k = 0` and
`l = 0` are included.

## Main results

* `PreAbstractSimplicialComplex.mem_orderedProd_of_subset_product`: a nonempty chain of `s ×ˢ t`,
  for faces `s` of `K` and `t` of `L`, is a face of `K.orderedProd L`.
* `PreAbstractSimplicialComplex.exists_superset_mem_orderedProd`: a face of `K.orderedProd L`
  in `s ×ˢ t`, for faces `s` of `K` and `t` of `L`, lies in a face of `K.orderedProd L` in
  `s ×ˢ t` with `#s + #t - 1` vertices.
* `PreAbstractSimplicialComplex.IsPure.orderedProd`,
  `PreAbstractSimplicialComplex.IsPure.orderedProdLex`: the staircase product of a pure
  `k`-complex and a pure `l`-complex is pure of dimension `k + l`.
* `PreAbstractSimplicialComplex.exists_mem_orderedProd_card_eq`,
  `PreAbstractSimplicialComplex.exists_mem_orderedProdLex_card_eq`: a `k`-simplex of `K` and an
  `l`-simplex of `L` give a `(k + l)`-simplex of the staircase product.
* `PreAbstractSimplicialComplex.card_image_fst_snd_eq_of_mem_orderedProd`: conversely, when the
  faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, the projections of a
  `(k + l)`-simplex of `K.orderedProd L` have `k + 1` and `l + 1` vertices.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {k l : ℕ}

/-- A nonempty chain of `s ×ˢ t`, for faces `s` of `K` and `t` of `L`, is a face of
`K.orderedProd L`. -/
theorem mem_orderedProd_of_subset_product {s : Finset α} {t : Finset β} {σ : Finset (α × β)}
    (hs : s ∈ K) (ht : t ∈ L) (hσst : σ ⊆ s ×ˢ t) (hσne : σ.Nonempty)
    (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) : σ ∈ K.orderedProd L := by
  refine mem_orderedProd_iff.mpr ⟨?_, ?_, hσ⟩
  · exact (K.isRelLowerSet_faces hs).2 (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (hσst hp)).1) (hσne.image _)
  · exact (L.isRelLowerSet_faces ht).2 (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (hσst hp)).2) (hσne.image _)

/-- A chain of `s ×ˢ t`, for faces `s` of `K` and `t` of `L`, lies in a face of `K.orderedProd L`
contained in `s ×ˢ t` with `#s + #t - 1` vertices. -/
theorem exists_superset_mem_orderedProd {s : Finset α} {t : Finset β} {σ : Finset (α × β)}
    (hs : s ∈ K) (ht : t ∈ L) (hσst : σ ⊆ s ×ˢ t) (hσ : IsChain (· ≤ ·) (σ : Set (α × β))) :
    ∃ τ ∈ K.orderedProd L, σ ⊆ τ ∧ τ ⊆ s ×ˢ t ∧ τ.card + 1 = s.card + t.card := by
  have hsne := (K.isRelLowerSet_faces hs).1
  have htne := (L.isRelLowerSet_faces ht).1
  obtain ⟨τ, hστ, hτst, hτ, hτc⟩ := hσ.exists_superset_subset_product_card_eq hσst hsne htne
  have hτne : τ.Nonempty := card_pos.mp (by have := hsne.card_pos; have := htne.card_pos; omega)
  exact ⟨τ, mem_orderedProd_of_subset_product hs ht hτst hτne hτ, hστ, hτst, hτc⟩

/-- The staircase product of a pure `k`-complex and a pure `l`-complex is pure of dimension
`k + l`. -/
theorem IsPure.orderedProd (hK : K.IsPure k) (hL : L.IsPure l) :
    (K.orderedProd L).IsPure (k + l) := by
  refine isPure_iff.mpr fun σ hσ => ?_
  obtain ⟨hσK, hσL, hch⟩ := mem_orderedProd_iff.mp hσ
  obtain ⟨s, hs, hσs, hsc⟩ := hK.exists_coface hσK
  obtain ⟨t, ht, hσt, htc⟩ := hL.exists_coface hσL
  have hσst : σ ⊆ s ×ˢ t := fun p hp =>
    mem_product.mpr ⟨hσs (mem_image_of_mem _ hp), hσt (mem_image_of_mem _ hp)⟩
  obtain ⟨τ, hτ, hστ, -, hτc⟩ := exists_superset_mem_orderedProd hs ht hσst hch
  exact ⟨τ, hτ, hστ, by omega⟩

/-- The staircase product on `α ×ₗ β` of a pure `k`-complex and a pure `l`-complex is pure of
dimension `k + l`. -/
theorem IsPure.orderedProdLex (hK : K.IsPure k) (hL : L.IsPure l) :
    (K.orderedProdLex L).IsPure (k + l) := by
  rw [orderedProdLex_def, isPure_map_iff _ toLex.injective]
  exact hK.orderedProd hL

/-- A `k`-simplex of `K` and an `l`-simplex of `L` give a `(k + l)`-simplex of the staircase
product. -/
theorem exists_mem_orderedProd_card_eq {s : Finset α} {t : Finset β} (hs : s ∈ K)
    (hsc : s.card = k + 1) (ht : t ∈ L) (htc : t.card = l + 1) :
    ∃ τ ∈ K.orderedProd L, τ.card = k + l + 1 := by
  obtain ⟨τ, hτ, -, -, hτc⟩ :=
    exists_superset_mem_orderedProd hs ht (empty_subset _) (by simp [IsChain])
  exact ⟨τ, hτ, by omega⟩

/-- A `k`-simplex of `K` and an `l`-simplex of `L` give a `(k + l)`-simplex of the staircase
product on `α ×ₗ β`. -/
theorem exists_mem_orderedProdLex_card_eq {s : Finset α} {t : Finset β} (hs : s ∈ K)
    (hsc : s.card = k + 1) (ht : t ∈ L) (htc : t.card = l + 1) :
    ∃ τ ∈ K.orderedProdLex L, τ.card = k + l + 1 := by
  obtain ⟨τ, hτ, hτc⟩ := exists_mem_orderedProd_card_eq hs hsc ht htc
  exact ⟨τ.image toLex, image_toLex_mem_orderedProdLex_iff.mpr hτ,
    by rw [card_image_of_injective _ toLex.injective, hτc]⟩

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, the projections of a
`(k + l)`-simplex of `K.orderedProd L` have `k + 1` and `l + 1` vertices. -/
theorem card_image_fst_snd_eq_of_mem_orderedProd (hK : ∀ s ∈ K, s.card ≤ k + 1)
    (hL : ∀ t ∈ L, t.card ≤ l + 1) {σ : Finset (α × β)} (hσ : σ ∈ K.orderedProd L)
    (hσc : σ.card = k + l + 1) :
    (σ.image Prod.fst).card = k + 1 ∧ (σ.image Prod.snd).card = l + 1 := by
  obtain ⟨h₁, h₂, hch⟩ := mem_orderedProd_iff.mp hσ
  have := hch.card_le_of_subset_product subset_product
  have := hK _ h₁
  have := hL _ h₂
  omega

end PreAbstractSimplicialComplex

end
