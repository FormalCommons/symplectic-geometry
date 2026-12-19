/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseProd
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Product
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pseudomanifold
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pure

/-!
# Coherent orientations of staircase products

Let `K` and `L` be pre-complexes on linearly ordered vertex types `α` and `β`, pure of dimensions
`k` and `l`, with `k + l ≥ 1`. This file builds a coherent orientation
(`PreAbstractSimplicialComplex.IsCoherentOrientation`) of their staircase product
`K.orderedProdLex L` on `α ×ₗ β` from coherent orientations of `K` and `L`. A factor of dimension
`0` carries no orientation; it is replaced by the `0`-chain that is `1` on every vertex, which is
finitely supported when the factor has finitely many vertices.

The orientation of the product is the Eilenberg–Zilber shuffle product of the orientations of the
factors: read as `ℤ`-valued functions on finite sets of vertices
(`TauCeti.OrderedSimplicialChain.toFinsetFinsupp`), it is the signed staircase product
`SymplecticGeometry.staircaseProd`, whose value at the staircase of the simplices `s` and `t`
along a shuffle `c` is `ε_K(s) · ε_L(t) · sign c`
(`SymplecticGeometry.staircaseProd_apply_staircaseFlag`). Each `(k + l)`-simplex of the product
is such a staircase, since the longest chains of a grid `s ×ˢ t` are the staircase flags
(`TauCeti.IntervalDiagram.existsUnique_image_ofLinearExtension_staircaseFlag_eq`), so the
coefficients are `±1`. Its boundary is `∂ε_K ⊠ ε_L ± ε_K ⊠ ∂ε_L`
(`SymplecticGeometry.flagFaceSum_staircaseProd`), and each face in the support of a term lies in
a grid whose first (or second) side lies in the boundary subcomplex of `K` (or `L`); such faces lie
in the boundary subcomplex of the product
(`PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_iff`). The cancellation
of the faces that cut a corner of a staircase is part of the boundary formula of the signed
staircase product.

## Main results

* `PreAbstractSimplicialComplex.isCoherentOrientation_iff_toFinsetFinsupp`: coherence of an
  orientation read on its function on finite sets.
* `PreAbstractSimplicialComplex.isCoherentOrientation_orderedProdLex`: a chain of the product
  whose function on finite sets is the signed staircase product of functions `f` and `g` that are
  supported on the top simplices of `K` and `L`, units there, and whose boundaries are supported
  on the boundary subcomplexes, is a coherent orientation of the product.
* `PreAbstractSimplicialComplex.exists_isCoherentOrientation_orderedProdLex`: such a chain exists.
* `PreAbstractSimplicialComplex.IsCoherentOrientation.exists_orderedProdLex`: coherent
  orientations of `K` and `L` give one of the product.
* `PreAbstractSimplicialComplex.IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_left`,
  `PreAbstractSimplicialComplex.IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_right`:
  the same when one factor has dimension `0` and finitely many vertices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

noncomputable section

open Finset TauCeti TauCeti.IntervalDiagram SymplecticGeometry

namespace SymplecticGeometry

/-- Every set in the support of the signed staircase product of `f : Finset α →₀ ℤ` and
`g : Finset β →₀ ℤ` is nonempty. -/
theorem nonempty_of_mem_support_staircaseProd {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : Finset α →₀ ℤ} {g : Finset β →₀ ℤ} {ρ : Finset (α ×ₗ β)}
    (hρ : ρ ∈ (staircaseProd f g).support) : ρ.Nonempty := by
  obtain ⟨s, -, t, -, hρ'⟩ := exists_mem_support_staircaseSum_of_mem_support_staircaseProd hρ
  obtain ⟨-, -, hc⟩ := isChain_image_ofLex_and_subset_and_card_of_mem_support_staircaseSum hρ'
  obtain ⟨hs0, ht0⟩ := nonempty_and_nonempty_of_mem_support_domCongr_staircaseSum hρ'
  rw [← card_pos]
  have := hs0.card_pos
  have := ht0.card_pos
  omega

end SymplecticGeometry

namespace PreAbstractSimplicialComplex

section Finset

variable {ι : Type*} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}

/-- An `(n + 1)`-chain `c` of `K` is a coherent orientation exactly when its function on finite
sets of vertices is a unit at each face of `K` with `n + 2` vertices, and the face operator
`flagFaceSum` sends it to a function supported on the boundary subcomplex. -/
theorem isCoherentOrientation_iff_toFinsetFinsupp {n : ℕ}
    {c : OrderedSimplicialChain (addSingletons ι K) ℤ (n + 1)} :
    K.IsCoherentOrientation n c ↔
      (∀ σ ∈ K, #σ = n + 1 + 1 →
          IsUnit (OrderedSimplicialChain.toFinsetFinsupp ℤ (n + 1) c σ)) ∧
        ∀ τ ∈ (flagFaceSum (OrderedSimplicialChain.toFinsetFinsupp ℤ (n + 1) c)).support,
          τ ∈ K.pseudomanifoldBoundary (n + 1) := by
  classical
  rw [isCoherentOrientation_iff, ← OrderedSimplicialChain.toFinsetFinsupp_boundary,
    OrderedSimplicialChain.support_toFinsetFinsupp, forall_mem_image]
  refine and_congr ⟨fun h σ hσ hσc ↦ ?_, fun h σ ↦ ?_⟩ Iff.rfl
  · have := h ⟨⟨σ, (mem_addSingletons K).2 (Or.inl hσ)⟩, hσc⟩
    rwa [← OrderedSimplicialChain.toFinsetFinsupp_apply_val] at this
  · rw [← OrderedSimplicialChain.toFinsetFinsupp_apply_val]
    refine h _ ?_ σ.property
    rcases (mem_addSingletons K).1 σ.val.property with h | ⟨v, hv⟩
    · exact h
    · have := σ.property
      rw [hv, card_singleton] at this
      omega

omit [LinearOrder ι] in
/-- Each set in the support of the function on finite sets of an `(n + 1)`-chain of `K` is a face
of `K` with `n + 2` vertices. -/
theorem mem_and_card_of_mem_support_toFinsetFinsupp {n : ℕ}
    (c : OrderedSimplicialChain (addSingletons ι K) ℤ (n + 1)) {σ : Finset ι}
    (hσ : σ ∈ (OrderedSimplicialChain.toFinsetFinsupp ℤ (n + 1) c).support) :
    σ ∈ K ∧ #σ = n + 1 + 1 := by
  obtain ⟨hσK, hσc⟩ :=
    (OrderedSimplicialChain.mem_range_toFinsetFinsupp_iff.1 (LinearMap.mem_range_self _ c)) σ hσ
  refine ⟨?_, hσc⟩
  rcases (mem_addSingletons K).1 hσK with h | ⟨v, rfl⟩
  · exact h
  · rw [card_singleton] at hσc
    omega

end Finset

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {k l : ℕ}
  {f : Finset α →₀ ℤ} {g : Finset β →₀ ℤ}

/-! ### The support and the coefficients of the signed staircase product -/

/-- If `f` is supported on faces of `K` and `g` on faces of `L`, the signed staircase product
`f ⊠ g` is supported on faces of `K.orderedProdLex L`. -/
theorem mem_orderedProdLex_of_mem_support_staircaseProd (hf : ∀ s ∈ f.support, s ∈ K)
    (hg : ∀ t ∈ g.support, t ∈ L) {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ (staircaseProd f g).support) :
    ρ ∈ K.orderedProdLex L := by
  obtain ⟨s, hs, t, ht, hst, -⟩ :=
    exists_image_ofLex_subset_product_of_mem_support_staircaseProd hρ
  exact mem_orderedProdLex_iff.2 (mem_orderedProd_of_subset_product (hf s hs) (hg t ht) hst
    ((nonempty_of_mem_support_staircaseProd hρ).image _)
    (isChain_image_ofLex_of_mem_support_staircaseProd hρ))

/-- If every set in the support of `f` lies in a pre-complex `B`, then so does the first projection
of every set in the support of the signed staircase product `f ⊠ g`. -/
theorem image_fst_mem_of_mem_support_staircaseProd {B : PreAbstractSimplicialComplex α}
    (hf : ∀ s ∈ f.support, s ∈ B) {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ (staircaseProd f g).support) :
    (ρ.image ofLex).image Prod.fst ∈ B := by
  obtain ⟨s, hs, t, -, hst, -⟩ :=
    exists_image_ofLex_subset_product_of_mem_support_staircaseProd hρ
  exact (B.isRelLowerSet_faces (hf s hs)).2
    ((image_subset_image hst).trans subset_product_image_fst)
    (((nonempty_of_mem_support_staircaseProd hρ).image _).image _)

/-- If every set in the support of `g` lies in a pre-complex `B`, then so does the second
projection of every set in the support of the signed staircase product `f ⊠ g`. -/
theorem image_snd_mem_of_mem_support_staircaseProd {B : PreAbstractSimplicialComplex β}
    (hg : ∀ t ∈ g.support, t ∈ B) {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ (staircaseProd f g).support) :
    (ρ.image ofLex).image Prod.snd ∈ B := by
  obtain ⟨s, -, t, ht, hst, -⟩ :=
    exists_image_ofLex_subset_product_of_mem_support_staircaseProd hρ
  exact (B.isRelLowerSet_faces (hg t ht)).2
    ((image_subset_image hst).trans subset_product_image_snd)
    (((nonempty_of_mem_support_staircaseProd hρ).image _).image _)

/-- If the faces of `K` and `L` have at most `k + 1` and `l + 1` vertices, and `f` and `g` are
units at the faces of `K` and `L` with `k + 1` and `l + 1` vertices, then the signed staircase
product `f ⊠ g` is a unit at each face of `K.orderedProdLex L` with `k + l + 1` vertices: such a
face is the staircase of its projections along a shuffle `c`, where `f ⊠ g` takes the value
`f s * g t * sign c`. -/
theorem isUnit_staircaseProd_apply (hK : ∀ s ∈ K, #s ≤ k + 1) (hL : ∀ t ∈ L, #t ≤ l + 1)
    (hfu : ∀ s ∈ K, #s = k + 1 → IsUnit (f s)) (hgu : ∀ t ∈ L, #t = l + 1 → IsUnit (g t))
    {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ K.orderedProdLex L) (hρc : #ρ = k + l + 1) :
    IsUnit (staircaseProd f g ρ) := by
  set s := (ρ.image ofLex).image Prod.fst
  set t := (ρ.image ofLex).image Prod.snd
  have hρ' := mem_orderedProdLex_iff.1 hρ
  obtain ⟨hsK, htL, hch⟩ := mem_orderedProd_iff.1 hρ'
  have hρc' : #(ρ.image ofLex) = k + l + 1 := by rw [card_image_of_injective _ ofLex.injective, hρc]
  obtain ⟨hsc, htc⟩ := card_image_fst_snd_eq_of_mem_orderedProd hK hL hρ' hρc'
  have hσ : #(Equiv.finsetCongr linearExtensionEquiv s) = k + 1 := by
    rw [Equiv.finsetCongr_apply, card_map, hsc]
  have hτ : #(Equiv.finsetCongr linearExtensionEquiv t) = l + 1 := by
    rw [Equiv.finsetCongr_apply, card_map, htc]
  have hσs : (Equiv.finsetCongr linearExtensionEquiv s).image ofLinearExtension = s := by
    simp [Equiv.finsetCongr_apply, map_eq_image, image_image, Function.comp_def]
  have hτt : (Equiv.finsetCongr linearExtensionEquiv t).image ofLinearExtension = t := by
    simp [Equiv.finsetCongr_apply, map_eq_image, image_image, Function.comp_def]
  obtain ⟨c, ⟨hc, hρflag⟩, -⟩ := existsUnique_image_ofLinearExtension_staircaseFlag_eq
    (.of_nonempty (card_pos.1 (by omega))) (.of_nonempty (card_pos.1 (by omega))) hσ hτ hch
    (by rw [hσs, hτt]; exact subset_product) (by omega)
  have hρe : ρ = Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex)
      (staircaseFlag hσ hτ hc) := by
    refine image_injective ofLex.injective ?_
    rw [← hρflag]
    simp [Equiv.finsetCongr_apply, map_eq_image, image_image, Function.comp_def]
  rw [hρe, staircaseProd_apply_staircaseFlag]
  exact ((hfu s hsK hsc).mul (hgu t htL htc)).mul (Units.isUnit _)

/-! ### Coherent orientations of the staircase product -/

/-- Let `K` and `L` be pure of dimensions `k` and `l` with `k + l = n + 1`, and let `f` and `g`
be functions on the finite sets of vertices that are supported on the top simplices, are units
there, and whose images under the face operator `flagFaceSum` are supported on the boundary
subcomplexes. Then an `(n + 1)`-chain of `K.orderedProdLex L` whose function on finite sets is
the signed staircase product `f ⊠ g` is a coherent orientation of `K.orderedProdLex L`. -/
theorem isCoherentOrientation_orderedProdLex (hK : K.IsPure k) (hL : L.IsPure l)
    (hf : ∀ s ∈ f.support, s ∈ K ∧ #s = k + 1) (hfu : ∀ s ∈ K, #s = k + 1 → IsUnit (f s))
    (hf' : ∀ s ∈ (flagFaceSum f).support, s ∈ K.pseudomanifoldBoundary k)
    (hg : ∀ t ∈ g.support, t ∈ L ∧ #t = l + 1) (hgu : ∀ t ∈ L, #t = l + 1 → IsUnit (g t))
    (hg' : ∀ t ∈ (flagFaceSum g).support, t ∈ L.pseudomanifoldBoundary l) {n : ℕ}
    (hn : k + l = n + 1)
    {c : OrderedSimplicialChain (addSingletons (α ×ₗ β) (K.orderedProdLex L)) ℤ (n + 1)}
    (hc : OrderedSimplicialChain.toFinsetFinsupp ℤ (n + 1) c = staircaseProd f g) :
    (K.orderedProdLex L).IsCoherentOrientation n c := by
  classical
  rw [isCoherentOrientation_iff_toFinsetFinsupp, hc, ← hn]
  refine ⟨fun ρ hρ hρc ↦ isUnit_staircaseProd_apply (fun _ h ↦ hK.card_le h)
    (fun _ h ↦ hL.card_le h) hfu hgu hρ (by omega), fun τ hτ ↦ ?_⟩
  rw [flagFaceSum_staircaseProd fun s hs ↦ (hf s hs).2] at hτ
  rw [mem_pseudomanifoldBoundary_orderedProdLex_iff hK hL]
  rcases mem_union.1 (Finsupp.support_add hτ) with hτ | hτ
  · exact ⟨mem_orderedProdLex_of_mem_support_staircaseProd
      (fun s hs ↦ pseudomanifoldBoundary_le _ _ (hf' s hs)) (fun t ht ↦ (hg t ht).1) hτ,
      Or.inl (image_fst_mem_of_mem_support_staircaseProd hf' hτ)⟩
  · have hτ := Finsupp.support_smul hτ
    exact ⟨mem_orderedProdLex_of_mem_support_staircaseProd (fun s hs ↦ (hf s hs).1)
      (fun t ht ↦ pseudomanifoldBoundary_le _ _ (hg' t ht)) hτ,
      Or.inr (image_snd_mem_of_mem_support_staircaseProd hg' hτ)⟩

/-- Under the hypotheses of `isCoherentOrientation_orderedProdLex`, the staircase product
`K.orderedProdLex L` has a coherent orientation whose function on finite sets is the signed
staircase product `f ⊠ g`. -/
theorem exists_isCoherentOrientation_orderedProdLex (hK : K.IsPure k) (hL : L.IsPure l)
    (hf : ∀ s ∈ f.support, s ∈ K ∧ #s = k + 1) (hfu : ∀ s ∈ K, #s = k + 1 → IsUnit (f s))
    (hf' : ∀ s ∈ (flagFaceSum f).support, s ∈ K.pseudomanifoldBoundary k)
    (hg : ∀ t ∈ g.support, t ∈ L ∧ #t = l + 1) (hgu : ∀ t ∈ L, #t = l + 1 → IsUnit (g t))
    (hg' : ∀ t ∈ (flagFaceSum g).support, t ∈ L.pseudomanifoldBoundary l) {n : ℕ}
    (hn : k + l = n + 1) :
    ∃ c, (K.orderedProdLex L).IsCoherentOrientation n c ∧
      OrderedSimplicialChain.toFinsetFinsupp ℤ (n + 1) c = staircaseProd f g := by
  obtain ⟨c, hc⟩ := (OrderedSimplicialChain.mem_range_toFinsetFinsupp_iff
    (K := addSingletons (α ×ₗ β) (K.orderedProdLex L)) (n := n + 1)).2 fun ρ hρ ↦ by
      obtain ⟨s, hs, t, ht, -, hρc⟩ :=
        exists_image_ofLex_subset_product_of_mem_support_staircaseProd hρ
      have := (hf s hs).2
      have := (hg t ht).2
      exact ⟨(mem_addSingletons _).2 (Or.inl (mem_orderedProdLex_of_mem_support_staircaseProd
        (fun s hs ↦ (hf s hs).1) (fun t ht ↦ (hg t ht).1) hρ)), by omega⟩
  exact ⟨c, isCoherentOrientation_orderedProdLex hK hL hf hfu hf' hg hgu hg' hn hc, hc⟩

/-- The function on finite sets of a coherent orientation of `K`, of dimension `m + 1`, is
supported on the `(m + 1)`-simplices of `K`, is a unit at each of them, and its image under the
face operator is supported on the boundary subcomplex. -/
private lemma IsCoherentOrientation.toFinsetFinsupp {m : ℕ}
    {cK : OrderedSimplicialChain (addSingletons α K) ℤ (m + 1)}
    (hcK : K.IsCoherentOrientation m cK) :
    (∀ s ∈ (OrderedSimplicialChain.toFinsetFinsupp ℤ (m + 1) cK).support,
        s ∈ K ∧ #s = m + 1 + 1) ∧
      (∀ s ∈ K, #s = m + 1 + 1 →
        IsUnit (OrderedSimplicialChain.toFinsetFinsupp ℤ (m + 1) cK s)) ∧
      ∀ s ∈ (flagFaceSum (OrderedSimplicialChain.toFinsetFinsupp ℤ (m + 1) cK)).support,
        s ∈ K.pseudomanifoldBoundary (m + 1) :=
  ⟨fun _ hs ↦ mem_and_card_of_mem_support_toFinsetFinsupp cK hs,
    isCoherentOrientation_iff_toFinsetFinsupp.1 hcK⟩

/-- On a pre-complex of dimension `0` with finitely many vertices, the function that is `1` at
each vertex is supported on the vertices, a unit at each of them, and killed by the face
operator. -/
private lemma exists_finsupp_of_finite_vertices (hKfin : {v | {v} ∈ K}.Finite) :
    ∃ f : Finset α →₀ ℤ, (∀ s ∈ f.support, s ∈ K ∧ #s = 0 + 1) ∧
      (∀ s ∈ K, #s = 0 + 1 → IsUnit (f s)) ∧
      ∀ s ∈ (flagFaceSum f).support, s ∈ K.pseudomanifoldBoundary 0 := by
  classical
  refine ⟨∑ v ∈ hKfin.toFinset, Finsupp.single {v} 1, fun s hs ↦ ?_, fun s hsK hs ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hs⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hs)
    rw [mem_singleton.1 (Finsupp.support_single_subset hs)]
    have hvK := hKfin.mem_toFinset.1 hv
    exact ⟨hvK, card_singleton v⟩
  · obtain ⟨v, rfl⟩ := card_eq_one.1 hs
    have hv : v ∈ hKfin.toFinset := hKfin.mem_toFinset.2 hsK
    simp [Finsupp.single_apply, hv]
  · intro s hs
    rw [map_sum, sum_eq_zero fun v _ ↦ flagFaceSum_single_of_card_le_one (by simp) _] at hs
    simp at hs

/-- Coherent orientations of `K`, pure of dimension `m + 1`, and of `L`, pure of dimension
`p + 1`, give a coherent orientation of the staircase product `K.orderedProdLex L`, of dimension
`m + p + 2`, whose function on finite sets is the signed staircase product of theirs. -/
theorem IsCoherentOrientation.exists_orderedProdLex {m p : ℕ} (hK : K.IsPure (m + 1))
    (hL : L.IsPure (p + 1)) {cK : OrderedSimplicialChain (addSingletons α K) ℤ (m + 1)}
    {cL : OrderedSimplicialChain (addSingletons β L) ℤ (p + 1)}
    (hcK : K.IsCoherentOrientation m cK) (hcL : L.IsCoherentOrientation p cL) :
    ∃ c, (K.orderedProdLex L).IsCoherentOrientation (m + p + 1) c ∧
      OrderedSimplicialChain.toFinsetFinsupp ℤ (m + p + 1 + 1) c =
        staircaseProd (OrderedSimplicialChain.toFinsetFinsupp ℤ (m + 1) cK)
          (OrderedSimplicialChain.toFinsetFinsupp ℤ (p + 1) cL) := by
  obtain ⟨hf, hfu, hf'⟩ := hcK.toFinsetFinsupp
  obtain ⟨hg, hgu, hg'⟩ := hcL.toFinsetFinsupp
  exact exists_isCoherentOrientation_orderedProdLex hK hL hf hfu hf' hg hgu hg' (by omega)

/-- If `K` is pure of dimension `0` with finitely many vertices, a coherent orientation of `L`,
pure of dimension `p + 1`, gives one of the staircase product `K.orderedProdLex L`. -/
theorem IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_left {p : ℕ}
    (hK : K.IsPure 0) (hKfin : {v | {v} ∈ K}.Finite) (hL : L.IsPure (p + 1))
    {cL : OrderedSimplicialChain (addSingletons β L) ℤ (p + 1)}
    (hcL : L.IsCoherentOrientation p cL) :
    ∃ c, (K.orderedProdLex L).IsCoherentOrientation p c := by
  obtain ⟨f, hf, hfu, hf'⟩ := exists_finsupp_of_finite_vertices hKfin
  obtain ⟨hg, hgu, hg'⟩ := hcL.toFinsetFinsupp
  obtain ⟨c, hc, -⟩ := exists_isCoherentOrientation_orderedProdLex hK hL hf hfu hf' hg hgu hg'
    (n := p) (by omega)
  exact ⟨c, hc⟩

/-- If `L` is pure of dimension `0` with finitely many vertices, a coherent orientation of `K`,
pure of dimension `m + 1`, gives one of the staircase product `K.orderedProdLex L`. -/
theorem IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_right {m : ℕ}
    (hK : K.IsPure (m + 1)) {cK : OrderedSimplicialChain (addSingletons α K) ℤ (m + 1)}
    (hcK : K.IsCoherentOrientation m cK) (hL : L.IsPure 0) (hLfin : {v | {v} ∈ L}.Finite) :
    ∃ c, (K.orderedProdLex L).IsCoherentOrientation m c := by
  obtain ⟨hf, hfu, hf'⟩ := hcK.toFinsetFinsupp
  obtain ⟨g, hg, hgu, hg'⟩ := exists_finsupp_of_finite_vertices hLfin
  obtain ⟨c, hc, -⟩ := exists_isCoherentOrientation_orderedProdLex hK hL hf hfu hf' hg hgu hg'
    (n := m) (by omega)
  exact ⟨c, hc⟩

end PreAbstractSimplicialComplex

end
