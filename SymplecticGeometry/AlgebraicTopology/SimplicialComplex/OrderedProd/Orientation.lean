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
import SymplecticGeometry.Order.Extension.Linear
import TauCeti.Data.Finsupp.Filter

/-!
# Coherent orientations of staircase products

Let `K` and `L` be pre-complexes on linearly ordered vertex types `α` and `β`, pure of dimensions
`k` and `l`, with `k + l ≥ 1`. This file builds a coherent orientation
(`PreAbstractSimplicialComplex.IsCoherentOrientation`) of their staircase product
`K.orderedProdLex L` on `α ×ₗ β` from coherent orientations of `K` and `L`. A factor of dimension
`0` carries no orientation; it is replaced by the `0`-chain that is `1` on every vertex
(`TauCeti.IntervalDiagram.singletonIndicator`), which is finitely supported when the factor has
finitely many vertices.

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

* `PreAbstractSimplicialComplex.filter_mem_orderedProdLex_staircaseProd`: restricting `f ⊠ g` to
  the faces of the product is restricting `f` and `g` to the faces of `K` and `L`.
* `PreAbstractSimplicialComplex.filter_flagFaceSum_staircaseProd`: the boundary formula of the
  signed staircase product, restricted to the faces of the product.
* `PreAbstractSimplicialComplex.mem_relativeTopCycles_orderedProdLex`: a chain of the product
  whose function on finite sets is the signed staircase product of those of relative top cycles
  of `K` and `L` is a relative top cycle of the product; in dimension `0` this needs no special
  case.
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
  the same when one factor has dimension `0` and finitely many vertices, with
  `TauCeti.IntervalDiagram.singletonIndicator` of its vertices in place of its orientation.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

noncomputable section

open Finset TauCeti TauCeti.IntervalDiagram SymplecticGeometry

namespace PreAbstractSimplicialComplex

section Finset

variable {ι : Type*} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}

/-- An `(n + 1)`-chain `c` of `K` is a coherent orientation exactly when its function on finite
sets of vertices is a unit at each face of `K` with `n + 2` vertices, and the face operator
`flagFaceSum` sends it to a function supported on the boundary subcomplex. That function is
always supported on the faces of `K` with `n + 2` vertices
(`mem_and_card_of_mem_support_toFinsetFinsupp`), which the right side also states. -/
theorem isCoherentOrientation_iff_toFinsetFinsupp {n : ℕ}
    {c : OrderedSimplicialChain (addSingletons ι K) ℤ (n + 1)} :
    K.IsCoherentOrientation n c ↔
      (∀ σ ∈ (OrderedSimplicialChain.toFinsetFinsupp ℤ (n + 1) c).support,
          σ ∈ K ∧ #σ = n + 1 + 1) ∧
        (∀ σ ∈ K, #σ = n + 1 + 1 →
          IsUnit (OrderedSimplicialChain.toFinsetFinsupp ℤ (n + 1) c σ)) ∧
        ∀ τ ∈ (flagFaceSum (OrderedSimplicialChain.toFinsetFinsupp ℤ (n + 1) c)).support,
          τ ∈ K.pseudomanifoldBoundary (n + 1) := by
  classical
  rw [and_iff_right fun _ ↦ mem_and_card_of_mem_support_toFinsetFinsupp c,
    isCoherentOrientation_iff,
    ← OrderedSimplicialChain.toFinsetFinsupp_boundary,
    OrderedSimplicialChain.support_toFinsetFinsupp, forall_mem_image]
  refine and_congr ⟨fun h σ hσ hσc ↦ ?_, fun h σ ↦ ?_⟩ Iff.rfl
  · have := h (addSingletonsCell hσ hσc)
    rwa [← OrderedSimplicialChain.toFinsetFinsupp_apply_val, addSingletonsCell_val_val] at this
  · rw [← OrderedSimplicialChain.toFinsetFinsupp_apply_val]
    exact h _ (val_val_mem_of_realizationCell_addSingletons σ) σ.property

end Finset

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {k l : ℕ}
  {f : Finset α →₀ ℤ} {g : Finset β →₀ ℤ}

omit [LinearOrder α] in
/-- On a pre-complex `K` with finitely many vertices, each set in the support of the function
that is `1` on each vertex is a vertex of `K`. -/
theorem mem_and_card_of_mem_support_singletonIndicator (hKfin : K.vertices.Finite)
    {s : Finset α} (hs : s ∈ (singletonIndicator hKfin.toFinset).support) : s ∈ K ∧ #s = 1 := by
  rw [support_singletonIndicator, mem_map] at hs
  obtain ⟨v, hv, rfl⟩ := hs
  exact ⟨mem_vertices.1 (hKfin.mem_toFinset.1 hv), card_singleton v⟩

omit [LinearOrder α] in
/-- On a pre-complex `K` with finitely many vertices, the function that is `1` on each vertex
takes the value `1` at each face of `K` with one element. -/
theorem singletonIndicator_toFinset_apply_of_mem (hKfin : K.vertices.Finite) {s : Finset α}
    (hsK : s ∈ K) (hs : #s = 1) : singletonIndicator hKfin.toFinset s = 1 := by
  classical
  obtain ⟨v, rfl⟩ := card_eq_one.1 hs
  simp [hKfin.mem_toFinset.2 (mem_vertices.2 hsK)]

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

/-- If `f` vanishes on the faces of `K`, the signed staircase product `f ⊠ g` vanishes on the
faces of `K.orderedProdLex L`: the first projection of a set in its support lies in the support
of `f`. -/
private theorem staircaseProd_apply_eq_zero_of_notMem_left
    (hf : ∀ s ∈ f.support, s ∉ K) {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ K.orderedProdLex L) :
    staircaseProd f g ρ = 0 :=
  Finsupp.notMem_support_iff.mp fun h ↦ hf _
    (image_fst_snd_mem_support_of_mem_support_staircaseProd h).1
    (mem_orderedProd_iff.mp (mem_orderedProdLex_iff.mp hρ)).1

/-- If `g` vanishes on the faces of `L`, the signed staircase product `f ⊠ g` vanishes on the
faces of `K.orderedProdLex L`. -/
private theorem staircaseProd_apply_eq_zero_of_notMem_right
    (hg : ∀ t ∈ g.support, t ∉ L) {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ K.orderedProdLex L) :
    staircaseProd f g ρ = 0 :=
  Finsupp.notMem_support_iff.mp fun h ↦ hg _
    (image_fst_snd_mem_support_of_mem_support_staircaseProd h).2
    (mem_orderedProd_iff.mp (mem_orderedProdLex_iff.mp hρ)).2.1

/-- Restricting the signed staircase product `f ⊠ g` to the faces of `K.orderedProdLex L` is the
same as restricting `f` to the faces of `K` and `g` to the faces of `L` first: the projections of
a set in the support of `f ⊠ g` lie in the supports of `f` and `g`, and the set is a face of the
product exactly when they are faces of `K` and `L`. -/
theorem filter_mem_orderedProdLex_staircaseProd [DecidablePred (· ∈ K.orderedProdLex L)]
    [DecidablePred (· ∈ K)] [DecidablePred (· ∈ L)] :
    (staircaseProd f g).filter (· ∈ K.orderedProdLex L) =
      staircaseProd (f.filter (· ∈ K)) (g.filter (· ∈ L)) := by
  conv_lhs => rw [← Finsupp.filter_add_filter_not f (· ∈ K),
    ← Finsupp.filter_add_filter_not g (· ∈ L)]
  have h0 {f' : Finset α →₀ ℤ} {g' : Finset β →₀ ℤ}
      (h : (∀ s ∈ f'.support, s ∉ K) ∨ ∀ t ∈ g'.support, t ∉ L) :
      (staircaseProd f' g').filter (· ∈ K.orderedProdLex L) = 0 :=
    (Finsupp.filter_eq_zero_iff _ _).mpr fun ρ hρ ↦ h.elim
      (staircaseProd_apply_eq_zero_of_notMem_left · hρ)
      (staircaseProd_apply_eq_zero_of_notMem_right · hρ)
  have hpos : ∀ s ∈ (f.filter (· ∈ K)).support, s ∈ K := fun s hs ↦
    (Finsupp.mem_support_filter.mp hs).2
  have hneg : ∀ s ∈ (f.filter (· ∉ K)).support, s ∉ K := fun s hs ↦
    (Finsupp.mem_support_filter.mp hs).2
  have hpos' : ∀ t ∈ (g.filter (· ∈ L)).support, t ∈ L := fun t hs ↦
    (Finsupp.mem_support_filter.mp hs).2
  have hneg' : ∀ t ∈ (g.filter (· ∉ L)).support, t ∉ L := fun t hs ↦
    (Finsupp.mem_support_filter.mp hs).2
  simp only [map_add, LinearMap.add_apply, Finsupp.filter_add,
    h0 (f' := f.filter (· ∈ K)) (.inr hneg'),
    h0 (f' := f.filter (· ∉ K)) (g' := g.filter (· ∈ L)) (.inl hneg),
    h0 (f' := f.filter (· ∉ K)) (g' := g.filter (· ∉ L)) (.inl hneg), add_zero]
  exact (Finsupp.filter_eq_self_iff _ _).mpr fun ρ hρ ↦
    mem_orderedProdLex_of_mem_support_staircaseProd hpos hpos' (Finsupp.mem_support_iff.mpr hρ)

/-- The boundary formula of the signed staircase product, restricted to the faces of
`K.orderedProdLex L`: if every set in the support of `f` has `k + 1` elements, the restriction of
`∂ (f ⊠ g)` to the faces of the product is `∂ f ⊠ g + (-1) ^ k • (f ⊠ ∂ g)` with each factor
restricted to the faces of `K` or of `L`. Here `⊠` is `staircaseProd` and `∂` is the face operator
`flagFaceSum`. -/
theorem filter_flagFaceSum_staircaseProd [DecidablePred (· ∈ K.orderedProdLex L)]
    [DecidablePred (· ∈ K)] [DecidablePred (· ∈ L)] (hf : ∀ s ∈ f.support, #s = k + 1) :
    (flagFaceSum (staircaseProd f g)).filter (· ∈ K.orderedProdLex L) =
      staircaseProd ((flagFaceSum f).filter (· ∈ K)) (g.filter (· ∈ L)) +
        (-1 : ℤ) ^ k • staircaseProd (f.filter (· ∈ K)) ((flagFaceSum g).filter (· ∈ L)) := by
  rw [flagFaceSum_staircaseProd hf, Finsupp.filter_add, Finsupp.filter_smul,
    filter_mem_orderedProdLex_staircaseProd, filter_mem_orderedProdLex_staircaseProd]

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
    rw [Equiv.finsetCongr_apply, image_ofLinearExtension_map_linearExtensionEquiv]
  have hτt : (Equiv.finsetCongr linearExtensionEquiv t).image ofLinearExtension = t := by
    rw [Equiv.finsetCongr_apply, image_ofLinearExtension_map_linearExtensionEquiv]
  obtain ⟨c, ⟨hc, hρflag⟩, -⟩ := existsUnique_image_ofLinearExtension_staircaseFlag_eq
    (.of_nonempty (card_pos.1 (by omega))) (.of_nonempty (card_pos.1 (by omega))) hσ hτ hch
    (by rw [hσs, hτt]; exact subset_product) (by omega)
  have hρe : ρ = Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex)
      (staircaseFlag hσ hτ hc) := by
    refine image_injective ofLex.injective ?_
    rw [← hρflag, image_ofLex_finsetCongr_linearExtensionEquiv_symm_trans_toLex]
  rw [hρe, staircaseProd_apply_staircaseFlag]
  exact ((hfu s hsK hsc).mul (hgu t htL htc)).mul (Units.isUnit _)

/-- If the sets in the supports of `f` and `g` are faces of `K` and `L` with `k + 1` and `l + 1`
elements, the signed staircase product `f ⊠ g` comes from an ordered `(k + l)`-chain of the
staircase product `K.orderedProdLex L`. -/
theorem staircaseProd_mem_range_toFinsetFinsupp (hf : ∀ s ∈ f.support, s ∈ K ∧ #s = k + 1)
    (hg : ∀ t ∈ g.support, t ∈ L ∧ #t = l + 1) :
    staircaseProd f g ∈ LinearMap.range (OrderedSimplicialChain.toFinsetFinsupp
      (K := addSingletons (α ×ₗ β) (K.orderedProdLex L)) ℤ (k + l)) := by
  refine OrderedSimplicialChain.mem_range_toFinsetFinsupp_iff.2 fun ρ hρ ↦ ?_
  obtain ⟨s, hs, t, ht, -, hρc⟩ :=
    exists_image_ofLex_subset_product_of_mem_support_staircaseProd hρ
  have := (hf s hs).2
  have := (hg t ht).2
  exact ⟨(mem_addSingletons _).2 (Or.inl (mem_orderedProdLex_of_mem_support_staircaseProd
    (fun s hs ↦ (hf s hs).1) (fun t ht ↦ (hg t ht).1) hρ)), by omega⟩

/-- Let `K` and `L` be pure of dimensions `k` and `l`, and let `f` and `g` be supported on faces
of `K` and `L`, those of `f` with `k + 1` elements, with images under the face operator
`flagFaceSum` supported on the boundary subcomplexes. Then the face operator sends the signed
staircase product `f ⊠ g` to a function supported on the boundary subcomplex of
`K.orderedProdLex L`, as a pseudomanifold of dimension `k + l`. -/
theorem mem_pseudomanifoldBoundary_of_mem_support_flagFaceSum_staircaseProd (hK : K.IsPure k)
    (hL : L.IsPure l) (hf : ∀ s ∈ f.support, s ∈ K ∧ #s = k + 1)
    (hf' : ∀ s ∈ (flagFaceSum f).support, s ∈ K.pseudomanifoldBoundary k)
    (hg : ∀ t ∈ g.support, t ∈ L)
    (hg' : ∀ t ∈ (flagFaceSum g).support, t ∈ L.pseudomanifoldBoundary l)
    {τ : Finset (α ×ₗ β)} (hτ : τ ∈ (flagFaceSum (staircaseProd f g)).support) :
    τ ∈ (K.orderedProdLex L).pseudomanifoldBoundary (k + l) := by
  classical
  rw [flagFaceSum_staircaseProd fun s hs ↦ (hf s hs).2] at hτ
  rw [pseudomanifoldBoundary_orderedProdLex hK hL, mem_sup]
  rcases mem_union.1 (Finsupp.support_add hτ) with hτ | hτ
  · exact Or.inl (mem_orderedProdLex_of_mem_support_staircaseProd hf' hg hτ)
  · exact Or.inr (mem_orderedProdLex_of_mem_support_staircaseProd (fun s hs ↦ (hf s hs).1) hg'
      (Finsupp.support_smul hτ))

/-! ### Relative top cycles of the staircase product -/

open OrderedSimplicialChain in
/-- The Eilenberg–Zilber product of relative top cycles: if `K` and `L` are pure of dimensions
`k` and `l`, and `z` and `w` are integral relative top cycles of `K` and `L`, then a
`(k + l)`-chain of `K.orderedProdLex L` whose function on finite sets of vertices is the signed
staircase product of those of `z` and `w` is a relative top cycle of `K.orderedProdLex L`. Such a
chain exists, by `staircaseProd_mem_range_toFinsetFinsupp`. -/
theorem mem_relativeTopCycles_orderedProdLex (hK : K.IsPure k) (hL : L.IsPure l)
    {z : OrderedSimplicialChain (addSingletons α K) ℤ k} (hz : z ∈ K.relativeTopCycles ℤ k)
    {w : OrderedSimplicialChain (addSingletons β L) ℤ l} (hw : w ∈ L.relativeTopCycles ℤ l)
    {c : OrderedSimplicialChain (addSingletons (α ×ₗ β) (K.orderedProdLex L)) ℤ (k + l)}
    (hc : toFinsetFinsupp ℤ (k + l) c =
      staircaseProd (toFinsetFinsupp ℤ k z) (toFinsetFinsupp ℤ l w)) :
    c ∈ (K.orderedProdLex L).relativeTopCycles ℤ (k + l) := by
  have hzc := fun s hs ↦ mem_and_card_of_mem_support_of_mem_relativeTopCycles hz (σ := s) hs
  rw [mem_relativeTopCycles_iff_toFinsetFinsupp] at hz hw ⊢
  rw [hc]
  exact ⟨fun ρ hρ ↦ mem_orderedProdLex_of_mem_support_staircaseProd hz.1 hw.1 hρ,
    fun τ hτ ↦ mem_pseudomanifoldBoundary_of_mem_support_flagFaceSum_staircaseProd hK hL hzc
      hz.2 hw.1 hw.2 hτ⟩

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
  refine isCoherentOrientation_iff_toFinsetFinsupp.2
    ⟨fun _ ↦ mem_and_card_of_mem_support_toFinsetFinsupp c, ?_⟩
  rw [hc, ← hn]
  exact ⟨fun ρ hρ hρc ↦ isUnit_staircaseProd_apply (fun _ h ↦ hK.card_le h)
    (fun _ h ↦ hL.card_le h) hfu hgu hρ (by omega),
    fun τ hτ ↦ mem_pseudomanifoldBoundary_of_mem_support_flagFaceSum_staircaseProd hK hL hf hf'
      (fun t ht ↦ (hg t ht).1) hg' hτ⟩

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
  obtain ⟨c, hc⟩ := hn ▸ staircaseProd_mem_range_toFinsetFinsupp hf hg
  exact ⟨c, isCoherentOrientation_orderedProdLex hK hL hf hfu hf' hg hgu hg' hn hc, hc⟩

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
  obtain ⟨hf, hfu, hf'⟩ := isCoherentOrientation_iff_toFinsetFinsupp.1 hcK
  obtain ⟨hg, hgu, hg'⟩ := isCoherentOrientation_iff_toFinsetFinsupp.1 hcL
  exact exists_isCoherentOrientation_orderedProdLex hK hL hf hfu hf' hg hgu hg' (by omega)

/-- If `K` is pure of dimension `0` with finitely many vertices, a coherent orientation of `L`,
pure of dimension `p + 1`, gives one of the staircase product `K.orderedProdLex L`, whose function
on finite sets is the signed staircase product of the function that is `1` on each vertex of `K`
and that of the orientation of `L`. -/
theorem IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_left {p : ℕ}
    (hK : K.IsPure 0) (hKfin : K.vertices.Finite) (hL : L.IsPure (p + 1))
    {cL : OrderedSimplicialChain (addSingletons β L) ℤ (p + 1)}
    (hcL : L.IsCoherentOrientation p cL) :
    ∃ c, (K.orderedProdLex L).IsCoherentOrientation p c ∧
      OrderedSimplicialChain.toFinsetFinsupp ℤ (p + 1) c =
        staircaseProd (singletonIndicator hKfin.toFinset)
          (OrderedSimplicialChain.toFinsetFinsupp ℤ (p + 1) cL) := by
  obtain ⟨hg, hgu, hg'⟩ := isCoherentOrientation_iff_toFinsetFinsupp.1 hcL
  exact exists_isCoherentOrientation_orderedProdLex hK hL
    (fun _ hs ↦ mem_and_card_of_mem_support_singletonIndicator hKfin hs)
    (fun _ hsK hs ↦ by rw [singletonIndicator_toFinset_apply_of_mem hKfin hsK hs]; exact isUnit_one)
    (by simp) hg hgu hg' (by omega)

/-- If `L` is pure of dimension `0` with finitely many vertices, a coherent orientation of `K`,
pure of dimension `m + 1`, gives one of the staircase product `K.orderedProdLex L`, whose function
on finite sets is the signed staircase product of that of the orientation of `K` and the function
that is `1` on each vertex of `L`. -/
theorem IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_right {m : ℕ}
    (hK : K.IsPure (m + 1)) {cK : OrderedSimplicialChain (addSingletons α K) ℤ (m + 1)}
    (hcK : K.IsCoherentOrientation m cK) (hL : L.IsPure 0) (hLfin : L.vertices.Finite) :
    ∃ c, (K.orderedProdLex L).IsCoherentOrientation m c ∧
      OrderedSimplicialChain.toFinsetFinsupp ℤ (m + 1) c =
        staircaseProd (OrderedSimplicialChain.toFinsetFinsupp ℤ (m + 1) cK)
          (singletonIndicator hLfin.toFinset) := by
  obtain ⟨hf, hfu, hf'⟩ := isCoherentOrientation_iff_toFinsetFinsupp.1 hcK
  exact exists_isCoherentOrientation_orderedProdLex hK hL hf hfu hf'
    (fun _ ht ↦ mem_and_card_of_mem_support_singletonIndicator hLfin ht)
    (fun _ htL ht ↦ by rw [singletonIndicator_toFinset_apply_of_mem hLfin htL ht]; exact isUnit_one)
    (by simp) (by omega)

end PreAbstractSimplicialComplex

end
