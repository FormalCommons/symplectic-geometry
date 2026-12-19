/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding

/-!
# Local degrees through excision along an open embedding

Let `M` be a compact `n`-manifold, oriented homologically by `o`, let `j : U → M` be an open
embedding, and let `g : U → N` be a map to an `n`-manifold oriented by `o'` whose fibre
`K = g⁻¹{y}` is compact. Send the fundamental class `[M]` to `Hₙ(M, M ∖ j(K); ℤ)`, carry it back
to `Hₙ(U, U ∖ K; ℤ)` by the inverse of excision along `j`
(`TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage`), and push it forward by `g` to
`Hₙ(N, N ∖ {y}; ℤ)`. This file shows that the result is the local degree of `g` at `y`, for the
orientation of `U` pulled back from `M`, times the local orientation `o' y`; and, when the fibre
is finite, the sum of the local indices of `g` over it times `o' y`.

The image of `[M]` in `Hₙ(M, M ∖ j(K); ℤ)` is the fundamental class of `M` along `j(K)`
(`TauCeti.HomologicalOrientation.singularHomologyπ_fundamentalClass`), which `j` reaches from the
fundamental class of `U` along `K`
(`TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassOn_comap`); and Tau Ceti's local
degree is defined by the image of the latter under `g`
(`TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassOn_preimage_singleton`). The sum
form is then `TauCeti.HomologicalOrientation.localDegree_eq_sum_localIndex`.

## Main results

In the namespace `TauCeti.HomologicalOrientation`:

* `localHomologyMap_localHomologyIsoOfIsOpenEmbeddingOfPreimage_inv`: the image of `[M]`, carried
  back by excision to `U` and pushed forward by `g`, is the local degree of `g` times the local
  orientation of the target.
* `localHomologyMap_localHomologyIsoOfIsOpenEmbeddingOfPreimage_inv_eq_sum`: its form for a finite
  fibre, with the sum of the local indices.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2 (local degrees) and Section 3.3
  (fundamental classes).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology AlgebraicTopology

namespace TauCeti.HomologicalOrientation

variable {M N U E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [TopologicalSpace U] [T2Space U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [ChartedSpace E U]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
  (hn : finrank ℝ E = n)

/-- **The image of the fundamental class near a compact fibre is a local degree.** Let
`j : U → M` be an open embedding into a compact oriented manifold, and let `g : U → N` have
compact fibre `K = g⁻¹{y}`. The fundamental class `[M]`, sent to `Hₙ(M, M ∖ j(K); ℤ)`, carried
back by the excision isomorphism to `Hₙ(U, U ∖ K; ℤ)` and pushed forward by `g` to
`Hₙ(N, N ∖ {y}; ℤ)`, is the local degree of `g` at `y`, for the orientation of `U` pulled back
along `j`, times the local orientation `o' y`. -/
theorem localHomologyMap_localHomologyIsoOfIsOpenEmbeddingOfPreimage_inv {j : U → M}
    (hj : IsOpenEmbedding j) (g : C(U, N)) {y : N} (hK : IsCompact (g ⁻¹' {y})) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g (subset_refl _) n
        ((localHomologyIsoOfIsOpenEmbeddingOfPreimage (ModuleCat.of ℤ (ULift.{0} ℤ)) hj
            (hj.injective.preimage_image _) (hK.image hj.continuous).isClosed
            (image_subset_range _ _) n).inv
          (((TopPair.ofSubset ((j '' (g ⁻¹' {y}))ᶜ : Set (TopCat.of M))).singularHomologyπ
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom
              (o.fundamentalClass hn))) =
      (o.comap hj).localDegree o' hn g y • (o' y).val := by
  rw [o.singularHomologyπ_fundamentalClass hn (hK.image hj.continuous),
    ← o.localHomologyMap_fundamentalClassOn_comap (j := ⟨j, hj.continuous⟩) hn hj hK,
    ← localHomologyIsoOfIsOpenEmbeddingOfPreimage_hom _ hj (hj.injective.preimage_image _)
      (hK.image hj.continuous).isClosed (image_subset_range _ _), Iso.hom_inv_id_apply]
  exact (o.comap hj).localHomologyMap_fundamentalClassOn_preimage_singleton o' hn g hK

/-- **The image of the fundamental class near a finite fibre as a sum of local indices.** In the
situation of
`TauCeti.HomologicalOrientation.localHomologyMap_localHomologyIsoOfIsOpenEmbeddingOfPreimage_inv`,
when `N` is modelled on a space of dimension `n` and the fibre `g⁻¹{y}` is finite, the image of
`[M]` in `Hₙ(N, N ∖ {y}; ℤ)` is the sum over the fibre of the local indices of `g`, for the
orientation of `U` pulled back along `j`, times `o' y`. -/
theorem localHomologyMap_localHomologyIsoOfIsOpenEmbeddingOfPreimage_inv_eq_sum {j : U → M}
    (hj : IsOpenEmbedding j) (hF : finrank ℝ F = n) (g : C(U, N)) {y : N}
    (hK : (g ⁻¹' {y}).Finite) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g (subset_refl _) n
        ((localHomologyIsoOfIsOpenEmbeddingOfPreimage (ModuleCat.of ℤ (ULift.{0} ℤ)) hj
            (hj.injective.preimage_image _) (hK.isCompact.image hj.continuous).isClosed
            (image_subset_range _ _) n).inv
          (((TopPair.ofSubset ((j '' (g ⁻¹' {y}))ᶜ : Set (TopCat.of M))).singularHomologyπ
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom
              (o.fundamentalClass hn))) =
      (∑ x ∈ hK.toFinset, (o.comap hj).localIndex o' g x) • (o' y).val := by
  rw [o.localHomologyMap_localHomologyIsoOfIsOpenEmbeddingOfPreimage_inv o' hn hj g hK.isCompact,
    localDegree_eq_sum_localIndex _ o' hn hF g hK]

end TauCeti.HomologicalOrientation

end
